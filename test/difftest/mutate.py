#!/usr/bin/env python3
"""Mutation testing of the differential test corpus.

Usage: mutate.py CORPUS WORKDIR [--count N] [--jobs J] [--seed S]

Generates N mutants of the extracted Gzip code (one small change in one of
its .c files each), builds the batch driver for each, and reruns the saved requests in CORPUS (made by
"difftest.py save") until the first failure.  A mutant is killed if some
request fails (wrong result, crash or hang), survives if all pass, and is
discarded if it does not compile.  A mutant whose file compiles (-O2) to
the same object code as the original is counted as identical and not run:
no test can tell it from the original (this is also the case for a change
in text that the preprocessor drops).  Survivors are written to WORKDIR
for inspection.

The mutants are built like the verified configuration, with both variants
of longest_match (-DGZ_BOTH_MATCHERS).  The requests are run three times:
with the work buffers cleared and longest_match_aligned, with the work
buffers filled with arbitrary bytes and longest_match_unaligned (see
batch.c), and again as in the first run.  The three runs use three builds,
in which the local variables that the code does not initialise are set to
a nonzero pattern, are set to zero, and keep what earlier calls left on
the stack, so that a deleted initialisation shows whichever value it needs
to show.
"""
import os, pickle, random, re, subprocess, sys, time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.path.join(HERE, '..', '..', 'code')
FILES = ['util.c', 'bits.c', 'trees.c', 'deflate.c', 'zip.c', 'inflate.c', 'gzip.c', 'unzip.c']
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True     # no __pycache__ next to the sources
import difftest

CFLAGS = ['-std=c99', '-w', '-DGZ_BOTH_MATCHERS']
RUNS = [('pattern', {}), ('zero', {'GZ_UNALIGNED_OK': '1', 'GZ_DIRTY': '1'}), ('uninitialized', {})]

REL = [('<=', '<'), ('<', '<='), ('>=', '>'), ('>', '>='), ('==', '!='), ('!=', '==')]
ARITH = [('+', '-'), ('-', '+'), ('<<', '>>'), ('>>', '<<'), ('&&', '||'), ('||', '&&'),
         ('&', '|'), ('|', '&'), ('*', '+')]

def code_lines(src):
    """Indices of lines inside function bodies, without comments."""
    lines = src.split('\n')
    res, depth, in_comment, in_pp = [], 0, False, False
    for i, l in enumerate(lines):
        if in_pp:                      # continuation line of a preprocessor line
            in_pp = l.rstrip().endswith('\\')
            continue
        s = l                          # comments become blanks: positions stay valid
        if in_comment:
            if '*/' in s:
                in_comment = False; e = s.index('*/') + 2; s = ' ' * e + s[e:]
            else:
                continue
        s = re.sub(r'/\*.*?\*/', lambda m: ' ' * len(m.group()), s)
        if '/*' in s:
            in_comment = True; s = s[:s.index('/*')]
        if s.strip().startswith('#'):
            in_pp = l.rstrip().endswith('\\')
            continue
        if depth > 0 and s.strip() and s.strip() not in ('{', '}'):
            res.append((i, s))
        depth += s.count('{') - s.count('}')
    return lines, res

def candidates(src):
    lines, cl = code_lines(src)
    cands = []
    for i, s in cl:
        for pat, rep in REL + ARITH:
            for m in re.finditer(re.escape(pat), s):
                a, b = m.start(), m.end()
                before, after = s[a - 1:a], s[b:b + 1]
                # skip parts of longer operators: ->, ++, --, <<=, >=, etc.
                if pat in ('<', '>') and (before in '<>-=' or after in '<>='): continue
                if pat in ('<=', '>=') and before in '<>': continue
                if pat in ('<<', '>>') and (after == '=' or before in '<>'): continue
                if pat in ('+', '-') and (after in '+-=>' or before in '+-' or
                                          (pat == '-' and after == '>')): continue
                if pat in ('&', '|') and (after in '&|=' or before in '&|('): continue
                if pat == '*' and (before in '(*,' or after in '*=)' or
                                   not before.isspace()): continue
                if pat == '==' and before in '=!<>': continue
                cands.append((i, a, b, rep))
        for m in re.finditer(r'(?<![\w.])(0x[0-9a-fA-F]+|\d+)[uUlL]*(?![\w.])', s):
            v = int(m.group(1), 0)
            for nv in (v + 1, v - 1) if v > 0 else (1,):
                cands.append((i, m.start(1), m.end(1), str(nv)))
        st = s.strip()
        if st.endswith(';') and not re.match(r'(return|break|continue|goto|else|case|default'
                                              r'|static|unsigned|int|ush|uch|ulg|long|register'
                                              r'|IPos|struct|bool|off_t)\b', st) \
                and st.count('(') == st.count(')'):
            cands.append((i, 0, len(lines[i]), None))       # delete statement
    return lines, cands

def apply(lines, c):
    i, a, b, rep = c
    new = list(lines)
    if rep is None:
        new[i] = '  ;  /* deleted: %s */' % lines[i].strip().replace('*/', '* /')
    else:
        l = lines[i]
        new[i] = l[:a] + rep + l[b:]
    return '\n'.join(new)

_reqs = None
def init(corpus):
    global _reqs
    with open(corpus, 'rb') as f:
        _reqs = pickle.load(f)

def test_mutant(job):
    k, fname, text, work, desc = job
    d = os.path.join(work, 'm%04d' % k)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, fname), 'w') as f:
        f.write(text)
    with open(os.path.join(d, 'desc.txt'), 'w') as f:
        f.write(desc + '\n')
    obj = os.path.join(d, fname[:-2] + '.o')
    if compile_object(os.path.join(d, fname), obj) != 0:
        return k, 'invalid', desc, ''
    with open(obj, 'rb') as f, open(os.path.join(work, 'orig', fname[:-2] + '.o'), 'rb') as g:
        if f.read() == g.read():
            return k, 'identical', desc, ''
    srcs = [os.path.join(d if f == fname else CODE, f) for f in FILES]
    for init, env in RUNS:
        exe = os.path.join(d, 'batch-' + init)
        b = subprocess.run(['cc'] + CFLAGS + ['-O1', '-ftrivial-auto-var-init=' + init, '-I', CODE,
                            '-o', exe, os.path.join(HERE, 'batch.c')]
                           + srcs + [os.path.join(CODE, 'gnulib', 'crc.c')],
                           capture_output=True)
        if b.returncode != 0:
            return k, 'invalid', desc, ''
        batch = difftest.Batch(exe, env)
        try:
            for n, (mode, lev, data, cap, exp) in enumerate(_reqs):
                res = batch.call(mode, lev, data, cap, quick=True)
                msg = difftest.judge(res, exp)
                if msg:
                    return k, 'killed', desc, 'request %d (%s%s): %s' % (
                        n, init, ''.join(' ' + e for e in env), msg[:120])
        finally:
            batch.p.kill()
    return k, 'survived', desc, ''

def compile_object(src, obj):
    """Compile one file of the code as for the comparison of object code."""
    return subprocess.run(['cc'] + CFLAGS + ['-O2', '-I', CODE, '-c', '-o', obj, src],
                          capture_output=True).returncode

def main():
    args = sys.argv[1:]
    opts = {'--count': 200, '--jobs': 8, '--seed': 1}
    for o in list(opts):
        if o in args:
            i = args.index(o); opts[o] = int(args[i + 1]); del args[i:i + 2]
    corpus, work = args
    cands = []
    for fname in FILES:
        with open(os.path.join(CODE, fname)) as f:
            lines, cs = candidates(f.read())
        cands += [(fname, lines, c) for c in cs]
    r = random.Random(opts['--seed'])
    picked = r.sample(cands, min(opts['--count'], len(cands)))
    jobs = []
    for k, (fname, lines, c) in enumerate(picked):
        i, a, b, rep = c
        desc = '%s line %d: %s  ->  %s' % (fname, i + 1, lines[i].strip(),
                                           'DELETE' if rep is None else
                                           (lines[i][:a] + rep + lines[i][b:]).strip())
        jobs.append((k, fname, apply(lines, c), work, desc))
    print('%d candidate mutations, testing %d' % (len(cands), len(jobs)), flush=True)
    os.makedirs(os.path.join(work, 'orig'), exist_ok=True)
    for fname in FILES:
        if compile_object(os.path.join(CODE, fname), os.path.join(work, 'orig', fname[:-2] + '.o')) != 0:
            sys.exit('cannot compile ' + fname)
    t0 = time.time(); res = {'killed': 0, 'survived': 0, 'identical': 0, 'invalid': 0}
    lists = {'survived': [], 'identical': [], 'killed': []}
    init(corpus)        # before the workers start: they share the requests
    with Pool(opts['--jobs']) as pool:
        for k, status, desc, why in pool.imap_unordered(test_mutant, jobs):
            res[status] += 1
            if status in lists:
                lists[status].append('m%04d %s%s' % (k, desc, why and '  [%s]' % why))
            if status == 'survived':
                print('SURVIVED m%04d %s' % (k, desc), flush=True)
    print('== %.0fs: %s' % (time.time() - t0, res))
    for name, fn in (('survived', 'survivors.txt'), ('identical', 'identical.txt'),
                     ('killed', 'killed.txt')):
        with open(os.path.join(work, fn), 'w') as f:
            f.write(''.join(l + '\n' for l in sorted(lists[name])))

if __name__ == '__main__':
    main()
