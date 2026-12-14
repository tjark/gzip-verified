#!/usr/bin/env python3
"""Merge gcov's JSON output of the build variants (plain, unaligned, both).

Usage: report.py COV_BUILD CODE_DIR

A line counts as covered if it was executed in either variant.  Branches
are gcov's (-b): the outgoing arcs of every basic block with more than one
successor, i.e. two per if/loop condition, per operand of && and || and
per ?:, and one per switch arm.  The branches of a line are added up arc
by arc over the variants that compile it (they compile it alike).  Prints a table per source file, then
every line never executed and every branch never taken.
"""
import glob, gzip, json, os, sys

build, code = sys.argv[1], os.path.realpath(sys.argv[2])
FILES = ['bits.c', 'trees.c', 'deflate.c', 'inflate.c', 'util.c', 'zip.c',
         'unzip.c', 'gzip.c', 'gnulib/crc.c']

# data[file][line] = {variant: (count, [branch counts])}
data = {f: {} for f in FILES}
others = set()
for variant in ('plain', 'unaligned', 'both'):
    for fn in sorted(glob.glob(os.path.join(build, variant, '*.gcov.json.gz'))):
        with gzip.open(fn) as f:
            j = json.load(f)
        for fl in j['files']:
            p = os.path.realpath(os.path.join(j.get('current_working_directory', ''), fl['file']))
            rel = os.path.relpath(p, code)
            if rel not in data:
                if fl['lines']:
                    others.add(rel)
                continue
            for ln in fl['lines']:
                c, b = data[rel].setdefault(ln['line_number'], {}).get(variant, (0, []))
                data[rel][ln['line_number']][variant] = (
                    c + ln['count'], b + [x['count'] for x in ln['branches']])

def merged(per_variant):
    count = sum(c for c, _ in per_variant.values())
    lists = [b for _, b in per_variant.values()]
    assert len(set(len(b) for b in lists)) == 1, 'variants differ in branches'
    return count, [sum(xs) for xs in zip(*lists)]

tot = [0, 0, 0, 0]
rows, missing = [], []
for f in FILES:
    with open(os.path.join(code, f), encoding='utf-8', errors='replace') as fh:
        src = fh.read().split('\n')
    l = lc = b = bc = 0
    for n in sorted(data[f]):
        count, br = merged(data[f][n])
        l += 1; lc += count > 0
        b += len(br); bc += sum(x > 0 for x in br)
        if count == 0:
            missing.append('%s:%d: line not executed%s: %s' % (
                f, n, ' (%d branches)' % len(br) if br else '', src[n - 1].strip()))
        elif any(x == 0 for x in br):
            missing.append('%s:%d: branch %s of %d not taken: %s' % (
                f, n, ','.join(str(i) for i, x in enumerate(br) if x == 0), len(br),
                src[n - 1].strip()))
    rows.append((f, l, lc, b, bc))
    for i, v in enumerate((l, lc, b, bc)): tot[i] += v
rows.append(('total',) + tuple(tot))
pct = lambda a, n: '%.1f%%' % (100.0 * a / n) if n else '-'
print('| File | Lines | Covered | % | Branches | Taken | % |')
print('|---|---:|---:|---:|---:|---:|---:|')
for f, l, lc, b, bc in rows:
    print('| `%s` | %d | %d | %s | %d | %d | %s |' % (f, l, lc, pct(lc, l), b, bc, pct(bc, b)))
print()
print('\n'.join(missing))
if others:
    print('\nother files with code (not counted): ' + ', '.join(sorted(others)))
