#!/usr/bin/env python3
"""Run the parts of GNU gzip's own test suite that concern the DEFLATE
compressor/decompressor against gzip_core.c via test/harness.c. Copies of
the ported tests of gzip are in test/gzip-tests.

Usage: gzip_suite.py [WORKDIR]

Ported tests (the rest of gzip's tests exercise the command-line tools,
file handling, zgrep/zdiff/znew or the LZW/LZH/pack formats, which are not
part of gzip_core.c):
  reference    byte-exact gzip output for '', a, b, c, yyy, zzzzzzzzzzz
               (default level 6) and decompression of it
  hufts        hufts-segv.gz and the bug#33501 stream must be rejected
  mixed        round trip of the sizes 0..64, 32831..32833, 131071..131073,
               plus byte equality with the system gzip at levels 1..9
  unzip-valid  DEFLATE payload of the embedded .zip decodes to the text
  trailing-nul DEFLATE payloads of 'echo 0|gzip' etc. decode correctly,
               also when followed by the trailer and the test's extra bytes
All test data (strings, sizes, streams) is read from the copies of gzip's
test scripts in test/gzip-tests. The parts of those scripts that test the
gzip container or command line (exit codes, error messages, -f on
uncompressed data in mixed) do not apply to gzip_core.c.
Each test runs with the harness built with -O2 and with ASan/UBSan, each
without and with -DUNALIGNED_OK (the two variants of longest_match).
"""
import os, re, subprocess, sys, tempfile, zlib

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.join(HERE, '..', 'code', 'gzip_core.c')
TESTS = os.path.join(HERE, 'gzip-tests')
TIMEOUT = 20

work = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
os.makedirs(work, exist_ok=True)
failures = []

def path(name):
    return os.path.join(work, name)

def check(ok, what):
    print(('  ok    ' if ok else '  FAIL  ') + what)
    if not ok:
        failures.append(what)

def gzip_payload(member):
    """Raw DEFLATE data of a single gzip member (RFC 1952 header parsing)."""
    assert member[:3] == b'\x1f\x8b\x08', 'not a gzip member'
    flg, pos = member[3], 10
    if flg & 4:
        pos += 2 + int.from_bytes(member[pos:pos + 2], 'little')
    for bit in (8, 16):
        if flg & bit:
            pos = member.index(b'\0', pos) + 1
    if flg & 2:
        pos += 2
    return member[pos:]

def run(harness, *args):
    try:
        p = subprocess.run([harness] + list(args), capture_output=True,
                           timeout=TIMEOUT)
        return p.returncode, p.stderr.decode(errors='replace')
    except subprocess.TimeoutExpired:
        return 'timeout', ''

def compress(harness, data, level):
    with open(path('in'), 'wb') as f:
        f.write(data)
    rc, err = run(harness, 'c', path('in'), path('out'), str(level))
    if rc != 0:
        return None, rc, err
    with open(path('out'), 'rb') as f:
        return f.read(), rc, err

def inflate(harness, raw):
    with open(path('in.raw'), 'wb') as f:
        f.write(raw)
    rc, err = run(harness, 'd', path('in.raw'), path('out.raw'))
    if rc != 0:
        return None, rc, err
    with open(path('out.raw'), 'rb') as f:
        return f.read(), rc, err

def system_gzip_payload(data, level):
    out = subprocess.run(['gzip', '-%d' % level, '-n', '-c'], input=data,
                         capture_output=True, check=True).stdout
    return gzip_payload(out)[:-8]

def read_test(name):
    with open(os.path.join(TESTS, name), encoding='utf-8') as f:
        return f.read()

# --- test vectors, read from gzip's test scripts where practical ---------

def reference_vectors():
    src = read_test('reference')
    exp = src[src.index("<<EOF"):src.index("\nEOF\n")].split('\n')[1:]
    for line in exp:
        name, hexes = line.split(':', 1)
        yield name.encode(), bytes(int(h, 16) for h in hexes.split())

def unzip_valid_vector():
    src = read_test('unzip-valid')
    text = re.search(r"printf '%s\\n' \\\n(.*?) >exp", src, re.S).group(1)
    exp = ''.join(re.findall(r"'([^']*)'", text)).encode() + b'\n'
    blob = src[src.index('hex_printf_'):src.index('> test.gz')]
    z = bytes(int(h, 16) for h in re.findall(r'\\x([0-9a-f]{2})', blob))
    assert z[:4] == b'PK\x03\x04' and z[8] == 8   # local header, deflated
    start = 30 + int.from_bytes(z[26:28], 'little') \
               + int.from_bytes(z[28:30], 'little')
    end = z.index(b'PK\x07\x08', start)           # data descriptor
    return z[start:end], exp

def printf_bytes(fmt):
    """The bytes that the shell's printf writes for a format without %."""
    out, i = bytearray(), 0
    while i < len(fmt):
        m = re.match(r'\\([0-7]{1,3})', fmt[i:])
        if m:
            out.append(int(m.group(1), 8)); i += len(m.group(0))
        elif fmt.startswith('\\', i):
            out += {'n': b'\n', 't': b'\t', '\\': b'\\'}[fmt[i + 1]]; i += 2
        else:
            out += fmt[i].encode(); i += 1
    return bytes(out)

def hufts_vectors():
    """hufts-segv.gz and the gzip member that tests/hufts writes with printf."""
    with open(os.path.join(TESTS, 'hufts-segv.gz'), 'rb') as f:
        yield 'hufts-segv.gz', f.read()
    src = read_test('hufts')
    for fmt, name in re.findall(r"printf '([^'%]*)' > (\S+)", src):
        member = printf_bytes(fmt)
        if member[:2] == b'\x1f\x8b':
            yield name, member

def mixed_inputs():
    src = read_test('mixed')
    s = re.search(r'^in_str=(\S+)$', src, re.M).group(1).encode()
    doublings = re.search(r'^for i in ([^;]*); do in_str="\$in_str\$in_str"',
                          src, re.M).group(1).split()
    for _ in doublings:
        s += s
    last = int(re.search(r'test \$i = (\d+) && break', src).group(1))
    sizes = list(range(last + 1))
    for more in re.findall(r'^sizes="\$sizes ([\d ]+)"$', src, re.M):
        sizes += [int(n) for n in more.split()]
    for n in sizes:
        # printf %N.Ns pads to width N with spaces when s is shorter
        yield n, s[:n].rjust(n)

def trailing_nul_vectors():
    """(text, trailing bytes) for each "(echo TEXT | gzip; printf X)"."""
    src = read_test('trailing-nul')
    for text, fmt in re.findall(r"\(echo (\S+) \| gzip; printf '([^']*)'\)", src):
        yield (text + '\n').encode(), printf_bytes(fmt)

# --- the tests -----------------------------------------------------------

def test_reference(h):
    for name, member in reference_vectors():
        payload = gzip_payload(member)[:-8]
        ours, rc, err = compress(h, name, 6)
        check(ours == payload,
              'reference: compress %r == gzip output (%s)' % (name, payload.hex()
              if ours == payload else 'got %r rc=%s %s' % (ours and ours.hex(), rc, err)))
        back, rc, err = inflate(h, payload)
        check(back == name, 'reference: inflate %r (rc=%s)' % (name, rc))

def test_hufts(h):
    cases = [(name, gzip_payload(member)) for name, member in hufts_vectors()]
    assert len(cases) == 2
    for name, raw in cases:
        out, rc, err = inflate(h, raw)
        sanitizer = 'Sanitizer' in err or 'runtime error' in err
        check(out is None and rc not in ('timeout',) and not sanitizer
              and rc in (3,),
              'hufts: %s rejected as invalid (rc=%s%s)'
              % (name, rc, ', ' + err.strip().splitlines()[-1] if err.strip() else ''))

def test_mixed(h):
    inputs = list(mixed_inputs())
    for n, data in inputs:
        for level in range(1, 10):
            ours, rc, err = compress(h, data, level)
            ref = system_gzip_payload(data, level)
            if ours != ref:
                check(False, 'mixed: size %d level %d == system gzip (rc=%s %s)'
                      % (n, level, rc, err))
                break
            back, rc, err = inflate(h, ours)
            if back != data:
                check(False, 'mixed: size %d level %d round trip (rc=%s %s)'
                      % (n, level, rc, err))
                break
        else:
            continue
    check(not any(f.startswith('mixed') for f in failures),
          'mixed: %d sizes x 9 levels compress == system gzip, round trip'
          % len(inputs))

def test_unzip_valid(h):
    raw, exp = unzip_valid_vector()
    assert zlib.decompress(raw, -15) == exp      # sanity check of extraction
    out, rc, err = inflate(h, raw)
    check(out == exp, 'unzip-valid: inflate .zip payload (rc=%s %s)' % (rc, err))

def test_trailing_nul(h):
    vectors = list(trailing_nul_vectors())
    assert len(vectors) == 3
    for text, trailing in vectors:
        member = subprocess.run(['gzip', '-c'], input=text, capture_output=True,
                                check=True).stdout
        raw = gzip_payload(member)
        out, rc, err = inflate(h, raw[:-8])
        check(out == text, 'trailing-nul: inflate %r (rc=%s)' % (text, rc))
        # the decompressor stops after the final block: the gzip trailer and
        # the trailing bytes of the test are not read as DEFLATE data
        out, rc, err = inflate(h, raw + trailing)
        check(out == text, 'trailing-nul: inflate %r followed by trailer and %r (rc=%s)'
              % (text, trailing, rc))

SANITIZE = ['-fno-sanitize-recover=undefined', '-fno-omit-frame-pointer']
BUILDS = [('-O2', []),
          ('-O1 -g -fsanitize=address,undefined', SANITIZE),
          ('-O2 -DUNALIGNED_OK', []),
          ('-O1 -g -fsanitize=address,undefined -DUNALIGNED_OK', SANITIZE)]

for label, extra in BUILDS:
    h = path('harness')
    cmd = (['cc', '-std=c99', '-Wall', '-Wextra', '-Wno-unused-function']
           + label.split() + extra
           + ['-o', h, os.path.join(HERE, 'harness.c'), CORE])
    if subprocess.run(cmd).returncode != 0:
        check(False, 'build: cc ' + label)
        continue
    print('== cc ' + label)
    for t in (test_reference, test_hufts, test_mixed, test_unzip_valid,
              test_trailing_nul):
        t(h)

print('\n%d failure(s)' % len(failures))
sys.exit(1 if failures else 0)
