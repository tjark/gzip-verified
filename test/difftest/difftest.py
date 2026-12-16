#!/usr/bin/env python3
"""Differential testing of the extracted code against the system gzip.

Usage:
  difftest.py run   BATCH OUTDIR GEN:COUNT...  [--jobs N] [--seed S]
  difftest.py save  BATCH OUTDIR FILE GEN:COUNT... [--jobs N] [--seed S]
  difftest.py check BATCH FILE [--jobs N]

run    generates COUNT cases with each generator, asks the system gzip for
       the expected results and compares them with the extracted code, run through
       the batch driver BATCH (batch.c).  Mismatches go to OUTDIR.
save   does the same and also stores all requests with their expected
       results in FILE (a pickle), for later reruns without gzip.
check  reruns the requests in FILE against BATCH (another build or a
       mutant) and prints the number of failures.

Each case expands into requests (mode, level, input, capacity, expect),
where level + RSYNC stands for --rsyncable:
  expect = ('eq', bytes)  the extracted code must return 0 and produce exactly bytes
           ('eq', bytes, status)  the same for decompression, and exit_code must
                          be gzip's exit status (2 after trailing garbage, T5)
           ('err',)       the extracted code must return an error (files saved
                          before the error kinds below)
           ('err', KIND, bytes)  the extracted code must return the error code
                          for KIND and have produced exactly bytes, the output
                          that gzip wrote before it stopped:
                          'format' (gzip: format violated): 1 or 2;
                          'crc', 'length' (gzip: crc or length error): 1;
                          'eof' (gzip: unexpected end of file, T6): 4;
                          'header' (gzip: not in gzip format, not supported,
                          or wrong header checksum): -1
           ('err', KIND, bytes, status)  the same, and exit_code must be gzip's
                          exit status (where gzip sets its exit_code before
                          it stops: 'header' from one of gzip's messages,
                          'crc', 'length')
           ('err', 'header') / ('err', 'eof')  as above, output not compared
                          (files saved before)
           ('any',)       outcome not compared, only crashes and sanitizer
                          errors count (no longer generated; files saved before
                          T6 used it for unexpected end of file)
A hang (timeout) is a failure, except for ('any',) requests.
"""
import os, pickle, random, select, struct, subprocess, sys, tempfile, time, zlib
from multiprocessing import Pool

GZ_HEADER = b'\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\x03'

RSYNC = 0x80   # flag in the level byte: gzip --rsyncable

def gz_level_args(level):
    return ['-%d' % (level & ~RSYNC)] + (['--rsyncable'] if level & RSYNC else [])

def level_str(level):
    return '%d%s' % (level & ~RSYNC, ' --rsyncable' if level & RSYNC else '')

# ------------------------------------------------------------- the oracle

def gz_compress(data, level):
    out = subprocess.run(['gzip'] + gz_level_args(level) + ['-n', '-c'], input=data,
                         capture_output=True, check=True).stdout
    assert out[:4] == b'\x1f\x8b\x08\x00', 'unexpected gzip header'
    return out

def gz_member(payload, data):
    return GZ_HEADER + payload + struct.pack('<II', zlib.crc32(data), len(data) & 0xffffffff)

GZ_MAGICS = (b'\x1f\x8b', b'\x1f\x9e')

# gzip's messages for input that the extracted code must reject; for those about
# the header, unzip must return -1
GZ_REJECT_HEADER = ('not in gzip format', 'not supported', 'header checksum')
GZ_REJECT = ('format violated', 'crc error', 'length error', 'invalid compressed data')

def gz_compress_file(data, level, name, stamp):
    """gzip -LEVEL -c on a file with base name name and time stamp stamp."""
    with tempfile.TemporaryDirectory() as d:
        fn = os.path.join(os.fsencode(d), name)
        with open(fn, 'wb') as f:
            f.write(data)
        os.utime(fn, (stamp, stamp))
        p = subprocess.run(['gzip'] + gz_level_args(level) + ['-c', fn], capture_output=True)
        # time stamp 0 means "none": gzip stores 0 but warns (exit status 2)
        if p.returncode != 0 and not (stamp == 0 and p.returncode == 2 and
                                      b'timestamp out of range' in p.stderr):
            raise subprocess.CalledProcessError(p.returncode, p.args, p.stdout, p.stderr)
        return p.stdout

# gzip -d decompresses a later member that starts with one of these with unpack,
# unlzw or unlzh; the extracted code returns -1 there
OTHER_MAGICS = (b'\x1f\x1e', b'\x1f\x9d', b'\x1f\xa0')

def old_magic_as_new(c):
    """c with the old magic number 1f 9e replaced by 1f 8b, and the header CRC,
    if any and correct, recomputed, so that zlib reads the member."""
    if c[:2] != b'\x1f\x9e':
        return c
    n = b'\x1f\x8b' + c[2:]
    if len(c) < 10 or not c[3] & 2:
        return n
    p, f = 10, c[3]
    if f & 4:
        if len(c) < p + 2:
            return n
        p += 2 + int.from_bytes(c[p:p + 2], 'little')
    for bit in (8, 16):
        if f & bit:
            q = c.find(b'\0', p)
            if q < 0:
                return n
            p = q + 1
    if len(c) < p + 2 or int.from_bytes(c[p:p + 2], 'little') != zlib.crc32(c[:p]) & 0xffff:
        return n
    return n[:p] + (zlib.crc32(n[:p]) & 0xffff).to_bytes(2, 'little') + n[p + 2:]

def later_members(data):
    """The offsets after the first, second, ... member, as far as zlib decodes
    the members (with the old magic number read as the new one)."""
    pos, ends = 0, []
    while True:
        chunk = old_magic_as_new(data[pos:])
        if chunk[:2] != b'\x1f\x8b':
            return ends
        d = zlib.decompressobj(31)
        try:
            d.decompress(chunk)
        except zlib.error:
            return ends
        if not d.eof or not d.unused_data:
            return ends
        pos = len(data) - len(d.unused_data)
        ends.append(pos)

def gz_decompress_expect(member):
    """Expected result for the extracted code on member, from gzip -dc."""
    if member[:4] == b'PK\x03\x04' or member[:2] in OTHER_MAGICS:
        # gzip -d also reads zip, pack, LZW and LZH files; the extracted code does not
        return ('err', 'header'), 0
    if any(member[e:e + 2] in OTHER_MAGICS for e in later_members(member)):
        # nor later members in pack, LZW or LZH format
        return ('err', 'header'), 0
    p = subprocess.run(['gzip', '-dc'], input=member, capture_output=True)
    err = p.stderr.decode(errors='replace')
    if any(m in err for m in GZ_REJECT_HEADER):
        return ('err', 'header', p.stdout, p.returncode), len(p.stdout)
    if 'crc error' in err:
        return ('err', 'crc', p.stdout, p.returncode), len(p.stdout)
    if 'length error' in err:
        return ('err', 'length', p.stdout, p.returncode), len(p.stdout)
    if 'format violated' in err:
        return ('err', 'format', p.stdout), len(p.stdout)
    if any(m in err for m in GZ_REJECT):
        return ('other', err.strip()), len(p.stdout)
    if 'unexpected end of file' in err:
        return ('err', 'eof', p.stdout), len(p.stdout)
    if p.returncode == 0 or 'trailing garbage ignored' in err:
        return ('eq', p.stdout, p.returncode), len(p.stdout)
    return ('other', err.strip()), len(p.stdout)

def decompress_request(member):
    exp, n = gz_decompress_expect(member)
    return ('d', 0, member, n + 4096, exp)

# --------------------------------------------------------- batch driver

class Batch:
    def __init__(self, path, env=None):
        self.path = path
        self.env = env                 # extra environment variables (batch.c)
        self.start()

    def start(self):
        self.p = subprocess.Popen([self.path], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  env=self.env and dict(os.environ, **self.env))

    def read(self, n, deadline):
        buf = b''
        fd = self.p.stdout.fileno()
        while len(buf) < n:
            left = deadline - time.time()
            if left <= 0 or not select.select([fd], [], [], left)[0]:
                return None
            chunk = os.read(fd, n - len(buf))
            if not chunk:
                return b'EOF'
            buf += chunk
        return buf

    def stop(self):
        """Stop the driver: SIGTERM first (so it can write coverage data)."""
        self.p.terminate()
        try:
            self.p.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.p.kill()

    def restart(self):
        self.stop()
        err = self.p.stderr.read().decode(errors='replace')
        self.p.wait()
        self.start()
        return err

    def call(self, mode, level, data, cap, quick=False):
        """(ret, overflow, output, exit_code) or ('hang', msg) or ('crash', msg)."""
        timeout = (2 if quick else 20) + len(data) / 2e6 + cap / 2e7
        try:
            self.p.stdin.write(mode.encode() + bytes([level]) +
                               struct.pack('<II', len(data), cap) + data)
            self.p.stdin.flush()
        except BrokenPipeError:
            return ('crash', self.restart())
        deadline = time.time() + timeout
        hd = self.read(16, deadline)
        if hd is None:
            return ('hang', self.restart())
        if hd == b'EOF' or len(hd) < 16:
            return ('crash', self.restart())
        ret, ovf, ec, n = struct.unpack('<IIII', hd)
        out = self.read(n, deadline) if n else b''
        if out is None or out == b'EOF':
            return ('crash', self.restart())
        return (ret, ovf, out, ec)

def judge(res, exp):
    """None if the result is acceptable, else a description."""
    if exp[0] == 'other':
        return 'gzip gave an unexpected message: %s' % exp[1]
    if res[0] in ('hang', 'crash'):
        if exp[0] == 'any' and res[0] == 'hang':
            return None
        return '%s: %s' % (res[0], res[1][-2000:])
    ret, ovf, out, ec = res
    if exp[0] == 'any':
        return None
    if exp[0] == 'err':
        if ret == 0:
            return 'gzip rejects, the extracted code accepts (%d bytes)' % len(out)
        want = {'header': (0xffffffff,), 'eof': (4,), 'crc': (1,), 'length': (1,),
                'format': (1, 2)}
        if len(exp) > 1 and ret not in want[exp[1]]:
            return 'gzip: %s, the extracted code returned %d, not %s' % (
                exp[1], ret if ret != 0xffffffff else -1,
                ' or '.join(str(c if c != 0xffffffff else -1) for c in want[exp[1]]))
        if len(exp) > 2 and out != exp[2]:
            k = next((i for i in range(min(len(out), len(exp[2])))
                      if out[i] != exp[2][i]), min(len(out), len(exp[2])))
            return 'gzip: %s; output before the error differs at byte %d (lengths %d vs %d)' % (
                exp[1], k, len(out), len(exp[2]))
        if len(exp) > 3 and ec != exp[3]:
            return 'gzip: %s, exit status %d; exit_code is %d' % (exp[1], exp[3], ec)
        return None
    if ret != 0:
        return 'the extracted code returned %d, gzip succeeds' % ret
    if ovf:
        return 'the extracted code overflowed its output buffer'
    if out != exp[1]:
        k = next((i for i in range(min(len(out), len(exp[1])))
                  if out[i] != exp[1][i]), min(len(out), len(exp[1])))
        return 'output differs at byte %d (lengths %d vs %d)' % (k, len(out), len(exp[1]))
    if len(exp) > 2 and ec != exp[2]:
        return 'gzip exits with status %d, exit_code is %d' % (exp[2], ec)
    return None

# ------------------------------------------------------------ generators

def text_like(r, n, alpha=None, order=2):
    """Markov-ish text over a random alphabet."""
    alpha = alpha or bytes(r.sample(range(256), r.randint(2, 96)))
    table = {}
    out = bytearray(r.choice(alpha) for _ in range(order))
    while len(out) < n:
        key = bytes(out[-order:])
        if key not in table:
            table[key] = bytes(r.choice(alpha) for _ in range(r.randint(1, 4)))
        out.append(r.choice(table[key]))
    return bytes(out[:n])

def periodic(r, n, p):
    unit = bytes(r.randrange(256) for _ in range(p))
    return (unit * (n // p + 1))[:n]

INTERESTING = sorted({0, 1, 2, 3, 4, 257, 258, 259, 4095, 4096, 4097,
                      0x1000 * 8, 32506, 32507, 32768 - 262, 32767, 32768, 32769,
                      65536 - 262, 65535, 65536, 65537, 65536 + 258, 98304, 131072})

def gen_sizes(r):
    n = max(0, r.choice(INTERESTING) + r.randint(-3, 3))
    kind = r.randrange(5)
    if kind == 0: return bytes(n)
    if kind == 1: return r.randbytes(n)
    if kind == 2: return text_like(r, n)
    if kind == 3: return periodic(r, n, r.randint(1, 300))
    return bytes(r.choice(b'ab') for _ in range(n))

def gen_periodic(r):
    p = r.randint(1, 300)
    return periodic(r, r.randint(2 * p, 70000), p)

def gen_text(r):
    return text_like(r, r.choice([r.randint(0, 2000), r.randint(2000, 200000)]),
                     order=r.randint(1, 4))

def gen_mixed(r):
    """Runs, random bytes, repeats at chosen distances (TOO_FAR, MAX_DIST...)."""
    out = bytearray()
    target = r.randint(1000, 300000)
    while len(out) < target:
        k = r.randrange(5)
        if k == 0:
            out += bytes([r.randrange(256)]) * r.randint(1, 1000)
        elif k == 1:
            out += r.randbytes(r.randint(1, 3000))
        elif k == 2 and out:
            d = min(len(out), r.choice([1, 2, 3, 258, 4095, 4096, 4097, 32506, 32507,
                                        32768, r.randint(1, 40000)]))
            ln = r.choice([3, 4, 5, 257, 258, 259, r.randint(3, 600)])
            for _ in range(ln):
                out.append(out[-d])
        elif k == 3:
            out += text_like(r, r.randint(10, 5000))
        else:
            w = r.randbytes(r.randint(3, 6))
            for _ in range(r.randint(10, 2000)):     # long hash chains
                out += w + bytes([r.randrange(256)])
    return bytes(out)

def gen_chains(r):
    """Many strings sharing their first 3 bytes: long hash chains."""
    pre = r.randbytes(3)
    alpha = r.randint(2, 256)
    return b''.join(pre + bytes(r.randrange(alpha) for _ in range(r.randint(0, 8)))
                    for _ in range(r.randint(100, 20000)))

def gen_literals(r):
    """Fill the literal or the distance buffer (0x8000 entries)."""
    if r.random() < 0.5:
        return r.randbytes(r.randint(0x8000 - 10, 0x8000 * 3))
    unit = r.randbytes(r.randint(1, 4))
    out = bytearray()
    while len(out) < r.randint(0x8000 * 3, 0x8000 * 6):
        out += unit + r.randbytes(1) + unit[:3]
    return bytes(out)

def gen_unique(r):
    """All byte pairs once each, in random order (a de Bruijn sequence), so
    that no three bytes occur twice: no match, and no gain from Huffman
    codes.  The second block starts before the window once the window has
    moved, so it cannot be stored (flush_block with buf == -1)."""
    nxt = [r.sample(range(256), 256) for _ in range(256)]
    stack, out = [r.randrange(256)], []
    while stack:                               # an Eulerian circuit
        if nxt[stack[-1]]:
            stack.append(nxt[stack[-1]].pop())
        else:
            out.append(stack.pop())
    return bytes(out) + r.choice([b'', r.randbytes(r.randint(0, 70000))])

def gen_tiny(r):
    """At most 12 bytes over one to three letters: the input ends within
    MIN_LOOKAHEAD of its start (lm_init, the last literals)."""
    alpha = r.sample(range(256), r.randint(1, 3))
    n = r.choice([0, 1, 1, 2, 3, 4, r.randint(5, 12)])
    return bytes(r.choice(alpha) for _ in range(n))

def gen_onedist(r):
    """Distinct bytes, then one or two units of distinct bytes repeated:
    every match of a unit has the same distance, so that the distance tree
    has a single code (build_tree adds a second one)."""
    out = bytearray(r.sample(range(256), r.choice([0, 0, r.randint(1, 200)])))
    for _ in range(r.choice([1, 1, 2])):
        d = r.choice([1, 2, 3, 4, r.randint(1, 8), r.randint(1, 256)])
        unit = bytes(r.sample(range(256), d))
        out += unit * (r.randint(2 * d + 3, 20000) // d + 1)
    return bytes(out)

# deflate.c's configuration_table: good_length, max_lazy, nice_length, max_chain
CONFIG = {1: (4, 4, 8, 4), 2: (4, 5, 16, 8), 3: (4, 6, 32, 32), 4: (4, 4, 16, 16),
          5: (8, 16, 32, 32), 6: (8, 16, 128, 128), 7: (8, 32, 128, 256),
          8: (32, 128, 258, 1024), 9: (32, 258, 258, 4096)}

def gen_config(r, lev):
    """Random bytes with strings z placed so that the output at level lev
    depends on each number of its row of the configuration table being
    exactly what it is: a match of length nice_length - 1, nice_length or
    nice_length + 1 in front of a longer, older one; a match of about
    max_lazy with a longer one at the next position (levels 1 to 3: a
    later match that starts inside it); a match with about max_chain
    newer strings of the same first three bytes in front of it; and,
    after a match of about good_length, a longer one a quarter to all of
    max_chain down the chain.  Runs of one byte in between keep the blocks
    from being stored."""
    good, lazy, nice, chain = CONFIG[lev]
    fill = lambda: r.randbytes(r.randint(0, 50))
    other = lambda b: bytes([(b + r.randint(1, 255)) % 256])
    def decoys(z, m):          # m strings that share only their first 3 bytes with z
        k = 5 if m > 300 else 6
        return b''.join(z[:3] + other(z[3]) + r.randbytes(k - 4) for _ in range(m))
    parts = []
    for delta in (-1, 0, 1):
        v = min(max(nice + delta, 3), 257)
        z = r.randbytes(min(v + r.randint(1, 30), 300))
        parts.append(z + fill() + z[:v] + other(z[v]) + fill() + z)
        if lev > 3:
            v = min(max(lazy + delta, 3), 257)
            z = r.randbytes(v + (12 if v <= 240 else 2))
            parts.append(z[:v] + other(z[v]) + fill() + other(z[0]) + z[1:] + fill() + z)
            v = max(good + delta, 3)
            z = r.randbytes(v + 12)
            parts.append(z[:v] + other(z[v]) + fill() + other(z[0]) + z[1:]
                         + decoys(z[1:], r.randint(chain // 4, chain - 1)) + z)
        else:
            v = max(lazy + delta, 4)
            z = r.randbytes(v + 3)
            x = other(z[v]); t = other(x[0]); q = other(t[0])
            parts.append(z[:v] + x + fill() + z[:v] + t + fill() + z[1:v] + q)
        z = r.randbytes(r.randint(8, 40))
        parts.append(z + fill() + decoys(z, max(chain + delta - 1, 0)) + z)
    r.shuffle(parts)
    run = lambda: bytes([r.randrange(256)]) * r.randint(200, 400)
    return b''.join(run() + fill() + p for p in parts) + fill()

def gen_tail(r):
    """More than 64 KB over 16 letters (so that the blocks are not stored):
    the window has moved and holds old bytes behind the end of the input,
    of which fill_window clears two.  The input ends with a string that
    occurs a few times before, followed by what longest_match then finds
    behind the end, and by what it would find there if one, three or four
    bytes were cleared: the candidates differ in how far they match behind
    the end."""
    n = 0x10000 + 0x8000 * r.choice([0, 0, 1]) + r.randint(300, 0x7fff)
    data = bytearray(r.choices(r.sample(range(1, 256), 16), k=n))
    w = r.randbytes(r.randint(3, 6))
    old = bytes(data[n - 0x8000:n - 0x8000 + 8])   # behind the end of the window
    pos = n - len(w)
    data[pos:] = w
    for cleared in r.sample([1, 2, 3, 4], 4):
        after = bytes(cleared) + old[cleared:]
        a = r.randint(3, 7)
        c = w + after[:a] + bytes([after[a] ^ r.randint(1, 255)])
        pos -= len(c) + r.randint(0, 300)
        data[pos:pos + len(c)] = c
    return bytes(data)

_FILES = None
def all_files():
    global _FILES
    if _FILES is None:
        _FILES = []
        for top in ('/usr/share/doc', '/usr/share/man', '/usr/bin', '/usr/lib/x86_64-linux-gnu',
                    '/usr/share/locale', '/usr/share/icons', '/usr/share/fonts'):
            for d, _, fs in os.walk(top):
                for f in fs:
                    p = os.path.join(d, f)
                    if os.path.isfile(p) and not os.path.islink(p):
                        _FILES.append(p)
        _FILES.sort()
    return _FILES

def gen_file(r):
    files = all_files()
    p = files[r.randrange(len(files))]
    try:
        with open(p, 'rb') as f:
            data = f.read(4 << 20)
    except OSError:
        return b''
    if r.random() < 0.3 and len(data) > 10:
        a = r.randrange(len(data)); data = data[a:a + r.randint(1, 200000)]
    return data

def gen_big(r):
    """A file of 30 to 120 MB from concatenated system files."""
    files = all_files()
    target = r.randint(30, 120) << 20
    out = bytearray()
    while len(out) < target:
        p = files[r.randrange(len(files))]
        try:
            with open(p, 'rb') as f:
                out += f.read(target - len(out))
        except OSError:
            pass
    return bytes(out)

# --- hand-made DEFLATE streams

class Bits:
    def __init__(self):
        self.out = bytearray(); self.acc = 0; self.n = 0
    def put(self, v, k):
        self.acc |= v << self.n; self.n += k
        while self.n >= 8:
            self.out.append(self.acc & 255); self.acc >>= 8; self.n -= 8
    def code(self, c, k):
        self.put(int(format(c, '0%db' % k)[::-1], 2) if k else 0, k)
    def align(self):
        if self.n % 8: self.put(0, 8 - self.n % 8)
    def bytes(self):
        return bytes(self.out) + (bytes([self.acc]) if self.n else b'')

def canonical(lens):
    mx = max(lens + [0]); cnt = [0] * (mx + 2)
    for l in lens:
        if l: cnt[l] += 1
    code, nxt = 0, [0] * (mx + 2)
    for b in range(1, mx + 1):
        code = (code + cnt[b - 1]) << 1; nxt[b] = code
    res = {}
    for s, l in enumerate(lens):
        if l: res[s] = (nxt[l], l); nxt[l] += 1
    return res

def huffman_lens(freq, n, maxlen):
    import heapq
    syms = [s for s in range(n) if freq[s]]
    lens = [0] * n
    if len(syms) == 1:
        lens[syms[0]] = 1; return lens
    for _ in range(20):
        heap = [(freq[s], i, [s]) for i, s in enumerate(syms)]
        heapq.heapify(heap); k = len(heap); lens = [0] * n
        while len(heap) > 1:
            f1, _, a = heapq.heappop(heap); f2, _, b = heapq.heappop(heap)
            for s in a + b: lens[s] += 1
            heapq.heappush(heap, (f1 + f2, k, a + b)); k += 1
        if max(lens) <= maxlen: return lens
        freq = [f and (f + 7) // 2 for f in freq]
    return None

LEN_BASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
LEN_EXTRA = [0]*8 + [1]*4 + [2]*4 + [3]*4 + [4]*4 + [5]*4 + [0]
DIST_BASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,
             2049,3073,4097,6145,8193,12289,16385,24577]
DIST_EXTRA = [0,0,0,0] + [k for k in range(1, 14) for _ in (0, 1)]
BORDER = [16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
FIXED_LIT = [8]*144 + [9]*112 + [7]*24 + [8]*8

def len_sym(l):
    if l == 258: return 285, 0
    c = max(i for i in range(29) if LEN_BASE[i] <= l)
    return 257 + c, l - LEN_BASE[c]

def dist_sym(d):
    c = max(i for i in range(30) if DIST_BASE[i] <= d)
    return c, d - DIST_BASE[c]

def tokens(r, produced, n, maxdist_ok=True):
    """Random literals and copies; distances usually within the output."""
    ts = []
    for _ in range(n):
        if r.random() < 0.5 or produced == 0:
            ts.append(r.randrange(256)); produced += 1
        else:
            limit = min(produced, 32768)
            if not maxdist_ok and r.random() < 0.02:
                d = r.randint(1, 32768)            # possibly before the start
            else:
                d = r.choice([1, 2, limit, r.randint(1, limit), r.randint(1, min(limit, 64))])
            l = r.choice([3, 4, 258, 257, 10, 11, r.randint(3, 258)])
            ts.append((l, d)); produced += l
    return ts, produced

def put_tokens(w, lc, dc, ts):
    for t in ts:
        if isinstance(t, int):
            w.code(*lc[t])
        else:
            s, e = len_sym(t[0]); w.code(*lc[s]); w.put(e, LEN_EXTRA[s - 257])
            s, e = dist_sym(t[1]); w.code(*dc[s]); w.put(e, DIST_EXTRA[s])

def rle_lengths(r, seq, mix=False):
    """The code lengths seq as items (symbol, extra bits).  With mix, a run
    of zeros is often split into a 17 or 18 and a 16 that repeats the zero
    (which the compressor never writes)."""
    items, i = [], 0
    while i < len(seq):
        l = seq[i]; j = i
        while j < len(seq) and seq[j] == l: j += 1
        run = j - i
        if mix and l == 0 and run >= 3 and items and items[-1][0] in (17, 18):
            k = min(run, r.randint(3, 6)); items.append((16, k - 3)); i += k
        elif l == 0 and run >= 3 and r.random() < 0.9:
            k = min(run, 138 if run >= 11 else 10)
            if mix and k >= 6: k = r.randint(3, k - 3)
            if k >= 11: items.append((18, k - 11))
            else: items.append((17, k - 3))
            i += k
        elif i > 0 and seq[i - 1] == l and run >= 3 and r.random() < 0.9:
            k = min(run, 6); items.append((16, k - 3)); i += k
        else:
            items.append((l, None)); i += 1
    return items

def dynamic_block(r, w, final, produced, mode, maxtok=3000):
    ts, produced = tokens(r, produced, r.randint(0, maxtok), maxdist_ok=(mode != 'far'))
    lf = [0] * 286; df = [0] * 30
    for t in ts:
        if isinstance(t, int): lf[t] += 1
        else: lf[len_sym(t[0])[0]] += 1; df[dist_sym(t[1])[0]] += 1
    lf[256] += 1
    for s in range(286):                       # random unused symbols
        if r.random() < 0.05: lf[s] += r.randint(1, 5)
    if r.random() < 0.3:
        for s in range(30):
            if r.random() < 0.2: df[s] += 1
    ll = huffman_lens(lf, 286, 15)
    dl = huffman_lens(df, 30, 15) if any(df) else [0] * 30
    if ll is None or dl is None:
        return None, produced
    nl = max(257, max(i + 1 for i, l in enumerate(ll) if l))
    nd = max(1, max((i + 1 for i, l in enumerate(dl) if l), default=1))
    if mode == 'bad' and r.random() < 0.5:     # damage a code
        k = r.randrange(nl)
        ll[k] = max(0, min(15, ll[k] + r.choice([-1, 1])))
    seq = ll[:nl] + dl[:nd]
    items = rle_lengths(r, seq)
    if mode == 'bad' and r.random() < 0.3:
        items.insert(0, (16, r.randint(0, 3)))   # repeat at the start
    cf = [0] * 19
    for s, _ in items: cf[s] += 1
    cl = huffman_lens(cf, 19, 7)
    if cl is None:
        return None, produced
    order = [cl[s] for s in BORDER]
    hc = max(4, max(i + 1 for i, l in enumerate(order) if l))
    w.put(final, 1); w.put(2, 2); w.put(nl - 257, 5); w.put(nd - 1, 5); w.put(hc - 4, 4)
    for l in order[:hc]: w.put(l, 3)
    cc = canonical(cl)
    for s, x in items:
        w.code(*cc[s])
        if s == 16: w.put(x, 2)
        elif s == 17: w.put(x, 3)
        elif s == 18: w.put(x, 7)
    lc, dc = canonical(ll), canonical(dl)
    try:
        put_tokens(w, lc, dc, ts)
        w.code(*lc[256])
    except KeyError:          # a damaged code lost a needed symbol
        return None, produced
    return ts, produced

def gen_stream(r, mode='ok'):
    """A random DEFLATE stream as a gzip member, and its intended output."""
    w = Bits(); produced = 0
    nblocks = r.randint(1, 12)
    for b in range(nblocks):
        final = int(b == nblocks - 1)
        t = r.choice(['stored', 'fixed', 'dynamic', 'dynamic'])
        if t == 'stored':
            w.put(final, 1); w.put(0, 2); w.align()
            n = r.choice([0, 1, r.randint(0, 3000), r.randint(0, 65535)])
            w.put(n, 16); w.put(0xffff ^ n if mode != 'bad' or r.random() < 0.9 else n, 16)
            for x in r.randbytes(n): w.put(x, 8)
            produced += n
        elif t == 'fixed':
            ts, produced = tokens(r, produced, r.randint(0, 3000), maxdist_ok=(mode != 'far'))
            w.put(final, 1); w.put(1, 2)
            lc = canonical(FIXED_LIT); dc = canonical([5] * 32)
            put_tokens(w, lc, dc, ts)
            if mode == 'bad' and r.random() < 0.1:
                w.code(*lc[r.choice([286, 287])]); w.code(*dc[r.choice([30, 31])])
            w.code(*lc[256])
        else:
            ts, produced = dynamic_block(r, w, final, produced, mode)
            if ts is None:
                return None
    raw = w.bytes()
    # the trailer is computed by decoding with zlib where possible
    try:
        data = zlib.decompressobj(-15).decompress(raw)
    except zlib.error:
        data = b''
    return gz_member(raw, data)

def lengths_block(w, final, ll, dl, r, mix=False):
    """A dynamic block header for the given (possibly invalid) code lengths."""
    items = rle_lengths(r, ll + dl, mix)
    cf = [0] * 19
    for sym, _ in items: cf[sym] += 1
    cl = huffman_lens(cf, 19, 7) or [5 if c else 0 for c in cf]
    dyn_header(w, final, len(ll), len(dl), cl, items)

def dyn_header(w, final, nl, nd, cl, items):
    """A dynamic block header: the counts, the lengths cl of the bit-length
    code (which need not be a code), and the items (symbol, extra bits) in
    the canonical code of cl."""
    order = [cl[x] for x in BORDER]
    hc = max(4, max((i + 1 for i, l in enumerate(order) if l), default=4))
    w.put(final, 1); w.put(2, 2); w.put(nl - 257, 5); w.put(nd - 1, 5); w.put(hc - 4, 4)
    for l in order[:hc]: w.put(l, 3)
    cc = canonical(cl)
    for sym, x in items:
        w.code(*cc[sym])
        if sym == 16: w.put(x, 2)
        elif sym == 17: w.put(x, 3)
        elif sym == 18: w.put(x, 7)

def gen_huft(r):
    """Dynamic blocks with long and incomplete codes, which make huft_build
    build its largest tables (T12), after a few valid blocks."""
    w = Bits()
    for _ in range(r.choice([0, 0, 1, 3])):    # some output before
        w.put(0, 1); w.put(1, 2)
        lc = canonical(FIXED_LIT)
        for x in r.randbytes(r.randint(0, 5000)): w.code(*lc[x])
        w.code(*lc[256])
    kind = r.choice(['dist', 'dist', 'lit', 'both'])
    long = lambda: r.choice([12, 13, 14, 14, 15, 15])
    if kind == 'dist':                          # complete literal code
        ll = [0] * 257; ll[65] = 1; ll[256] = 1
        if r.random() < 0.5:                    # or a bigger complete one
            ll = huffman_lens([r.randint(1, 1000) for _ in range(286)], 286, 15)
    else:
        n = r.randint(257, 286)
        ll = [long() if r.random() < r.choice([0.01, 0.1, 0.5]) else 0 for _ in range(n)]
        ll[256] = long()
        if r.random() < 0.3:
            ll[r.randrange(n)] = r.randint(1, 11)
    if kind == 'lit':
        dl = [r.randint(1, 15) for _ in range(r.randint(1, 30))]
    else:
        nd = r.randint(1, 30)
        dl = [long() if r.random() < r.choice([0.1, 0.5, 1]) else 0 for _ in range(nd)]
        if r.random() < 0.3:
            dl = [0] * nd; dl[0] = 14; dl[-1] = 15
        if not any(dl): dl[0] = long()
    lengths_block(w, 1, ll, dl, r)
    for x in r.randbytes(r.randint(0, 64)): w.put(x, 8)
    raw = w.bytes()
    try:
        data = zlib.decompressobj(-15).decompress(raw)
    except zlib.error:
        data = b''
    return gz_member(raw, data)

def stored_block(r, w, final, n):
    w.put(final, 1); w.put(0, 2); w.align()
    w.put(n, 16); w.put(0xffff ^ n, 16)
    w.out += r.randbytes(n)

def stream_member(raw):
    """The gzip member around the DEFLATE stream raw (decoded with zlib)."""
    try:
        data = zlib.decompressobj(-15).decompress(raw)
    except zlib.error:
        data = b''
    return gz_member(raw, data)

INBUF = 0x8000   # INBUFSIZ of the extracted code (gzip.h)

def gen_refill(r):
    """Many small blocks, placed behind a stored block so that the input
    buffer runs empty at the start of one of them or a few bytes into it
    (fill_inbuf called from each NEEDBITS in turn)."""
    s = Bits(); produced = 20000; starts = []
    n = r.randint(5, 60)
    for b in range(n):
        final = int(b == n - 1)
        starts.append(len(s.out))
        t = r.choice(['stored', 'fixed', 'dynamic', 'dynamic'])
        if t == 'stored':
            k = r.randint(0, 10)
            stored_block(r, s, final, k); produced += k
        elif t == 'fixed':
            ts, produced = tokens(r, produced, r.randint(0, 8))
            s.put(final, 1); s.put(1, 2)
            lc = canonical(FIXED_LIT)
            put_tokens(s, lc, canonical([5] * 32), ts)
            s.code(*lc[256])
        else:
            ts, produced = dynamic_block(r, s, final, produced, 'ok', maxtok=8)
            if ts is None:
                return None
    section = s.bytes()
    at = min(len(section), r.choice(starts) + r.choice([0, 1, 1, 2, 3, r.randint(0, 40)]))
    w = Bits()
    stored_block(r, w, 0, r.choice([1, 1, 2]) * INBUF - len(GZ_HEADER) - 5 - at)
    return stream_member(w.bytes() + section)

def gen_full_inbuf(r):
    """A member that ends exactly where the input buffer ends (input_eof),
    followed by nothing, another member, zero bytes or garbage."""
    w = Bits()
    lc = canonical(FIXED_LIT)
    for _ in range(r.randint(0, 3)):
        w.put(0, 1); w.put(1, 2)
        for x in r.randbytes(r.randint(0, 3000)): w.code(*lc[x])
        w.code(*lc[256])
    w.put(1, 1); w.put(0, 2); w.align()
    n = -(len(GZ_HEADER) + len(w.out) + 4 + 8) % INBUF
    if r.random() < 0.3: n += INBUF
    w.put(n, 16); w.put(0xffff ^ n, 16)
    w.out += r.randbytes(n)
    m = stream_member(w.bytes())
    assert len(m) % INBUF == 0
    return m + r.choice([b'', b'', gz_compress(r.randbytes(r.randint(0, 100)), r.randint(1, 9)),
                         bytes(r.randint(1, 100)), r.randbytes(r.randint(1, 10)),
                         b'\x1f', b'\x1f\x8b'])

def deep_lens(r, n, maxlen=15):
    """The lengths of a complete code with n words, many of them long (a
    single word has length 1)."""
    lens = [1, 1] if n > 1 else [1]
    while len(lens) < n:
        c = [i for i, l in enumerate(lens) if l < maxlen]
        i = max(r.sample(c, min(len(c), 3)), key=lambda i: lens[i]) if r.random() < 0.7 else r.choice(c)
        lens[i] += 1; lens.append(lens[i])
    r.shuffle(lens)
    return lens

def other_len(r, l, maxlen):
    """l - 1 or l + 1, within 1..maxlen."""
    return l + (1 if l == 1 else -1 if l == maxlen else r.choice([-1, 1]))

def deep_codes(r, lengths=True):
    """Code lengths (ll, dl) of a dynamic block with long codes for a few
    literals, the end of the block and, if lengths is set, some lengths
    and distances."""
    syms = r.sample(range(256), r.randint(2, 60)) + [256]
    dsyms = []
    if lengths:
        syms += r.sample(range(257, 286), r.randint(1, 12))
        dsyms = r.sample(range(30), r.randint(1, 30))
    ll = [0] * (max(syms) + 1)
    for s, l in zip(syms, deep_lens(r, len(syms))): ll[s] = l
    dl = [0] * (max(dsyms) + 1 if dsyms else 1)
    for s, l in zip(dsyms, deep_lens(r, len(dsyms))): dl[s] = l
    return ll, dl

def deep_tokens(r, w, ll, dl, produced, n):
    """n random symbols of the codes ll and dl, all equally likely; a copy
    only if its distance lies within the produced bytes."""
    lc, dc = canonical(ll), canonical(dl)
    lits = [s for s in lc if s < 256]; lens = [s for s in lc if s > 256]
    for _ in range(n):
        s = r.choice(lens) if lens and dc and r.random() < 0.4 else r.choice(lits)
        if s > 256:
            ds = r.choice(list(dc))
            d = DIST_BASE[ds] + r.randrange(1 << DIST_EXTRA[ds])
            if d > produced:
                s = r.choice(lits)
        w.code(*lc[s])
        if s < 256:
            produced += 1
        else:
            e = r.randrange(1 << LEN_EXTRA[s - 257])
            w.put(e, LEN_EXTRA[s - 257])
            w.code(*dc[ds]); w.put(d - DIST_BASE[ds], DIST_EXTRA[ds])
            produced += 258 if s == 285 else LEN_BASE[s - 257] + e
    return produced

def gen_deep(r):
    """Dynamic blocks whose codes are complete and long (up to 15 bits, so
    that huft_build makes tables of two and three levels) and whose symbols
    are all used about equally often, after a stored block that puts the
    larger distances in range."""
    w = Bits()
    produced = r.choice([0, 0, r.randint(1, 40000)])
    if produced:
        stored_block(r, w, 0, produced)
    n = r.randint(1, 3)
    for b in range(n):
        ll, dl = deep_codes(r)
        lengths_block(w, int(b == n - 1), ll, dl, r, mix=True)
        produced = deep_tokens(r, w, ll, dl, produced, r.randint(0, 200))
        w.code(*canonical(ll)[256])
    return stream_member(w.bytes())

def gen_shifted(r):
    """A dynamic block of a few literals whose end-of-block code is its
    shortest, as the last block of eight members: behind a fixed block of
    10 to 17 bits, so that it ends at each position in a byte, with up to
    15 bits left in the bit buffer (which gzip_inflate gives back)."""
    w = Rec()
    ll, dl = deep_codes(r, lengths=False)
    s = min((s for s in range(257) if ll[s]), key=lambda s: ll[s])
    ll[s], ll[256] = ll[256], ll[s]
    lengths_block(w, 1, ll, dl, r)
    deep_tokens(r, w, ll, dl, 0, r.randint(0, 30))
    w.code(*canonical(ll)[256])
    lc = canonical(FIXED_LIT)
    ms = []
    for t in range(8):
        f = Bits()
        f.put(0, 1); f.put(1, 2)
        for _ in range(t): f.code(*lc[r.randint(144, 255)])
        f.code(*lc[256])
        for v, k in w.ops: f.put(v, k)
        ms.append(stream_member(f.bytes()))
    return ms

class Rec(Bits):
    """Bits that remembers what was put, to write it again elsewhere."""
    def __init__(self):
        Bits.__init__(self); self.ops = []
    def put(self, v, k):
        self.ops.append((v, k)); Bits.put(self, v, k)

ERRORS = ['type', 'stored', 'counts', 'blcode', 'blunused', 'repeat16', 'repeat17', 'repeat18',
          'litcode', 'distcode', 'nodist', 'onedist', 'fixed', 'far']

def gen_error(r, kind):
    """The DEFLATE data of a member whose last block has one error: a wrong
    block type, stored length or number of codes, bit lengths that are not
    a code or leave the code lengths incomplete or oversubscribed, a
    repeat past the last code length, an unused code, a distance without
    a distance code, or a distance before the start of the output.
    In front of that block there may be stored blocks of more than 32 KB
    (so that the window has been written once) and a block that makes the
    error end at the end of a byte.  Returns the bytes up to the error and,
    if the block could go on, the bytes with 70000 more literals and the
    end of the block."""
    w = Rec()
    cont = None                # literal code and literals, if the block could go on
    if kind == 'type':
        w.put(1, 1); w.put(3, 2)
    elif kind == 'stored':
        pass                   # written below: it depends on the position
    elif kind == 'counts':
        nl, nd = r.choice([(287, r.randint(1, 30)), (288, r.randint(1, 30)),
                           (r.randint(257, 286), 31), (r.randint(257, 286), 32), (288, 32)])
        w.put(1, 1); w.put(2, 2); w.put(nl - 257, 5); w.put(nd - 1, 5); w.put(r.randrange(16), 4)
    elif kind == 'blcode':
        n = r.randint(2, 19)
        cl = [0] * 19
        for s, l in zip(r.sample(range(19), n), deep_lens(r, n, 7)):
            cl[s] = l
        s = r.choice([i for i in range(19) if cl[i]])
        cl[s] = other_len(r, cl[s], 7)
        dyn_header(w, 1, r.randint(257, 286), r.randint(1, 30), cl, [])
    elif kind == 'blunused':   # one bit length code of one bit, then the other bit
        cl = [0] * 19; cl[r.randrange(16)] = 1
        dyn_header(w, 1, r.randint(257, 286), r.randint(1, 30), cl, [])
        for _ in range(r.randint(0, 200)): w.put(0, 1)
        w.put(1, 1)
    elif kind.startswith('repeat'):
        ll, dl = deep_codes(r)
        seq = ll + dl
        sym = int(kind[6:])
        lo, bits = {16: (3, 2), 17: (3, 3), 18: (11, 7)}[sym]
        k = r.randint(0, lo + (1 << bits) - 2)          # lengths left out at the end
        x = r.randint(max(0, k + 1 - lo), (1 << bits) - 1)
        items = rle_lengths(r, seq[:len(seq) - k]) + [(sym, x)]
        cf = [0] * 19
        for s, _ in items: cf[s] += 1
        cf[0] += 1; cf[8] += 1
        dyn_header(w, 1, len(ll), len(dl), huffman_lens(cf, 19, 7), items)
    elif kind in ('litcode', 'distcode'):
        ll, dl = deep_codes(r)
        t = ll if kind == 'litcode' else dl
        if sum(1 for l in t if l) < 2:
            t += [1, 2]                                  # also for a single distance code
        s = r.choice([i for i in range(len(t)) if t[i]])
        t[s] = other_len(r, t[s], 15)
        lengths_block(w, 1, ll, dl, r)
    elif kind in ('nodist', 'onedist'):
        ll, dl = deep_codes(r)
        dl = [0] * r.randint(1, 30)
        if kind == 'onedist': dl[r.randrange(len(dl))] = 1
        lengths_block(w, 1, ll, dl, r)
        lc = canonical(ll); lits = [s for s in lc if s < 256]
        for _ in range(r.randint(1, 20)): w.code(*lc[r.choice(lits)])
        s = r.choice([s for s in lc if s > 256])
        w.code(*lc[s]); w.put(0, LEN_EXTRA[s - 257])
        w.put(1, 1)                        # the one distance code is the bit 0
        cont = lc, lits
    else:
        lc, dc = canonical(FIXED_LIT), canonical([5] * 32)
        n = r.randint(1, 20)
        w.put(1, 1); w.put(1, 2)
        for _ in range(n): w.code(*lc[r.randrange(256)])
        if kind == 'far':                  # up to 7 bytes come from the block in front
            d = r.choice([n + 8, n + 9, r.randint(n + 8, 32768), 32768])
            s, e = dist_sym(d)
            w.code(*lc[r.choice([257, 264, 285])]); w.code(*dc[s]); w.put(e, DIST_EXTRA[s])
        elif r.random() < 0.5:
            w.code(*lc[r.choice([286, 287])])
        else:
            w.code(*lc[257]); w.code(*dc[r.choice([30, 31])])
        cont = lc, range(256)
    f = Bits()
    if kind != 'far' and r.random() < 0.3:
        stored_block(r, f, 0, r.randint(32768, 40000))
    if kind == 'stored':
        n = r.choice([0, 1, r.randint(0, 65535)])
        f.put(1, 1); f.put(0, 2); f.align()
        f.put(n, 16); f.put(0xffff ^ n ^ 1 << r.randrange(16), 16)
        f.out += r.randbytes(min(n, 100))
    else:
        if r.random() < 0.7:               # a fixed block of 10 + 9 t bits
            t = -(2 + sum(k for _, k in w.ops)) % 8 if r.random() < 0.7 else r.randrange(8)
            lc = canonical(FIXED_LIT)
            f.put(0, 1); f.put(1, 2)
            for _ in range(t): f.code(*lc[r.randint(144, 255)])
            f.code(*lc[256])
        for v, k in w.ops: f.put(v, k)
    head = f.bytes()
    if cont is None:
        return head, None
    for _ in range(70000): f.code(*cont[0][r.choice(cont[1])])
    f.code(*cont[0][256])
    return head, f.bytes()

# --- compression that fills the output buffer at chosen places

OUTBUF = 0x8000  # OUTBUFSIZ of the extracted code (gzip.h)

def near(pos, target):
    """How far pos is behind target modulo OUTBUF, as a signed number."""
    return (target - pos + OUTBUF // 2) % OUTBUF - OUTBUF // 2

def gen_trailer(r, level):
    """Random data (stored blocks) of a length for which the trailer starts
    at most 10 bytes before the end of the output buffer or just after it
    (put_long and flush_outbuf in zip, bi_windup)."""
    target = r.randint(-10, 2)
    data = r.randbytes(r.randint(1, 70000))
    for _ in range(6):
        d = near(len(gz_compress(data, level)) - 8, target)
        if d == 0: break
        if d < 0 and len(data) <= -d: d += OUTBUF
        data = data + r.randbytes(d) if d > 0 else data[:d]
    return data

def gen_pad(r, level):
    """Random data, then text, with --rsyncable: every forced flush ends in
    an empty stored block (00 00 ff ff).  Random bytes in front move one of
    these to the end of the output buffer (put_short in bi_windup and
    copy_block)."""
    target = r.randint(-4, 2)
    data = (r.randbytes(r.randint(6000, 20000)) + text_like(r, r.randint(20000, 60000))
            + r.choice([b'', r.randbytes(r.randint(1, 20000))]))
    for _ in range(8):
        out = gz_compress(data, level | RSYNC)
        pads, i = [], out.find(b'\0\0\xff\xff', 10)
        while i >= 0:
            pads.append(i); i = out.find(b'\0\0\xff\xff', i + 1)
        if not pads: break
        d = min((near(p, target) for p in pads), key=abs)
        if d == 0: break
        if d < 0 and len(data) <= -d: d += OUTBUF
        data = r.randbytes(d) + data if d > 0 else data[-d:]
    return data

def long_name_request(r, level):
    """A stored file name that fills the output buffer (put_byte in zip).
    A file cannot have such a name, so the expected member is gzip -n's
    with the flag, the time stamp and the name put in, which is what gzip
    writes for the names that name_request tries."""
    data = text_like(r, r.randint(0, 3000))
    n = r.choice([OUTBUF - 10, OUTBUF - 11, r.randint(OUTBUF - 20, OUTBUF), r.randint(OUTBUF, 3 * OUTBUF)])
    name = bytes(r.choice(range(1, 256)) for _ in range(n))
    stamp = r.choice([0, 1, r.randrange(1 << 32)])
    m = gz_compress(data, level)
    member = m[:3] + b'\x08' + struct.pack('<I', stamp) + m[8:10] + name + b'\0' + m[10:]
    return ('n', level, struct.pack('<I', stamp) + name + b'\0' + data,
            len(member) + 1024, ('eq', member))

# ----------------------------------------------------------- the cases

def compress_requests(data, levels=range(1, 10)):
    """Compression at each level, without and with --rsyncable, and
    decompression of gzip's output."""
    reqs = []
    for lev in levels:
        for rs in (0, RSYNC):
            member = gz_compress(data, lev | rs)
            reqs.append(('c', lev | rs, data, len(member) + 1024, ('eq', member)))
            reqs.append(('d', 0, member, len(data) + 1024, ('eq', data)))
    return reqs

def mutate(r, member, hlen=10, region=None):
    """Damage member (header length hlen): in the DEFLATE data (as before),
    the header, the trailer or anywhere."""
    b = bytearray(member)
    region = region or r.choice(['data', 'data', 'data', 'header', 'trailer', 'any'])
    lo, hi = {'data': (hlen, max(hlen + 1, len(b) - 8)),
              'header': (0, hlen),
              'trailer': (max(0, len(b) - 8), len(b)),
              'any': (0, len(b))}[region]
    for _ in range(r.choice([1, 1, 1, 2, 3, 8])):
        k = r.randrange(5)
        i = r.randrange(lo, hi) if hi > lo else lo
        if i >= len(b): break
        if k == 0: b[i] ^= 1 << r.randrange(8)
        elif k == 1: b[i] = r.randrange(256)
        elif k == 2: del b[i]
        elif k == 3: b.insert(i, r.randrange(256))
        else:
            j = min(len(b), i + r.randint(1, 20)); b[i:j] = r.randbytes(j - i)
    return bytes(b)

def gen_header(r, data):
    """A gzip member for data with random header fields, a correct or
    damaged header CRC and trailer, and its header length."""
    flags = 0
    for bit, p in ((1, 0.3), (2, 0.3), (4, 0.3), (8, 0.5), (16, 0.3)):
        if r.random() < p:
            flags |= bit
    if r.random() < 0.05:
        flags |= r.choice([0x20, 0x40, 0x80])
    magic = b'\x1f\x9e' if r.random() < 0.05 else b'\x1f\x8b'
    method = 8 if r.random() < 0.95 else r.randrange(256)
    hd = bytearray(magic + bytes([method, flags]) + r.randbytes(4)
                   + bytes([r.choice([0, 2, 4, r.randrange(256)]), r.randrange(256)]))
    def text():
        n = r.choice([0, 1, r.randint(0, 40), r.randint(0, 1000), r.randint(0, 40000)])
        return bytes(r.randrange(1, 256) for _ in range(n))
    if flags & 4:
        n = r.choice([0, 1, r.randint(0, 50), r.randint(0, 2000), r.randint(0, 65535)])
        hd += n.to_bytes(2, 'little') + r.randbytes(n)
    if flags & 8:
        hd += text() + b'\0'
    if flags & 16:
        hd += text() + b'\0'
    if flags & 2:
        c = zlib.crc32(bytes(hd)) & 0xffff
        if r.random() < 0.1:
            c ^= 1 << r.randrange(16)
        hd += c.to_bytes(2, 'little')
    raw = gz_compress(data, r.randint(1, 9))[10:-8]
    crc, n = zlib.crc32(data), len(data)
    if r.random() < 0.1:
        crc ^= 1 << r.randrange(32)
    elif r.random() < 0.1:
        n += r.choice([-1, 1, 1 << 16])
    return bytes(hd) + raw + struct.pack('<II', crc & 0xffffffff, n & 0xffffffff), len(hd)

def name_request(r, data, level):
    """Compression with a stored file name and time stamp, against gzip FILE."""
    n = r.choice([1, r.randint(1, 20), r.randint(1, 200)])
    name = bytes(r.choice([c for c in range(1, 256) if c != ord('/')]) for _ in range(n))
    if name in (b'.', b'..'):
        name = b'x' + name
    stamp = r.choice([0, 1, r.randrange(1 << 31), r.randrange(1 << 32)])
    member = gz_compress_file(data, level, name, stamp)
    return ('n', level, struct.pack('<I', stamp) + name + b'\0' + data,
            len(member) + 1024, ('eq', member))

def case(gen, seed):
    r = random.Random('%s/%d' % (gen, seed))
    if gen in GENERATORS:
        data = GENERATORS[gen](r)
        levels = range(1, 10) if gen != 'big' else [r.choice([1, 6, 9])]
        return compress_requests(data, levels)
    if gen == 'mutate':
        data = r.choice(list(GENERATORS.values())[:6])(r)[:r.randint(1, 100000)]
        member = subprocess.run(['gzip', '-%d' % r.randint(1, 9), '-n', '-c'], input=data,
                                capture_output=True, check=True).stdout
        return [decompress_request(mutate(r, member)) for _ in range(20)]
    if gen == 'header':
        data = r.choice(list(GENERATORS.values())[:6])(r)[:r.randint(0, 20000)]
        reqs = []
        for _ in range(10):
            member, hlen = gen_header(r, data)
            if r.random() < 0.2:
                member = mutate(r, member, hlen, 'header')
            reqs.append(decompress_request(member))
        return reqs
    if gen == 'name':
        data = r.choice(list(GENERATORS.values())[:6])(r)[:r.randint(0, 100000)]
        return [name_request(r, data, lev | r.choice([0, RSYNC]))
                for lev in r.sample(range(1, 10), 3)]
    if gen == 'truncate':
        data = gen_text(r)
        member = subprocess.run(['gzip', '-%d' % r.randint(1, 9), '-n', '-c'], input=data,
                                capture_output=True, check=True).stdout
        return [decompress_request(member[:r.randint(10, len(member))]) for _ in range(10)]
    if gen == 'concat':
        reqs = []
        for _ in range(10):
            parts = []
            for _ in range(r.choice([1, 2, 2, 3, 5])):
                data = r.choice(list(GENERATORS.values())[:6])(r)[:r.randint(0, 20000)]
                if r.random() < 0.3:
                    m = gen_header(r, data)[0]
                else:
                    m = gz_compress(data, r.randint(1, 9))
                if r.random() < 0.05:
                    m = mutate(r, m)
                parts.append(m)
            tail = r.choice([b'', b'', b'\0', b'\0' * r.randint(1, 100),
                             r.randbytes(r.randint(1, 10)), b'\0\0' + r.randbytes(5),
                             b'x', b'\x1f', b'\x1f\x8b', b'PK\x03\x04' + r.randbytes(20),
                             r.choice(OTHER_MAGICS) + r.randbytes(r.randint(0, 20))])
            data = b''.join(parts) + tail
            if r.random() < 0.1:
                data = data[:r.randint(0, len(data))]
            reqs.append(decompress_request(data))
        return reqs
    if gen == 'huft':
        return [decompress_request(gen_huft(r)) for _ in range(5)]
    if gen == 'deep':                  # whole, and cut off at many places
        m = gen_deep(r)
        cuts = set(range(max(10, len(m) - 12), len(m))) | {r.randint(10, len(m)) for _ in range(40)}
        return ([decompress_request(m)] + [decompress_request(m[:c]) for c in sorted(cuts)]
                + [decompress_request(m) for m in gen_shifted(r)])
    if gen == 'error':
        # every kind of error, followed by zero bytes (an empty member's
        # trailer and padding, if the block were taken as correct), by
        # more of the block, and by nothing, also for shorter beginnings
        reqs = []
        for kind in ERRORS:
            head, more = gen_error(r, kind)
            reqs.append(decompress_request(GZ_HEADER + head + bytes(64)))
            if more:
                reqs.append(decompress_request(GZ_HEADER + more + bytes(8)))
            reqs += [decompress_request(GZ_HEADER + head[:c])
                     for c in range(max(0, len(head) - 24), len(head) + 1)]
        return reqs
    if gen == 'config':                # each level on its own input
        reqs = []
        for lev in range(1, 10):
            reqs += compress_requests(gen_config(r, lev), [lev])
        return reqs
    if gen == 'inbuf':
        ms = [gen_refill(r) for _ in range(4)] + [gen_full_inbuf(r) for _ in range(2)]
        return [decompress_request(m) for m in ms if m is not None]
    if gen == 'stream_cut':
        ms = [gen_stream(r) for _ in range(5)]
        return [decompress_request(m[:r.randint(10, len(m))]) for m in ms if m is not None]
    if gen == 'outbuf':
        lev = r.randint(1, 9)
        reqs = [long_name_request(r, lev | r.choice([0, RSYNC]))] if r.random() < 0.2 else []
        return (reqs + compress_requests(gen_trailer(r, lev | r.choice([0, RSYNC])), [lev])
                + compress_requests(gen_pad(r, lev), [lev]))
    if gen in ('stream', 'stream_bad', 'stream_far'):
        mode = {'stream': 'ok', 'stream_bad': 'bad', 'stream_far': 'far'}[gen]
        reqs = []
        for _ in range(5):
            m = gen_stream(r, mode)
            if m is not None:
                reqs.append(decompress_request(m))
        return reqs
    raise ValueError(gen)

GENERATORS = {'sizes': gen_sizes, 'periodic': gen_periodic, 'text': gen_text,
              'mixed': gen_mixed, 'chains': gen_chains, 'literals': gen_literals,
              'file': gen_file, 'big': gen_big, 'unique': gen_unique,
              'tiny': gen_tiny, 'onedist': gen_onedist, 'tail': gen_tail}
ALL_GENS = list(GENERATORS) + ['mutate', 'truncate', 'header', 'concat', 'name',
                               'stream', 'stream_bad', 'stream_far', 'huft',
                               'inbuf', 'stream_cut', 'outbuf', 'config', 'deep', 'error']

# ------------------------------------------------------------ workers

_batch = None
def init_worker(path):
    global _batch
    _batch = Batch(path)

def run_task(task):
    gen, seed = task
    try:
        reqs = case(gen, seed)
    except subprocess.CalledProcessError as e:
        return gen, seed, [], [(0, '-', 0, 'oracle failed: %s %s'
                                % (e, e.stderr.decode(errors='replace')[:300] if e.stderr else ''))], []
    fails, outcome = [], []
    for i, (mode, lev, data, cap, exp) in enumerate(reqs):
        res = _batch.call(mode, lev, data, cap, quick=(exp[0] == 'any'))
        msg = judge(res, exp)
        outcome.append((mode, exp[0], res[0] if isinstance(res[0], str) else 'ok'))
        if msg:
            fails.append((i, mode, lev, msg))
    return gen, seed, reqs, fails, outcome

def check_task(item):
    mode, lev, data, cap, exp = item
    res = _batch.call(mode, lev, data, cap, quick=(exp[0] == 'any'))
    return judge(res, exp)

def main():
    args = sys.argv[1:]
    jobs = 8; seed0 = 0
    if '--jobs' in args:
        i = args.index('--jobs'); jobs = int(args[i + 1]); del args[i:i + 2]
    if '--seed' in args:
        i = args.index('--seed'); seed0 = int(args[i + 1]); del args[i:i + 2]
    cmd = args[0]
    if cmd == 'check':
        batch, fn = args[1], args[2]
        with open(fn, 'rb') as f:
            reqs = pickle.load(f)
        with Pool(jobs, init_worker, (os.path.abspath(batch),)) as pool:
            msgs = pool.map(check_task, reqs, chunksize=4)
        bad = [m for m in msgs if m]
        print('%d/%d requests failed' % (len(bad), len(reqs)))
        for m in bad[:5]:
            print('  ' + m[:300])
        sys.exit(1 if bad else 0)
    batch, outdir = args[1], args[2]
    save = None
    if cmd == 'save':
        save = args[3]; specs = args[4:]
    else:
        specs = args[3:]
    os.makedirs(outdir, exist_ok=True)
    tasks = []
    for spec in specs:
        gen, n = spec.split(':')
        tasks += [(gen, seed0 + k) for k in range(int(n))]
    random.Random(seed0).shuffle(tasks)
    t0 = time.time(); stats = {}; nfail = 0; saved = []; done = 0
    with Pool(jobs, init_worker, (os.path.abspath(batch),)) as pool:
        for gen, seed, reqs, fails, outcome in pool.imap_unordered(run_task, tasks):
            done += 1
            st = stats.setdefault(gen, {'cases': 0, 'requests': 0})
            st['cases'] += 1; st['requests'] += len(reqs)
            for mode, e, res in outcome:
                key = '%s:%s%s' % (mode, e, '' if res == 'ok' else '/' + res)
                st[key] = st.get(key, 0) + 1
            if save is not None:
                saved += reqs
            for (i, mode, lev, msg) in fails:
                nfail += 1
                name = os.path.join(outdir, 'fail-%s-%d-%d' % (gen, seed, i))
                with open(name + '.txt', 'w') as f:
                    f.write('%s seed %d request %d mode %s level %s: %s\n'
                            % (gen, seed, i, mode, level_str(lev), msg))
                with open(name + '.in', 'wb') as f:
                    f.write(reqs[i][2] if reqs else b'')
                print('FAIL %s seed %d req %d (%s -%s): %s' % (gen, seed, i, mode, level_str(lev), msg[:200]),
                      flush=True)
            if done % 500 == 0:
                print('%d/%d cases, %d failures, %.0fs' % (done, len(tasks), nfail,
                      time.time() - t0), flush=True)
    print('== %d cases in %.0fs, %d failures' % (done, time.time() - t0, nfail))
    for gen in sorted(stats):
        print('  %-11s %s' % (gen, ', '.join('%s=%d' % kv for kv in sorted(stats[gen].items()))))
    if save is not None:
        with open(save, 'wb') as f:
            pickle.dump(saved, f)
        print('saved %d requests to %s' % (len(saved), save))
    sys.exit(1 if nfail else 0)

if __name__ == '__main__':
    main()
