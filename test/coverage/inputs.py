#!/usr/bin/env python3
"""Inputs in.* for run_tests.sh: generated data and the project's own files."""
import os, random, sys
here = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
r = random.Random(1)
def put(name, data):
    with open(os.path.join(out, 'in.' + name), 'wb') as f:
        f.write(data)
put('empty', b'')
put('one', b'a')
put('zeros', bytes(300000))
put('random', r.randbytes(200000))
put('ab', bytes(r.choice(b'ab') for _ in range(150000)))
words = [bytes(r.choice(b'abcdefghijklmnopqrstuvwxyz') for _ in range(r.randint(1, 9)))
         for _ in range(2000)]
put('words', b' '.join(r.choice(words) for _ in range(100000)))
gv = os.path.join(here, '..', '..')
for name, rel in (('trees_c', 'code/trees.c'), ('readme', 'README.md'),
                  ('license', 'COPYING'), ('crc_h', 'code/gnulib/crc-sliceby8.h')):
    with open(os.path.join(gv, rel), 'rb') as f:
        put(name, f.read())
with open(os.path.join(gv, 'code', 'inflate.c'), 'rb') as f:
    src = f.read()
put('source_x20', src * 20)
put('mixed', src + r.randbytes(50000) + bytes(70000) + src[::-1] + r.randbytes(1000) * 40)
