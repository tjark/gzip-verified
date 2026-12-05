#!/bin/sh
# Differential tests of the extracted Gzip code against the system gzip.
# Usage: run_tests.sh [WORKDIR] -- WORKDIR must contain the inputs in.*
# For each input and level L in 1..9: (1) our output equals the output of
# "gzip -L -n" byte for byte; (2) our decompressor recovers the input from
# gzip's output; (3) round trip.
# CFLAGS is passed to cc, e.g. CFLAGS=-DUNALIGNED_OK.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-$(mktemp -d)}
mkdir -p "$work"
cc -std=c99 -Wall -Wextra -Wno-unused-function -O2 ${CFLAGS:-} -o "$work/harness" \
   "$here/harness.c" $(for f in util bits trees deflate zip inflate gzip unzip; do
     echo "$here/../code/$f.c"; done) "$here/../code/gnulib/crc.c" 2>/dev/null
fail=0
for f in "$work"/in.*; do
  for lev in 1 2 3 4 5 6 7 8 9; do
    gzip -$lev -n -c "$f" > "$work/ref.gz"
    "$work/harness" c "$f" "$work/our.gz" $lev
    if ! cmp -s "$work/our.gz" "$work/ref.gz"; then
      echo "DIFF compress -$lev: $f"; fail=1
    fi
    "$work/harness" d "$work/ref.gz" "$work/back"
    cmp -s "$work/back" "$f" || { echo "DIFF decompress -$lev: $f"; fail=1; }
    "$work/harness" r "$f" $lev || { echo "FAIL round trip -$lev: $f"; fail=1; }
  done
done
[ $fail = 0 ] && echo "all $(ls "$work"/in.* | wc -l) inputs x 9 levels OK"
