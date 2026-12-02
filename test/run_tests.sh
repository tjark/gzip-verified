#!/bin/sh
# Differential tests of gzip_core.c against the system gzip.
# Usage: run_tests.sh [WORKDIR] -- WORKDIR must contain the inputs in.*
# For each input and level L in 1..9: (1) our raw DEFLATE output equals the
# payload of "gzip -L -n" (header: 10 bytes, trailer: 8 bytes); (2) our
# inflate recovers the input from that payload; (3) round trip.
# CFLAGS is passed to cc, e.g. CFLAGS=-DUNALIGNED_OK.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=${1:-$(mktemp -d)}
mkdir -p "$work"
cc -std=c99 -Wall -Wextra -Wno-unused-function -O2 ${CFLAGS:-} -o "$work/harness" \
   "$here/harness.c" "$here/../code/gzip_core.c" 2>/dev/null
fail=0
for f in "$work"/in.*; do
  for lev in 1 2 3 4 5 6 7 8 9; do
    gzip -$lev -n -c "$f" > "$work/ref.gz"
    size=$(stat -c %s "$work/ref.gz")
    tail -c +11 "$work/ref.gz" | head -c $((size - 18)) > "$work/ref.raw"
    "$work/harness" c "$f" "$work/our.raw" $lev
    if ! cmp -s "$work/our.raw" "$work/ref.raw"; then
      echo "DIFF compress -$lev: $f"; fail=1
    fi
    "$work/harness" d "$work/ref.raw" "$work/back"
    cmp -s "$work/back" "$f" || { echo "DIFF inflate -$lev: $f"; fail=1; }
    "$work/harness" r "$f" $lev || { echo "FAIL round trip -$lev: $f"; fail=1; }
  done
done
[ $fail = 0 ] && echo "all $(ls "$work"/in.* | wc -l) inputs x 9 levels OK"
