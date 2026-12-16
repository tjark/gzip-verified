#!/bin/sh
# Line and branch coverage of the tests on the code in ../../code (gcov).
# Usage: run.sh OUT [COUNT [FILECOUNT]]
#   OUT        new directory for the build, scratch files and results
#   COUNT      cases per difftest generator and run (default 300; four runs)
#   FILECOUNT  cases of the generators "file" (and FILECOUNT/50 of "big"),
#              which read files under /usr (default 0: not run)
# See ../README.md.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test=$here/..
code=$here/../../code
out=$(mkdir -p "$1" && cd "$1" && pwd)
count=${2:-300}
filecount=${3:-0}
export COV_BUILD=$out/build
# "cc" is the wrapper ./cc from here on
mkdir -p "$out/bin" && ln -sf "$here/cc" "$out/bin/cc"
PATH=$out/bin:$PATH; export PATH
SRC="$(for f in util bits trees deflate zip inflate gzip unzip; do echo $code/$f.c; done) $code/gnulib/crc.c"
t0=$(date +%s)
status=0

echo "== run_tests.sh"
python3 -I "$here/inputs.py" "$out/rt"
for flags in "" "-DUNALIGNED_OK"; do
  CFLAGS=$flags sh "$test/run_tests.sh" "$out/rt" || status=1
done
t1=$(date +%s); echo "   $((t1 - t0)) s"

echo "== gzip_suite.py"
python3 -I "$test/gzip_suite.py" "$out/suite" > "$out/suite.log" 2>&1 || status=1
tail -1 "$out/suite.log"
t2=$(date +%s); echo "   $((t2 - t1)) s"

echo "== difftest.py"
gens=$(cd "$test/difftest" && python3 -I -B -c "
import sys; sys.path.insert(0, '.'); import difftest
print(' '.join(g for g in difftest.ALL_GENS if g not in ('file', 'big')))")
specs=$(for g in $gens; do echo $g:$count; done)
if [ "$filecount" -gt 0 ]; then specs="$specs file:$filecount big:$((filecount / 50))"; fi
cc -o "$out/batch-plain" "$test/difftest/batch.c" $SRC
cc -DUNALIGNED_OK -o "$out/batch-unaligned" "$test/difftest/batch.c" $SRC
python3 -I "$test/difftest/difftest.py" run "$out/batch-plain" "$out/fail-plain" $specs --jobs 14 > "$out/difftest-plain.log" 2>&1 || status=1
python3 -I "$test/difftest/difftest.py" run "$out/batch-unaligned" "$out/fail-unaligned" $specs --jobs 14 --seed 1000000 > "$out/difftest-unaligned.log" 2>&1 || status=1
# the verified configuration (gzip_all.c): both matchers in one build
cc -DGZ_BOTH_MATCHERS -o "$out/batch-both" "$test/difftest/batch.c" $SRC
python3 -I "$test/difftest/difftest.py" run "$out/batch-both" "$out/fail-both0" $specs --jobs 14 --seed 2000000 > "$out/difftest-both0.log" 2>&1 || status=1
GZ_UNALIGNED_OK=1 GZ_DIRTY=1 python3 -I "$test/difftest/difftest.py" run "$out/batch-both" "$out/fail-both1" $specs --jobs 14 --seed 3000000 > "$out/difftest-both1.log" 2>&1 || status=1
grep -h '^==\|^FAIL' "$out"/difftest-*.log || true
t3=$(date +%s); echo "   $((t3 - t2)) s"

echo "== gcov"
for v in plain unaligned both; do
  (cd "$COV_BUILD/$v" && gcov -b -c --json-format *.gcda > /dev/null && gcov -b -c *.gcda > /dev/null)
done
python3 -I "$here/report.py" "$COV_BUILD" "$code" > "$out/coverage.txt"
sed -n '1,/^$/p' "$out/coverage.txt"
echo "total $((t3 - t0)) s, tests $([ $status = 0 ] && echo PASS || echo FAIL)"
exit $status
