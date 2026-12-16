# Tests of the C code

These tests run the C code in [`../code/`](../code/) (the compressor and
decompressor extracted from GNU Gzip) as ordinary C code. They are not part
of the Isabelle verification. Like Gzip's build, they compile the `.c` files
separately (`util.c`, `bits.c`, `trees.c`, `deflate.c`, `zip.c`,
`inflate.c`, `gzip.c`, `unzip.c`) and link them with gnulib's slice-by-8
CRC-32 ([`../code/gnulib/crc.c`](../code/gnulib/crc.c)), as Gzip is.

Requirements: a C99 compiler (`cc`), the system `gzip`, and Python 3 (for
`gzip_suite.py` and `difftest/`); for `coverage/`, also `gcc` and `gcov`.

## harness.c

A small command-line driver around the interface in
[`../code/gzip.h`](../code/gzip.h):

| Command | Effect |
|---|---|
| `harness c IN OUT [LEVEL [NAME [STAMP]]]` | compress `IN` into the gzip file `OUT` (`LEVEL` 1..9, default 1, followed by `r` for `--rsyncable`, as in `6r`; stored file name `NAME`, `-` or none for no name; time stamp `STAMP`, default 0) |
| `harness d IN OUT` | decompress the gzip file `IN` into `OUT` |
| `harness r IN [LEVEL]` | round trip `IN` (`LEVEL` as for `c`); exit status 0 iff the data comes back unchanged |

The decompressor exits with status 3 on invalid input.

The other two tests build the harness themselves; to build it by hand:

```sh
SRC="$(for f in util bits trees deflate zip inflate gzip unzip; do echo ../code/$f.c; done) ../code/gnulib/crc.c"
cc -std=c99 -O2 -o harness harness.c $SRC
```

## run_tests.sh

Differential tests against the system Gzip on your own input files:

```sh
sh run_tests.sh WORKDIR
```

`WORKDIR` must contain the inputs, named `in.*` (for example `in.text`,
`in.random`). For every input, every level 1..9, and without and with
`--rsyncable`, the script checks that

1. the C code's compressed output equals the output of
   `gzip -LEVEL -n [--rsyncable]`, byte for byte,
2. the C code decompresses Gzip's output back to the input, and
3. the round trip through the C code alone gives back the input.

The harness is built with `-O2` and `$CFLAGS` (for example
`CFLAGS=-DUNALIGNED_OK`). The script writes scratch files into `WORKDIR`.

## gzip_suite.py

The parts of GNU Gzip's own test suite that concern compression and
decompression, ported to the C code:

```sh
python3 -I gzip_suite.py [WORKDIR]
```

| Gzip test | What is checked |
|---|---|
| `reference` | byte-exact Gzip output for `''`, `a`, `b`, `c`, `yyy` and `zzzzzzzzzzz` at the default level 6, and decompression |
| `hufts` | a stream that once crashed Gzip and the stream of Gzip bug 33501 are rejected as invalid |
| `mixed` | the test's 71 input sizes (0..64, 32831..32833, 131071..131073) at levels 1..9: output equals the system Gzip's, and decompression gives back the input |
| `unzip-valid` | the DEFLATE data inside the test's .zip file, put into a gzip member, decompresses to the expected text |
| `trailing-nul` | the output of `echo 0 \| gzip` etc. decompresses correctly, also when followed by the test's zero bytes, and is rejected when followed by a single nonzero byte, as in the test |

Two tests of the gzip format are not taken from Gzip's suite: `zip` stores a
file name and time stamp exactly as `gzip` does for a file, and `unzip`
handles the optional header fields (extra field, name, comment, header CRC)
and rejects damaged headers and trailers, in agreement with the system
`gzip -dc`.

All test data (strings, sizes and streams) is read from
[`gzip-tests/`](gzip-tests/), which holds unchanged copies of these five Gzip
test scripts and of `hufts-segv.gz`. The parts of the scripts that test the
Gzip file format or the command line (exit codes, error messages, `gzip -f` on
uncompressed data in `mixed`) do not apply to the C code and are skipped.

Each test runs four times: built with `-O2`, and with AddressSanitizer and
UndefinedBehaviorSanitizer, each without and with `-DUNALIGNED_OK` (the two
variants of `longest_match`). Gzip's other tests concern the command-line tools,
file handling, zgrep/zdiff/znew or the old LZW, LZH and pack formats, none of
which are part of the C code. `WORKDIR` defaults to a new temporary
directory.

## difftest/

Large-scale differential testing against the system Gzip, with mutation
testing to check that the tests would notice a wrong change.

- `batch.c` is a driver that serves many requests in one process; it clears
  all work buffers before each call, like a fresh Gzip process. Built with
  `-DGZ_BOTH_MATCHERS`, the configuration that is verified, it contains
  both variants of `longest_match` and uses the `UNALIGNED_OK` one if the
  environment variable `GZ_UNALIGNED_OK` is set. If `GZ_DIRTY` is set, it
  fills the work buffers other than `zip`'s window with arbitrary bytes
  instead of clearing them, as they may be when Gzip processes a second
  file; the results must be the same. (`zip`'s window stays cleared:
  `longest_match` reads the old contents of the window behind the end of
  the input, so that Gzip's output can depend on them.) `zip` and `unzip`
  get work buffers of their own, and the driver starts with a call of
  `unzip`, before `zip` has set any global variable.
- `difftest.py` generates test cases, asks the system Gzip for the expected
  results and compares them with the C code (`SRC` as for the harness):

  ```sh
  cc -std=c99 -O2 -o batch difftest/batch.c $SRC
  python3 -I difftest/difftest.py run ./batch OUTDIR file:1000 mutate:1000 stream:1000
  ```

  Generators: `sizes`, `periodic`, `text`, `mixed`, `chains`, `literals`,
  `file` (files under `/usr`), `big` (30 to 120 MB), `unique` (every pair
  of bytes once, so that there is no match and a block that cannot be
  stored), `tiny` (at most 12 bytes), `onedist` (all matches at the same
  distance, so that the distance tree has a single code), `tail` (more
  than 64 KB that end with a string whose earlier occurrences differ in
  how far they match the old bytes that the window holds behind the end
  of the input, of which `fill_window` clears two) for compression at all
  levels, without and with `--rsyncable`, with a round trip; `config`
  (for each level, an input whose output depends on each number of that
  level's row of `configuration_table` being exactly what it is: matches
  of about `nice_length`, `max_lazy` and `good_length` bytes with a longer
  one behind or after them, and a match about `max_chain` strings down its
  hash chain) for compression at that level; `name` for
  compression with a stored file name, time stamp and random level and
  `--rsyncable` setting, compared with `gzip` on a file of that name and
  modification time; `mutate` (Gzip output damaged in the DEFLATE data, the
  header or the trailer), `truncate`, `header` (random optional header
  fields: extra field, name, comment, header CRC, time stamp, XFL, OS; now
  and then a reserved flag, another method, the old magic number, a wrong
  header CRC or trailer, or a damaged header), `concat` (one to five
  members, some with random header fields or damaged, followed by nothing,
  zero bytes, garbage, a cut-off magic number, or the magic number of a
  pack, LZW or LZH file), and `stream`, `stream_bad`,
  `stream_far` (hand-made DEFLATE streams), `stream_cut` (such streams cut
  off), `deep` (blocks with complete codes of up to 15 bits whose symbols
  are all used equally often, for the tables of two and three levels of
  `huft_build`, with code lengths in which a 16 repeats the zero of a 17
  or 18; whole, and cut off at about 50 places; and a last block whose
  end-of-block code has one bit, ending at each of the eight positions in
  a byte), and `error` (for
  each of 14 kinds of error in a block, a member whose last block has that
  error, often ending at the end of a byte: followed by zero bytes, which
  a decoder that took the block as correct would read as the trailer of an
  empty member; by 70,000 more literals, which a decoder that went on
  would write; and cut off at each of its last 24 bytes)
  for decompression. Two generators aim at the ends of the 32 KB
  buffers, which random inputs seldom hit at a given place: `inbuf` makes
  the input buffer run empty at the start of a block or a few bytes into
  it, and makes members that end exactly where the buffer ends; `outbuf`
  chooses the input length so that the trailer, or the empty stored block
  after a `--rsyncable` flush, is written across the end of the output
  buffer, and now and then stores a file name longer than the buffer (the
  expected output is then Gzip's without a name, with the name put in,
  since a file cannot have such a name). `save` also
  stores the requests with their expected results, and `check` reruns such
  a file against another build without Gzip.
- `mutate.py` builds mutants of the `.c` files (one change in one file per
  mutant) and reruns a saved file of requests against each one:

  ```sh
  python3 -I difftest/difftest.py save ./batch OUTDIR CORPUS sizes:60 ...
  python3 -I difftest/mutate.py CORPUS WORKDIR --count 500 --seed 1
  ```

  A mutant whose file compiles (`cc -O2`) to the same object code as the
  original is counted as identical and not run, since no test can tell it
  from the original; this includes changes in text that the preprocessor
  drops. The others are built with `-DGZ_BOTH_MATCHERS`, and the
  requests are run three times: with cleared work buffers and
  `longest_match_aligned`, with `GZ_DIRTY` and `GZ_UNALIGNED_OK` set, and
  again as in the first run.
  The first run uses a build with `-ftrivial-auto-var-init=pattern`, the
  second one with `-ftrivial-auto-var-init=zero`, the third one with
  `-ftrivial-auto-var-init=uninitialized` (GCC 12 or Clang), so
  that a local variable whose initialisation the mutant deleted has a
  nonzero pattern in one run, zero in another, and what earlier calls left
  on the stack in the third.
  A mutant is killed by the first request that fails, by a crash or by a
  hang. `WORKDIR` receives the mutants and the lists `killed.txt`,
  `survivors.txt` and `identical.txt`.

Rules for decompression: if Gzip succeeds (possibly with a trailing-garbage
message), the C code must return 0, produce the same bytes, and leave
Gzip's exit status in `exit_code` (2 after trailing garbage, change T5); if
Gzip reports "format violated", it must return 1 or 2 (Gzip prints the same
message for both), and for a CRC or
length error 1; if Gzip rejects the header (wrong header checksum,
unsupported method or flag, not in gzip format), it must return -1, as it
must for input that starts with the magic number of a zip, pack, LZW or LZH
file, which `gzip -d` would decompress, and for a
later member in pack, LZW or LZH format; if Gzip reports "unexpected end of
file", it must return 4 (change T6). Where Gzip sets its `exit_code`
before it stops (a rejected header, a CRC or length error), `exit_code`
must be Gzip's exit status, 1; after "format violated" and "unexpected end
of file", where Gzip exits at once, it is not compared. On every error, the output must be
exactly what Gzip wrote before it stopped. Any hang is a failure, since
`gzip_error` is unreachable. The generator `huft` makes incomplete codes
with long code lengths, for which `huft_build` builds its largest tables
(change T12).

## coverage/

Line and branch coverage of the tests above on the code, measured with
`gcov` (GCC):

```sh
sh coverage/run.sh OUTDIR [COUNT [FILECOUNT]]
```

The script runs `run_tests.sh` on inputs that `coverage/inputs.py` writes,
`gzip_suite.py`, and `difftest.py` with `COUNT` cases (default 300) of every
generator except `file` and `big`, or with `FILECOUNT` cases of `file` and
`FILECOUNT`/50 of `big` as well. The test scripts are unchanged: the script
puts the wrapper `coverage/cc` first in `PATH`, which compiles the files of
`code/` with `gcc -O0 --coverage` and drops the optimisation and sanitizer
options. There are three builds: without and with `-DUNALIGNED_OK`, and with
`-DGZ_BOTH_MATCHERS` (`difftest.py` only, without and with
`GZ_UNALIGNED_OK`, the latter also with `GZ_DIRTY`). `coverage/report.py` merges them and writes
`OUTDIR/coverage.txt`: a table per file, then every line that was not
executed and every branch that was not taken. A line counts as covered if
any build executed it. Branches are `gcov`'s: every outcome of every
condition, counted at each use of a macro.

With 300 cases the tests execute 1,163 of the 1,184 lines that carry code
(98.2%) and take 850 of the 892 branches (95.3%), in about 11 minutes on 16
cores. Of the rest, 19 lines and 40 branches cannot be reached by any input:
the exhausted table pool (T12) and the code that depends on it, one of the
three places where `gzip_deflate` flushes for `--rsyncable`, the checks for
a full output buffer while `zip` writes the first ten bytes of the header,
tests that matter only with 16-bit `int` or in code that the changes removed
(`seekable()`, `verbose`, `read_buf` returning `EOF`), and two functions of
gnulib's `crc.c` that Gzip does not call. The other 2 lines and 2 branches
are `gzip_error` and the check of `lm_init` for a level outside 1..9, which
Gzip's option parser never passes on, so that there is no behaviour of Gzip
to compare with.

## Caveats

- All scripts compare with the system Gzip, which may be an older release
  than the Gzip code that the C code was extracted from. (Debian's Gzip
  1.13 does not differ from 1.15 in the compressor or decompressor; on amd64
  it is built with `-DUNALIGNED_OK`, which selects the other variant of
  `longest_match`. Both variants give the same output.)
- `harness.c` allocates the decompressor's window without initialising it
  (`difftest/batch.c` clears it).
