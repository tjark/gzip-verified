# Verification of Gzip's DEFLATE code

This directory contains a formally verified version of the DEFLATE compressor
(compression levels 1 to 9) and decompressor of GNU Gzip. The proofs use
Isabelle/HOL and AutoCorres2.

- [`code/gzip_core.c`](code/gzip_core.c) and [`code/gzip_core.h`](code/gzip_core.h) contain the C
  code. It was extracted from Gzip's `deflate.c`, `trees.c`, `bits.c`,
  `inflate.c` and `util.c`.
- The basis is GNU Gzip release 1.15 (2026-09-20): tag `v1.15` of
  `git://git.savannah.gnu.org/gzip.git`, commit
  `e6263160768c73f6117f3c1de78291a60f2cb796`.
- [`proofs/`](proofs/) contains a specification of DEFLATE (RFC 1951) and
  proofs that the C code meets it.
- [`test/`](test/) contains tests that run the C code against the system Gzip.

## The C code

`gzip_core.c` follows Gzip's source text. It was changed only where
AutoCorres2's C parser needs it, or to make the code independent of files and
the operating system. The header comment of `gzip_core.c` lists every change
(T1 to T13) and argues that each one preserves behaviour. The main changes are:

- expressions with side effects are split into separate statements;
- pointers into Gzip's global arrays become array indices;
- file I/O becomes in-memory buffers;
- the Gzip header, the trailer and the CRC are left out;
- `huft_build` is split into helper functions.

Gzip compiles the same compressor and decompressor code on all architectures
that AutoCorres2 supports, except that `long` is 32 or 64 bits wide and that
`longest_match` has a second variant for `UNALIGNED_OK`. Gzip defines
`UNALIGNED_OK` on RISC-V when the compiler reports fast misaligned access
(`__riscv_misaligned_fast`); a build may also define it on the command line,
as Debian does on amd64. `gzip_core.c` contains both variants of
`longest_match` and selects them in the same way.

The interface, declared in `gzip_core.h`, is:

| Function | Effect |
|---|---|
| `set_level(n)` | set the compression level, like Gzip's options `-1` .. `-9` (default 6) |
| `zip(in, n, out, cap, work)` | compress `in[0..n)` into raw DEFLATE data at `out[0..cap)`, exactly as Gzip writes it between the Gzip header and trailer |
| `unzip(in, n, out, cap, work)` | decompress raw DEFLATE data `in[0..n)` into `out[0..cap)`; returns 0, or Gzip's error code |

Both functions report the output length in `gz_dst_len`, and set
`gz_dst_overflow` if the output did not fit into `cap` bytes. The caller
supplies the large buffers in a `struct gz_work`.

## What is proved

The main theorem is `zip_round_trip` in
[`Gzip_Roundtrip.thy`](Gzip_Roundtrip.thy).
Its assumptions are:

- the input buffer holds the input (`bytes_at`), and the input buffer, the
  output buffer and the buffers of the `struct gz_work` are valid and do not
  overlap (`zip_mem`);
- global tables of `trees.c` hold their initial values: the extra-bits
  tables `extra_lbits`, `extra_dbits` and `extra_blbits` (`etabs_ok`), and the
  tree descriptors `descs`, except for the field `max_code`, which the code
  sets itself (`descs_ok`);
- the Huffman trees are either untouched, as before the first call of `zip`,
  or fully initialised by an earlier call (`ct_ready`);
- the compression level is from 1 to 9;
- the input is shorter than 2^59 bytes (512 PiB). On the 32-bit
  architectures this follows from the type of `n`. Some bound is necessary,
  because Gzip's bit counter overflows on very large inputs; see
  [Overflow of `compressed_len`](#overflow-of-compressed_len).

The table conditions hold in the initial state of the C program; they are
assumptions only because the theorem is about arbitrary states.

Under these assumptions, `zip_round_trip` says that `zip` terminates, returns 0
and produces a byte string `cs` with the following properties:

- `cs` is a valid DEFLATE stream whose decoding, according to the
  specification, is the input `inp`: `inflate cs = Some inp`.
- The overflow flag is set exactly when `cs` does not fit into the output
  buffer. Otherwise the output buffer holds `cs`.
- Running `unzip` on `cs` gives back the input. More precisely, take any state
  in which `cs` is stored in valid, non-overlapping buffers and the constant
  tables of `inflate.c` (`cplens`, `cplext`, `cpdist`, `cpdext`) hold their
  initial values (`unzip_pre`), and an output buffer with room for the input.
  Then `unzip` terminates, returns 0 and writes exactly `inp` to its output
  buffer.

Termination and the absence of undefined behaviour are not assumed but proved:
the theorem is a total-correctness statement, written with AutoCorres2's
`runs_to`, which holds only if the code terminates and fails none of the guards
of the C model. These guards rule out undefined behaviour such as
out-of-bounds accesses and overflow of signed integers.

The specification, `inflate` in
[`proofs/spec/Deflate_Spec.thy`](proofs/spec/Deflate_Spec.thy), follows RFC 1951,
restricted to the streams that Gzip's decoder accepts.
[`proofs/spec/Deflate_Spec_Test.thy`](proofs/spec/Deflate_Spec_Test.thy) checks it by
evaluation on streams from Gzip's test suite, on Gzip's output, and on
hand-made valid and invalid streams.

The proofs contain no `sorry`. They are checked for every architecture that
AutoCorres2 supports (`ARM`, `ARM_HYP`, `ARM64`, `RISCV64` and `X64`; see
[Other architectures](#other-architectures)). The C parser translates
`gzip_core.c` with the sizes of the chosen architecture, so that `long` and
pointers are 32 bits wide on `ARM` and `ARM_HYP`, and 64 bits wide on the
others. The proofs state sizes such as `n` and `cap` with the type `ulg`, C's
`unsigned long`, and handle the differences between the architectures with
`if_architecture_context` and `if_architecture_by`, mainly in
[`proofs/unzip/Unzip_Bits.thy`](proofs/unzip/Unzip_Bits.thy).

### What is not proved

- **Equality with Gzip's output.** The proofs show that `zip` produces some
  valid encoding of its input, not that it produces Gzip's exact bytes. The
  tests in `test/` check Gzip's exact bytes against the system Gzip.
- **That `gzip_core.c` matches Gzip.** The changes T1 to T13 are argued in
  comments and checked by the tests, not proved.
- **The `UNALIGNED_OK` variant of `longest_match`.** The C parser preprocesses
  `gzip_core.c` with the host's `cpp`, which does not define
  `UNALIGNED_OK`, so `Gzip_C` and the proofs are about the other variant. The
  `UNALIGNED_OK` variant is only tested.
- **Invalid input to `unzip`.** The theorem is only about `unzip` on the
  output of `zip`. On some truncated streams, `gzip_core.c`
  supplies zero bytes where Gzip would read its trailer, and may loop forever.
- **The machine model.** The theorem is about AutoCorres2's translation of
  the C code for one target architecture, chosen by `L4V_ARCH`. That
  translation fixes the sizes of the C types and the semantics of the
  operations on them; it does not model the compiler or the processor.

### Overflow of `compressed_len`

Making the proofs work for 64-bit architectures uncovered undefined
behaviour in Gzip itself. It occurs only on inputs far larger than any
practical file.
Gzip's `trees.c` keeps the length of the compressed output in bits in the
variable `compressed_len`, of the signed type `off_t`
(`static off_t compressed_len; /* total bit length of compressed file */`,
line 284 in Gzip 1.15). `ct_init` resets it to 0 for each file, and every
call of `flush_block` adds the bits of the block it writes. Nothing bounds the
sum. Gzip enables large-file support (gnulib's `largefile` module), so `off_t`
has 64 bits even on 32-bit systems. Once the compressed output exceeds 2^63
bits (2^60 bytes, 1 EiB), the addition overflows, which is undefined behaviour
in C.

Real Gzip reads its input in chunks, so the length of the input is not
limited by memory or by the architecture. Compressing an unbounded stream of
incompressible data from a pipe would eventually trigger the overflow. At
1 GB/s this takes about 36 years. With the usual two's-complement wrap-around,
the compressed bytes would most likely still be correct: the code uses the
counter only modulo 8 (for padding and byte alignment), compares it with 0
only before the first block, and `zip.c` ignores the value that
`gzip_deflate` returns.

In C, undefined behaviour is a property of an execution, not of a program as
a whole: the standard places no requirements on an execution that overflows a
signed integer, but a statement such as `compressed_len += …` is well defined
whenever the sum fits. So Gzip's behaviour is undefined only for inputs whose
compressed output exceeds 2^63 bits; on all smaller inputs, which includes
every input that occurs in practice, it is fully defined. A compiler may
assume that the overflow never happens and optimise accordingly, but such
assumptions hold in every execution without overflow, so they cannot change
the behaviour on smaller inputs. The theorem `zip_round_trip` has the same
form: it rules out undefined behaviour for every input below its size bound.

On the 32-bit architectures, `gzip_core.c` takes its input in a buffer of at
most 2^32 bytes, so the overflow cannot happen. On the 64-bit architectures it
can, and `zip_round_trip` therefore assumes that the input is shorter than
2^59 bytes. The proofs show that each block adds at most 14 bits per input
byte to `compressed_len`, plus 128 bits: whichever block type `flush_block`
chooses costs at most as much as the block with the fixed Huffman codes, which
needs at most 9 bits for a literal and 31 bits for a match of at least 3
bytes. The bound cannot exceed about 2^60 bytes, because incompressible input
of that size makes the counter overflow. Getting close to that limit would
require showing that Gzip's dynamic Huffman codes cost at most about 8 bits per
byte.

## Building

Requirements:

- Isabelle2026;
- the matching release of the
  [Archive of Formal Proofs](https://www.isa-afp.org/), registered as an
  Isabelle component, for AutoCorres2.

Everything is in one session, `Gzip` (chapter `AFP`), defined in [`ROOT`](ROOT):

| Directory | Contents |
|---|---|
| `code/` | the C code `gzip_core.c` and `gzip_core.h` |
| `.` | AutoCorres2 translation of `gzip_core.c` ([`Gzip_C.thy`](Gzip_C.thy)) and the round trip theorem `zip_round_trip` ([`Gzip_Roundtrip.thy`](Gzip_Roundtrip.thy)) |
| `proofs/spec/` | specification of DEFLATE (`Deflate_*`), independent of the C code, and its tests |
| `proofs/unzip/` | the decompressor `unzip` (`Unzip_*`), with the models `Bit_Buffer` of the bit buffer and `Huft_*` of `huft_build`'s tables; main theorem `unzip'_correct` in `Unzip` |
| `proofs/zip/` | the compressor `zip` at all levels (`Zip_*`), with the models `Huffman_Tree` and `Length_Rle`; main theorem `zip'_correct` in `Zip` |
| `document/` | `root.tex` and `root.bib` of the proof document |

To check everything and build the proof document as the Archive of Formal
Proofs does, run this from this directory:

```sh
isabelle build -v -o browser_info -o "document=pdf" -o "document_variants=document:outline=/proof,/ML" -D .
```

Without the document, `isabelle build -D .` is enough. The translation of
`gzip_core.c` alone takes about 6 minutes.

### Other architectures

AutoCorres2 reads the target architecture from the environment variable
`L4V_ARCH` (`ARM`, the default, `ARM_HYP`, `ARM64`, `RISCV64` or `X64`) when its
own heap is built. Isabelle does not rebuild a heap when an environment
variable changes, so each architecture needs its own heap directory. Add this
to `$ISABELLE_HOME_USER/etc/settings` (for example
`~/.isabelle/Isabelle2026/etc/settings`):

```sh
if [ -n "$L4V_ARCH" ] && [ "$L4V_ARCH" != ARM ]; then
  ISABELLE_HEAPS="$ISABELLE_HOME_USER/heaps-$L4V_ARCH"
fi
```

Then [`build-archs.sh`](build-archs.sh) builds the session for each
architecture and reports which ones fail:

```sh
./build-archs.sh                  # all five architectures
./build-archs.sh X64 -- -v        # only X64, passing -v to isabelle build
```

The script refuses to run if two architectures would share a heap directory.
The first build for an architecture also builds HOL and AutoCorres2 into that
architecture's heap directory.

## Tests

[`test/README.md`](test/README.md) describes the tests.

## License

Everything in this directory is free software, licensed under the GNU General
Public License, version 3 or (at your option) any later version. The license
text is in [`COPYING`](COPYING).

- `code/gzip_core.c` and `code/gzip_core.h` are modified versions of GNU Gzip 1.15:
  Copyright (C) Free Software Foundation, Inc. and Jean-loup Gailly, with
  modifications Copyright (C) 2026 Tjark Weber. Their headers describe the
  modifications.
- `test/gzip-tests/` holds unchanged copies of tests from GNU Gzip 1.15, each
  with its own copyright notice.
- `proofs/spec/Deflate_Spec_Test.thy` contains test data and text from GNU Gzip.
- All other files are Copyright (C) 2026 Tjark Weber.

This program is distributed in the hope that it will be useful, but WITHOUT ANY
WARRANTY; without even the implied warranty of MERCHANTABILITY or FITNESS FOR A
PARTICULAR PURPOSE. See the GNU General Public License for more details.
