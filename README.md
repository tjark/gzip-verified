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
(T1 to T12) and argues that each one preserves behaviour. The main changes are:

- expressions with side effects are split into separate statements;
- pointers into Gzip's global arrays become array indices;
- file I/O becomes in-memory buffers;
- the Gzip header, the trailer and the CRC are left out;
- `huft_build` is split into helper functions.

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
- the compression level is from 1 to 9.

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

The proofs contain no `sorry`.

### What is not proved

- **Equality with Gzip's output.** The proofs show that `zip` produces some
  valid encoding of its input, not that it produces Gzip's exact bytes. The
  tests in `test/` check Gzip's exact bytes against the system Gzip.
- **That `gzip_core.c` matches Gzip.** The changes T1 to T12 are argued in
  comments and checked by the tests, not proved.
- **Invalid input to `unzip`.** The theorem is only about `unzip` on the
  output of `zip`. On some truncated streams, `gzip_core.c`
  supplies zero bytes where Gzip would read its trailer, and may loop forever.
- **The machine model.** The theorem is about AutoCorres2's translation of
  the C code. That translation uses the C parser's default target
  architecture, 32-bit ARM, where `unsigned long` and pointers are 32 bits
  wide. The C parser can target a 64-bit architecture instead (`X64`, `ARM64`
  or `RISCV64`, selected by the environment variable `L4V_ARCH` when
  AutoCorres2 is built), with 64-bit `long` and pointers; the proofs, which
  state sizes such as `n` and `cap` as 32-bit words, would then have to be
  adapted.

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
