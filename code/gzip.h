/* gzip.h -- common declarations for all gzip modules

   This version of gzip.h belongs to the compressor (compression levels 1
   to 9) and the decompressor of GNU Gzip for the gzip file format
   (RFC 1952), extracted from bits.c, trees.c, deflate.c, inflate.c,
   util.c, zip.c, unzip.c and gzip.c for verification with
   Isabelle/AutoCorres2.  Each of these files keeps the name of its Gzip
   original and contains the extracted part of it.

   Basis: GNU Gzip release 1.15 (2026-09-20), tag v1.15 of
   git://git.savannah.gnu.org/gzip.git, commit
   e6263160768c73f6117f3c1de78291a60f2cb796.  The CRC-32 is gnulib's
   crc.c (gnulib/crc.c and gnulib/crc.h, see T14), at commit
   331c8d065a8a753de71f084f068473ccd5e4c34a, Gzip 1.15's gnulib submodule.

   Copyright (C) 1997-1999, 2001, 2006-2007, 2009-2026 Free Software
   Foundation, Inc.

   Copyright (C) 1992-1993 Jean-loup Gailly.
   Copyright (C) 2026 Tjark Weber.

   Modified by Tjark Weber in November and December 2026: the declarations
   of Gzip 1.15's gzip.h that the extracted code uses, together with the
   in-memory interface of zip and unzip, changed as described in (T1) to
   (T18) below, which also lists the changes to the .c files.

   This program is free software; you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation; either version 3, or (at your option)
   any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program.  If not, see <https://www.gnu.org/licenses/>.

   Configuration: any level (the global level of gzip.c), with or without
   --rsyncable (the global rsync of gzip.c), no DEBUG, no ASMV, no
   FORCE_METHOD, no IBM_Z_DFLTCC,
   no PKZIP_BUG_WORKAROUND, no SMALL_MEM, no MEDIUM_MEM, no MSDOS (so
   near is empty and there is no MAXSEG_64K), INBUFSIZ = OUTBUFSIZ = 0x8000
   (gzip allows any INBUFSIZ >= LIT_BUFSIZE).  UNALIGNED_OK is supported:
   as in gzip's tailor.h, it is defined on RISC-V when the compiler defines
   __riscv_misaligned_fast, and it can be defined on the command line.

   Architectures: Gzip 1.15 compiles the same deflate.c, trees.c, bits.c,
   inflate.c and util.c on 32-bit ARM, ARM64, RISC-V 64 and x86-64.  The
   only architecture-dependent choices of these files are the width of
   long (and so of ulg), the assembler longest_match ASMV (i386, m68k and
   ia64 only, none of which is one of these), IBM_Z_DFLTCC (s390x only),
   and UNALIGNED_OK (above), which selects a different longest_match.
   Gzip uses gnulib's slice-by-8 CRC-32 on all of them, except that on
   x86-64 processors with the pclmul and avx instructions gnulib computes
   the CRC of at least 16 bytes with these instructions instead
   (gnulib/crc.c).

   The code follows gzip's text.  All changes preserve behaviour; they are
   needed because the C parser of AutoCorres2 only accepts a subset of C,
   or they make the code independent of files and the operating system:

   (T1)  The C parser rejects side effects on global variables inside
         expressions, side effects in the right operand of && and || and
         in the operands of ?:, the comma operator, chained assignments to
         global variables and two assignments to one variable in the same
         expression.  Such expressions are split into statements, and the
         macros put_byte, put_short, pqremove, INSERT_STRING and NEEDBITS
         (with GETBYTE and NEXTBYTE) became statements.  In longest_match,
         the loop conditions "(cur_match = prev[...]) > limit &&
         --chain_length != 0" and "*++scan == *++match && ..." became a
         break and MATCH_STEP.
   (T2)  Pointers into gzip's global arrays (window, prev/head, inbuf,
         outbuf, the Huffman trees, the huft tables, the code lengths of
         huft_build) became indices; AutoCorres2 fails on gzip's
         head = prev + WSIZE.  The five ct_data trees share one array
         trees[]; a "tree pointer" is the offset of the tree in it.
         tree_desc pointers became an index into descs[].  NULL pointers
         became -1 (buffers, NO_TREE) or 0 (huft).
   (T3)  Locals whose address is taken became static globals (no recursion
         or reentrancy): the code lengths ll (l of inflate_fixed, ll of
         inflate_dynamic) and the output parameters *t, *m of huft_build
         (huft_t, huft_m) and *e of inflate_block (inflate_e).
   (T4)  Unions in ct_data and struct huft became plain structs: no field
         is read after the other field of its union has been written.
   (T5)  malloc/free for huft tables became a bump allocator over a
         static pool that is reset before each block; huft_free is a
         no-op.  An exhausted pool returns 3 like a failing malloc.
   (T6)  memcpy/memzero became loops.  In inflate_codes, the memcpy fast
         path is replaced by the byte-wise loop that gzip uses with DEBUG.
   (T7)  File I/O: zip and unzip take the input and the output as buffers
         instead of file descriptors.  read_buf (file_read of zip.c) reads
         from the buffer src[0..src_len), flush_outbuf and flush_window
         append to dst[0..dst_cap).  fill_inbuf supplies zero bytes after
         the end of the input, where gzip reports a read error and exits
         (but see T18).
         unzip returns an error code where gzip exits or reports an error
         (see unzip).  The caller supplies zip's time stamp, which gzip's
         zip computes from time_stamp (0 if out of range), and the file
         name to store, which gzip's zip computes with gzip_base_name
         (NULL for no name, as for gzip -n or standard input).
   (T8)  Code that only matters for set_file_type, statistics
         (input_len, hufts), tracing and assertions is omitted.
         gzip_error, which exits in gzip, loops.  Of gzip's input formats,
         unzip handles the gzip format (get_method's first branch), with
         any number of members, followed by nothing, zero bytes or
         garbage, which gzip ignores with a warning; get_method returns -1
         where gzip -d would decompress a zip file (as the first member) or
         a pack, compress or lzh file (as any member).  unzip behaves like
         gzip -dc: it is gzip.c's treat_stdin, with unzip.c's unzip for one
         member (here unzip_member) and get_method, which takes whether
         the member is the first one instead of counting the members in
         part_nb.  It discards the stored file names and time stamps,
         which gzip uses to name the output file and to set its time.
   (T9)  The large buffers are not static arrays but supplied by the caller
         in struct gz_work, like gzip's DYN_ALLOC configuration.
         (The C parser is very slow on arrays with 64K elements.)
   (T10) AutoCorres2 cannot handle huft_build as one function.  It is split
         into helpers huft_sort (value table), huft_tables (create the
         tables of a new code length) and huft_entry (enter one code); its
         parameters and locals that the helpers use became static globals.
   (T11) AutoCorres2 fails on the self-assignment wp = wp, which
         flush_output(wp) at the end of gzip_inflate would produce.
   (T12) The C parser turns a global variable that the program never
         writes into a constant.  gzip's option parsing (gzip.c), which
         sets level and rsync, is represented by set_level and set_rsync,
         so that both are variables of the program state like in gzip.
   (T13) With UNALIGNED_OK, longest_match (here longest_match_unaligned,
         T17) reads two bytes of the window at a time as *(ush*)p.  Such
         a load became USH_AT(i), which assembles the two bytes window[i],
         window[i+1] in little-endian order (the byte order of all
         architectures above).  The code only compares such values for
         equality, which is the same in any byte order.
   (T14) The CRC-32 is computed by gnulib's crc32_update (gnulib/crc.c,
         adapted as described there).  get_method's local arrays magic and lenbuf
         and discard_input_bytes's local c, whose addresses are passed to
         updcrc, live in the caller-supplied buffer hdr (struct gz_work).
   (T15) The C parser does not support compound literals: SH and LG of
         gzip.h use casts, and take the array and an index.  memcmp became
         comparisons.
   (T16) System headers are replaced by the few declarations that the code
         uses, in tailor.h; gnulib/crc.h also provides uint32_t and size_t.
         Gzip's declarations of its modules are kept in this file, which
         omits those that the extracted code does not use.  The code is
         linked with gnulib's crc.c, as Gzip is.  The C parser translates
         a single file, so for the verification gzip_all.c includes all
         .c files and gnulib/crc.c.
   (T17) Gzip's longest_match selects its UNALIGNED_OK variant with #ifdef
         inside the function.  Here each variant is a function of its own,
         longest_match_unaligned and longest_match_aligned, with the text
         of the corresponding #ifdef branches, and longest_match names the
         one that UNALIGNED_OK selects.  For the verification, gzip_all.c
         defines GZ_BOTH_MATCHERS: both variants are compiled, and
         longest_match calls the one that the variable unaligned_ok
         (set by set_unaligned_ok) selects, so that the proofs cover both.
   (T18) Where gzip reads past the end of its input, fill_inbuf calls
         read_error, which exits ("unexpected end of file").  Here
         fill_inbuf sets src_eof and supplies a zero byte (T7), and the
         code stops soon after: inflate_codes returns at the start of its
         loop and gzip_inflate after the current block, and unzip returns
         4 after get_method, gzip_inflate and the trailer if src_eof is
         set.  Without these checks, the zero bytes after a truncated
         input could make unzip accept it or run forever.  */

#ifndef GZIP_H
#define GZIP_H

typedef unsigned char  uch;
typedef unsigned short ush;
typedef unsigned long  ulg;

#define OK      0
#define ERROR   1

#define DEFLATED    8

#define HEADER_CRC   0x02 /* bit 1 set: CRC16 for the gzip header */
#define EXTRA_FIELD  0x04 /* bit 2 set: extra field present */
#define ORIG_NAME    0x08 /* bit 3 set: original file name present */
#define COMMENT      0x10 /* bit 4 set: file comment present */
#define ENCRYPTED    0x20 /* bit 5 set: file is encrypted */
#define RESERVED     0xC0 /* bit 6,7:   reserved */

#define INBUFSIZ     0x8000
#define INBUF_EXTRA  64
#define OUTBUFSIZ    0x8000
#define OUTBUF_EXTRA 2048
#define DIST_BUFSIZE 0x8000
#define WSIZE 0x8000
#define BITS 16

#define MIN_MATCH  3
#define MAX_MATCH  258
#define MIN_LOOKAHEAD (MAX_MATCH+MIN_MATCH+1)
#define MAX_DIST  (WSIZE-MIN_LOOKAHEAD)

/* Huffman decoding table entry of inflate.c, without the union v (T4) */
struct huft {
  uch e;    /* number of extra bits or operation */
  uch b;    /* number of bits in this code or subcode */
  ush n;    /* literal, length base, or distance base */
  ush t;    /* index of next level of table in huft_pool */
};
#define HUFT_POOL 0x4000

/* Work space supplied by the caller (T9): inbuf[INBUFSIZ + INBUF_EXTRA],
   outbuf[OUTBUFSIZ + OUTBUF_EXTRA], d_buf[DIST_BUFSIZE], window[2 * WSIZE],
   prev[1 << BITS], huft_pool[HUFT_POOL], hdr[HDR_SIZE]; unzip uses only
   inbuf, window, huft_pool and hdr.  */
#define HDR_SIZE 16
struct gz_work {
  uch *inbuf;
  uch *outbuf;
  ush *d_buf;
  uch *window;
  ush *prev;
  struct huft *huft_pool;
  uch *hdr;
};

extern uch *inbuf;     /* input buffer */
extern uch *outbuf;    /* output buffer */
extern ush *d_buf;     /* buffer for distances, see trees.c */
extern uch *window;    /* Sliding window and suffix table (unlzw) */
extern ush *prev;      /* prev[0..WSIZE) and head[0..WSIZE) */
#define HEAD(i) prev[WSIZE + (i)]     /* head = prev + WSIZE (T2) */

extern unsigned insize; /* valid bytes in inbuf */
extern unsigned inptr;  /* index of next byte to be processed in inbuf */
extern unsigned outcnt; /* bytes in output buffer */

extern off_t bytes_in;   /* number of input bytes */
extern off_t bytes_out;  /* number of output bytes */

extern uch *hdr;   /* header bytes of get_method (T14) */

/* In-memory input and output (T7) */
extern const uch *src;
extern ulg src_len;
extern ulg src_pos;
extern int src_eof;     /* input read past its end (T18) */
extern uch *dst;
extern ulg dst_cap;

/* Compression level 1..9 of zip, as gzip's option -1 .. -9 (default 6).
   Other levels are an error (gzip_error, which does not return).  */
extern int level;
void set_level (int n);

/* Nonzero for gzip's option --rsyncable (default 0, --no-rsyncable).  */
extern int rsync;
void set_rsync (int r);

/* Compress in[0..n) into a gzip file (RFC 1952) at out[0..cap), exactly
   as "gzip -LEVEL" writes it for LEVEL = level, with --rsyncable if
   rsync is nonzero and --no-rsyncable otherwise, for a file
   with time stamp STAMP and base name NAME (a 0-terminated string, or
   NULL to store no name, as gzip -n or gzip on standard input does).
   Returns 0 (OK).  The compressed length is left in gz_dst_len;
   gz_dst_overflow is set if the output did not fit into cap bytes (T7).  */
int zip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work,
         const uch *name, ulg stamp);

/* Decompress the gzip file in[0..n) into out[0..cap), as "gzip -dc" does:
   member after member, ignoring trailing zero bytes or garbage after a
   member.  Returns 0 on success; -1 if a header is not supported; the
   error code of gzip_inflate (1, 2: invalid data; 3: out of table memory),
   where gzip would exit; 4 if the input ends too early (T18); or 1 if the
   CRC or the length in a trailer does not match.  The decompressed length is left in
   gz_dst_len (T7).  */
int unzip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work);

extern ulg gz_dst_len;
extern int gz_dst_overflow;

#define seekable()    0  /* force sequential output */

#define put_byte(c) {outbuf[outcnt] = (c); outcnt++; if (outcnt==OUTBUFSIZ) \
   flush_outbuf();}

/* Output a 16 bit value, lsb first */
#define put_short(w) \
{ if (outcnt < OUTBUFSIZ-2) { \
    outbuf[outcnt] = (w) & 0xff; \
    outcnt++; \
    outbuf[outcnt] = (ush) (w) >> 8; \
    outcnt++; \
  } else { \
    put_byte ((w) & 0xff); \
    put_byte ((ush) (w) >> 8); \
  } \
}

/* Output a 32 bit value to the bit stream, lsb first */
#define put_long(n) { \
    put_short((n) & 0xffff); \
    put_short ((ulg) (n) >> 16); \
}

/* Macros for getting two-byte and four-byte header values (T15) */
#define SH(p, i) ((ush) (p)[i] | ((ush) (p)[(i) + 1] << 8))
#define LG(p, i) ((ulg) (SH (p, i)) | ((ulg) (SH (p, (i) + 2)) << 16))

/* in deflate.c */
extern unsigned int prev_length;
extern unsigned strstart;
extern unsigned match_start;
extern unsigned max_chain_length;
extern unsigned good_match;
extern long block_start;
off_t gzip_deflate (int pack_level);
#ifdef GZ_BOTH_MATCHERS
void set_unaligned_ok (int u);
#endif

/* in trees.c */
void ct_init (void);
int  ct_tally (int dist, int lc);
off_t flush_block (long buf, ulg stored_len, int pad, int eof);

/* in bits.c */
void     bi_init (void);
void     send_bits (int value, int length);
unsigned bi_reverse (unsigned value, int length);
void     bi_windup (void);
void     copy_block (unsigned buf, unsigned len, int header);

/* in zip.c */
unsigned read_buf (unsigned w, unsigned size);

/* in inflate.c */
extern struct huft *huft_pool;
int gzip_inflate (void);

/* in gzip.c */
uch get_byte (void);
int try_byte (void);
int input_eof (void);
int get_method (int first);

/* in util.c */
ulg  updcrc (uch const *s, unsigned n);
ulg  getcrc (void);
int  fill_inbuf (int eof_ok);
void flush_outbuf (void);
void flush_window (void);
void gzip_error (void);

#endif
