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
   crc.c (gnulib/crc.c and gnulib/crc.h, see T3), at commit
   331c8d065a8a753de71f084f068473ccd5e4c34a, Gzip 1.15's gnulib submodule.

   Copyright (C) 1997-1999, 2001, 2006-2007, 2009-2026 Free Software
   Foundation, Inc.

   Copyright (C) 1992-1993 Jean-loup Gailly.
   Copyright (C) 2026 Tjark Weber.

   Modified by Tjark Weber in November and December 2026: the declarations
   of Gzip 1.15's gzip.h that the extracted code uses, together with the
   in-memory interface of zip and unzip, changed as described in (T1) to
   (T16) below, which also lists the changes to the .c files.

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
   FORCE_METHOD, no FULL_SEARCH, no IBM_Z_DFLTCC, no PKZIP_BUG_WORKAROUND,
   no SMALL_MEM, no MEDIUM_MEM, no MSDOS (so near is empty and there is no
   MAXSEG_64K), INBUFSIZ = OUTBUFSIZ = 0x8000 (Gzip's default is 0x40000;
   gzip allows any INBUFSIZ >= LIT_BUFSIZE, and the buffer sizes do not
   change the output of zip or unzip).  UNALIGNED_OK is supported: as in
   gzip's tailor.h, it is defined on RISC-V when the compiler defines
   __riscv_misaligned_fast, and it can be defined on the command line.
   Code for other configurations (#ifdef DEBUG and so on) is omitted
   without a marker; preprocessor defaults and checks are kept.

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

   The code follows Gzip's text, including its comments and layout, and
   marks each change with its number.  The changes fall into three
   groups: T1-T7 fix the scope of the code (only zip and unzip, without
   files, the operating system and the C library); T8-T12 keep its data
   in global variables and caller-supplied buffers, which the proofs are
   built on; and T13-T16 work around the subset of C that the C parser
   and AutoCorres2 accept.  Apart from the input formats that T1 omits,
   all changes preserve gzip -dc's behaviour on any input, including its
   output before an error and its exit status (in exit_code); the tests
   in test/ check this against the system gzip.

   Scope and environment:

   (T1)  Code for what zip and unzip do not do is omitted: set_file_type,
         statistics (input_len, bytes_in and bytes_out where they are not
         used, hufts), messages, tracing and assertions; storing a file
         (zip never seeks: seekable() is 0), so the method output of
         ct_init, flush_block's "*file_method = STORED" and gzip.c's
         global method; and the input formats other than gzip.  unzip
         handles the gzip format (get_method's first branch), with any
         number of members, followed by nothing, zero bytes or garbage;
         get_method returns -1 where gzip -d would decompress a zip file
         (as the first member) or a pack, compress or lzh file (as any
         member).  unzip behaves like gzip -dc: it is gzip.c's
         treat_stdin, with unzip.c's unzip for one member (here
         unzip_member) and get_method, which has no file descriptor and
         tests first instead of part_nb == 1.  It discards the stored
         file names and time stamps, which gzip uses to name the output
         file and to set its time.  Variables that only the omitted code
         shares (orig_crc and orig_len of unzip.c) became locals.
   (T2)  Gzip's longest_match selects its UNALIGNED_OK variant with #ifdef
         inside the function.  Here each variant is a function of its own,
         longest_match_unaligned and longest_match_aligned, with the text
         of the corresponding #ifdef branches, and longest_match names the
         one that UNALIGNED_OK selects.  For the verification, gzip_all.c
         defines GZ_BOTH_MATCHERS: both variants are compiled, and
         longest_match calls the one that the variable unaligned_ok
         (set by set_unaligned_ok) selects, so that the proofs cover both.
   (T3)  Headers and declarations: system headers, config.h and the
         gnulib headers are replaced by the few declarations that the
         code uses (tailor.h), and gnulib/crc.h also provides uint32_t,
         uint64_t and size_t.  Gzip's declarations of its modules are kept
         in this file, which omits those of omitted code; BITS comes from
         lzw.h.  Declarations shared between the files: input_eof and
         get_method, static functions of gzip.c in Gzip, are external and
         declared in this file, because unzip in unzip.c calls them;
         likewise the functions get_byte and try_byte of gzip.c (T13), and
         the pointer huft_pool of inflate.c (T12), which unzip sets.
         struct huft moved from inflate.c to this file because struct
         gz_work needs it.  The code is linked with gnulib's crc.c, as
         Gzip is.  The C parser translates a single file, so for the
         verification gzip_all.c includes all .c files and gnulib/crc.c.
   (T4)  Calls of the C library became C code: memcpy and memzero became
         loops (in inflate_codes, the memcpy fast path is replaced by the
         byte-wise loop that gzip uses with DEBUG), and memcmp became
         comparisons.
   (T5)  Files and the process: zip and unzip take the input and the
         output as buffers instead of file descriptors.  read_buf
         (file_read of zip.c, and the function pointer read_buf of
         bits.c) reads from the buffer src[0..src_len) into window and
         cannot fail; flush_outbuf and flush_window append to
         dst[0..dst_cap) and set gz_dst_overflow if it is full.  zip and
         unzip do what clear_bufs does in gzip.  The caller supplies
         zip's time stamp, which gzip's zip computes from time_stamp (0 if
         out of range), and the file name to store, which gzip's zip
         computes with gzip_base_name (NULL for no name, as for gzip -n
         or standard input).  Where gzip exits, unzip returns an error code
         (see unzip), and gzip_error, which exits in gzip, loops.  unzip
         sets exit_code as gzip does, starting from OK; after a successful
         return it is gzip's exit status (WARNING after trailing garbage).
   (T6)  Where gzip reads past the end of its input, fill_inbuf calls
         flush_window and read_error, which exits ("unexpected end of
         file").  Here fill_inbuf flushes the window like gzip, then sets
         src_eof and supplies a zero byte, and the code stops soon after:
         inflate_codes returns at the start of its loop and gzip_inflate
         after the current block, and unzip returns 4 after get_method,
         gzip_inflate and the trailer if src_eof is set.  Without these
         checks, the zero bytes after a truncated input could make unzip
         accept it or run forever.  As gzip has exited at that point,
         flush_window writes nothing once src_eof is set (it only empties
         the window), so dst holds exactly the output that gzip writes
         before it exits.
   (T7)  The C parser turns a global variable that the program never
         writes into a constant.  gzip's option parsing (gzip.c), which
         sets level and rsync, is represented by set_level and set_rsync,
         so that both are variables of the program state like in gzip.
         The GZIP environment variable (add_envopt of util.c) is not
         read.

   Data in global variables and caller-supplied buffers:

   (T8)  The large buffers are not static arrays but supplied by the caller
         in struct gz_work, like gzip's DYN_ALLOC configuration.
         (The C parser is very slow on arrays with 64K elements.)
   (T9)  Pointers into gzip's global arrays (window, prev/head, inbuf,
         outbuf, the Huffman trees, the huft tables, the code lengths of
         huft_build) became indices of type unsigned (or long for
         block_start); AutoCorres2 fails on gzip's head = prev + WSIZE.
         The five ct_data trees share one array trees[]; a "tree pointer"
         is the offset of the tree in it.  tree_desc pointers became an
         index into descs[].  NULL pointers became -1 (buffers, NO_TREE)
         or 0 (huft).  In longest_match_unaligned, the difference
         strend - scan of two indices is unsigned and is -1 converted to
         unsigned after a full-length match; (int) converts it back to -1
         (implementation-defined in C; gcc and AutoCorres2 wrap around).
   (T10) No address of a local array is taken: AutoCorres2 cannot
         abstract the heap of a function that takes the address of a local
         array.  (Local scalars whose address is taken, such as c of
         discard_input_bytes, tl, bl, td, bd of inflate_fixed and
         inflate_dynamic, and e of gzip_inflate, are as in Gzip: AutoCorres2
         puts them on a stack in its heap model.)  The code lengths ll
         (l of inflate_fixed, ll of inflate_dynamic) became a static global
         (there is no recursion or reentrancy).  get_method's local arrays
         magic and lenbuf, whose addresses are passed to updcrc, live in
         the caller-supplied buffer hdr (struct gz_work) instead.  SH and LG
         take an array and an index, because unzip applies LG to its local
         array buf, where LG (buf + 4) would take the address of buf.
   (T11) The union v of struct huft became the two fields n and t: the C
         parser accepts a union only if its members have the same size
         without padding, and n has 16 bits, t (an index, T9; in Gzip a
         pointer) 32 bits.  The unions of ct_data are as in Gzip.
   (T12) malloc/free for huft tables became a bump allocator over a pool of
         HUFT_POOL entries in the caller's buffer (T8), reset before each
         block; huft_free is a no-op.  An exhausted pool would return 3
         like a failing malloc, but the pool is large enough for any input,
         so that no allocation fails where Gzip's malloc succeeds:
         huft_build pads an incomplete code with codes of the maximum length
         (at most BMAX = 15) and builds all their tables.  A table at level
         h decodes the j bits after a prefix of h*l bits (l: the lookup bits
         of the first table), with h*l + j <= 15, and the tables of one
         level have distinct prefixes, so they have at most 2^15 entries
         together; with one link entry per table and at least two entries
         per table, at most 1.5 * 2^15.  A literal/length code (l >= 9 or a
         single level) has at most two levels, a distance code (l >= 6) at
         most three, and the bit-length code is one table of at most 129
         entries; inflate_dynamic builds the distance tables only after a
         complete literal/length code.  So a block allocates at most
         129 + 1.5 * 2^15 * (2 + 3) = 245889 < HUFT_POOL entries.  The
         index t of struct huft is unsigned to address them (T9).

   The C parser and AutoCorres2:

   (T13) The C parser rejects these expressions: increments, decrements
         and assignments of global variables inside expressions;
         increments and decrements of array elements inside expressions;
         side effects (also on local variables) in the operands of ?: and
         in the right operand of && and ||; two assignments to one
         variable in the same expression; chained assignments whose inner
         target is a global variable; and the comma operator, except in
         the third expression of a for statement.  A chained assignment
         or an assignment inside an expression to memory through a
         pointer (such as hdr[10]) is translated, but AutoCorres2's proof
         of what the function modifies then fails, and AutoCorres2 fails
         on the self-assignment of a global (wp = wp, which
         flush_output(wp) at the end of gzip_inflate would produce).
         (Function calls inside expressions, increments of local
         variables and chained assignments to local variables and global
         array elements are accepted.)  Such expressions are split into
         statements, and the macros put_byte, put_short, put_long,
         pqremove, INSERT_STRING, flush_output and NEEDBITS (with GETBYTE
         and NEXTBYTE) became statements; the macros get_byte and
         try_byte became functions (T3).  In longest_match, the loop
         conditions "(cur_match = prev[...]) > limit && --chain_length
         != 0" and "*++scan == *++match && ..." became a break and
         MATCH_STEP, and "continue" became an if around the rest of the
         loop body.
   (T14) The C parser does not accept compound literals, _Static_assert
         (static_assert) and string literals: put_short, put_long, SH and
         LG use casts instead of compound literals, the static_asserts are
         omitted, gzip_error has no message, and the magic strings
         (GZIP_MAGIC, OLD_GZIP_MAGIC and the omitted formats' magic) are
         written as bytes.  It reads a comment that starts with two
         asterisks as an annotation, so gzip.c's BUFFER_ALIGNED is empty
         instead of an empty comment.
   (T15) With UNALIGNED_OK, longest_match (here longest_match_unaligned,
         T2) reads two bytes of the window at a time as *(ush*)p, which C
         leaves undefined at odd addresses and the C parser's alignment
         guard rejects.  Such a load also breaks C's aliasing rule at any
         address, because window is an array of uch read through an lvalue
         of type ush.  Such a load became USH_AT(i), which assembles the
         two bytes window[i], window[i+1] in little-endian order (the byte
         order of all architectures above).  The code only compares such
         values for equality, which is the same in any byte order.
   (T16) AutoCorres2 cannot handle huft_build as one function.  It is split
         into helpers huft_sort (value table), huft_tables (create the
         tables of a new code length) and huft_entry (enter one code); its
         parameters and locals that the helpers use became static globals
         (hb_*), and its local struct huft r one local of each helper
         (fields of r that the code does not set are never read).  */

#ifndef GZIP_H                  /* (T3) */
#define GZIP_H

/* (T3) voidp, __attribute__ and the system headers omitted, see tailor.h;
   (T4)  memzero omitted */

typedef unsigned char  uch;
typedef unsigned short ush;
typedef unsigned long  ulg;

/* Return codes from gzip */
#define OK      0
#define ERROR   1
#define WARNING 2

/* Compression methods (see algorithm.doc) */
/* (T1) the other methods and the global method omitted */
#define DEFLATED    8

/* To save memory for 16 bit systems, some arrays are overlaid between
 * the various modules:
 * deflate:  prev+head   window      d_buf  l_buf  outbuf
 * unlzw:    tab_prefix  tab_suffix  stack  inbuf  outbuf
 * inflate:              window             inbuf
 * unpack:               window             inbuf  prefix_len
 * unlzh:    left+right  window      c_table inbuf c_len
 * For compression, input is done in window[]. For decompression, output
 * is done in window except for unlzw.
 */

#ifndef INBUFSIZ
#  ifdef SMALL_MEM
#    define INBUFSIZ  0x2000  /* input buffer size */
#  else
#    define INBUFSIZ  0x8000  /* input buffer size (Gzip: 0x40000) */
#  endif
#endif
#define INBUF_EXTRA  64     /* required by unlzw() */

#ifndef OUTBUFSIZ
#  ifdef SMALL_MEM
#    define OUTBUFSIZ   8192  /* output buffer size */
#  else
#    define OUTBUFSIZ 0x8000  /* output buffer size (Gzip: 0x40000) */
#  endif
#endif
#define OUTBUF_EXTRA 2048   /* required by unlzw() */

#ifndef DIST_BUFSIZE
#  ifdef SMALL_MEM
#    define DIST_BUFSIZE 0x2000 /* buffer for distances, see trees.c */
#  else
#    define DIST_BUFSIZE 0x8000 /* buffer for distances, see trees.c */
#  endif
#endif

/* (T8) The definitions for DYN_ALLOC, without ALLOC and FREE */
#  define EXTERN(type, array)  extern type * near array
#  define DECLARE(type, array, size)  type * near array

EXTERN(uch, inbuf);          /* input buffer */
EXTERN(uch, outbuf);         /* output buffer */
EXTERN(ush, d_buf);          /* buffer for distances, see trees.c */
EXTERN(uch, window);         /* Sliding window and suffix table (unlzw) */
#define tab_suffix window
#ifndef MAXSEG_64K
#  define tab_prefix prev    /* hash link (see deflate.c) */
#  define HEAD(i) prev[WSIZE + (i)]  /* hash head (see deflate.c) (T9) */
   EXTERN(ush, tab_prefix);  /* prefix code (see unlzw.c) */
#endif

extern uch *hdr;   /* (T10) header bytes of get_method */

/* (T3, T8) struct huft of inflate.c, which struct gz_work needs.
   Huffman code lookup table entry.
   Valid extra bits are 0..13.  e == 15 is EOB (end of block), e == 16
   means that n is a literal, 16 < e < 32 means that t is the index of
   the next table, which codes e - 16 bits, and lastly e == 99 indicates
   an unused code.  If a code with e == 99 is looked up, this implies an
   error in the data.  (T11) The union v became the fields n and t.  */
struct huft {
  uch e;                /* number of extra bits or operation */
  uch b;                /* number of bits in this code or subcode */
  ush n;                /* literal, length base, or distance base */
  unsigned t;           /* (T9, T12) index of next level of table in huft_pool */
};
#define HUFT_POOL 0x40000 /* (T12) entries of huft_pool */

/* (T8) Work space supplied by the caller, like gzip's DYN_ALLOC
   configuration: inbuf[INBUFSIZ + INBUF_EXTRA],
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

extern unsigned insize; /* valid bytes in inbuf */
extern unsigned inptr;  /* index of next byte to be processed in inbuf */
extern unsigned outcnt; /* bytes in output buffer */
extern int rsync;  /* deflate into rsyncable chunks */
/* (T7) rsync is nonzero for gzip's option --rsyncable (default 0,
   --no-rsyncable).  */
void set_rsync (int r);

extern off_t bytes_in;   /* number of input bytes */
extern off_t bytes_out;  /* number of output bytes */
/* (T1) header_bytes omitted */

/* (T5) In-memory input and output instead of ifd and ofd; (T1) ifname,
   ofname, program_name, time_stamp and ifile_size omitted */
extern const uch *src;
extern ulg src_len;
extern ulg src_pos;
extern int src_eof;     /* input read past its end (T6) */
extern uch *dst;
extern ulg dst_cap;
extern ulg gz_dst_len;          /* (T5) */
extern int gz_dst_overflow;     /* (T5) */

/* (T5) file_t and NO_FILE omitted */

/* (T1, T14) the magic headers omitted */

/* gzip flag byte */
/* (T1) ASCII_FLAG omitted */
#define HEADER_CRC   0x02 /* bit 1 set: CRC16 for the gzip header */
#define EXTRA_FIELD  0x04 /* bit 2 set: extra field present */
#define ORIG_NAME    0x08 /* bit 3 set: original file name present */
#define COMMENT      0x10 /* bit 4 set: file comment present */
#define ENCRYPTED    0x20 /* bit 5 set: file is encrypted */
#define RESERVED     0xC0 /* bit 6,7:   reserved */

/* (T1) the internal file attributes omitted */

#ifndef WSIZE
#  define WSIZE 0x8000     /* window size--must be a power of two, and */
#endif                     /*  at least 32K for zip's deflate method */
#  define BITS 16          /* (T3) from lzw.h: prev has 1 << BITS entries */

#define MIN_MATCH  3
#define MAX_MATCH  258
/* The minimum and maximum match lengths */

#define MIN_LOOKAHEAD (MAX_MATCH+MIN_MATCH+1)
/* Minimum amount of lookahead, except at the end of the input file.
 * See deflate.c for comments about the MIN_MATCH+1.
 */

#define MAX_DIST  (WSIZE-MIN_LOOKAHEAD)
/* In order to simplify the code, particularly on 16 bit machines, match
 * distances are limited to MAX_DIST instead of WSIZE.
 */

extern int exit_code;      /* program exit code */
/* (T1) quiet, test, to_stdout and save_orig_name omitted */
extern int level;          /* compression level */
/* (T7) Compression level 1..9 of zip, as gzip's option -1 .. -9 (default
   6).  Other levels are an error (gzip_error, which does not return).  */
void set_level (int n);

/* (T3, T13) get_byte and try_byte are functions, see gzip.c below */

/* put_byte is used for the compressed output, put_ubyte for the
 * uncompressed output. However unlzw() uses window for its
 * suffix table instead of its output buffer, so it does not use put_ubyte
 * (to be cleaned up).
 */
/* (T13) put_byte; (T3) put_ubyte omitted */
#define put_byte(c) {outbuf[outcnt] = (c); outcnt++; if (outcnt==OUTBUFSIZ) \
   flush_outbuf();}

/* Output a 16 bit value, lsb first (T13) */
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

/* Output a 32 bit value to the bit stream, lsb first (T13) */
#define put_long(n) { \
    put_short((n) & 0xffff); \
    put_short ((ulg) (n) >> 16); \
}

#define seekable()    0  /* force sequential output */
/* (T1) translate_eol omitted */

/* Macros for getting two-byte and four-byte header values (T10, T13) */
#define SH(p, i) ((uch) (p)[i] | ((uch) (p)[(i) + 1] << 8))
#define LG(p, i) ((ulg) (SH (p, i)) | ((ulg) (SH (p, (i) + 2)) << 16))

/* (T1) Diagnostic functions (Assert, Trace) omitted */

#define WARN(msg) \
  do \
    { \
      /* (T1) if (!quiet) fprintf msg; omitted */ \
      if (exit_code == OK) \
        exit_code = WARNING; \
    } \
  while (false)

/* (T3) Declarations of omitted functions are omitted.  */

        /* in zip.c: */
/* (T5) Compress in[0..n) into a gzip file (RFC 1952) at out[0..cap),
   exactly as "gzip -LEVEL" writes it for LEVEL = level, with --rsyncable
   if rsync is nonzero and --no-rsyncable otherwise, for a file
   with time stamp STAMP and base name NAME (a 0-terminated string, or
   NULL to store no name, as gzip -n or gzip on standard input does).
   Returns 0 (OK).  The output is left in dst[0..gz_dst_len);
   gz_dst_overflow is set if it did not fit into cap bytes (gz_dst_len is
   then cap).  */
int zip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work,
         const uch *name, ulg stamp);
extern int read_buf   (unsigned w, unsigned size);  /* (T5, T9) file_read */

        /* in unzip.c */
/* (T1) unzip_crc omitted */
/* (T1, T5) Decompress the gzip file in[0..n) into out[0..cap), as
   "gzip -dc" does: member after member, ignoring trailing zero bytes or
   garbage after a member.  Returns 0 on success; -1 if a header is not
   supported; the error code of gzip_inflate (1, 2: invalid data; 3: out of
   memory, which cannot happen, T12), where gzip would exit; 4 if the input
   ends too early (T6); or 1 if the CRC or the length in a trailer does not
   match.  The output, also before an error, is left in dst[0..gz_dst_len);
   gz_dst_overflow is set if it did not fit into cap bytes (gz_dst_len is
   then cap).  After a successful return, exit_code is gzip's exit status:
   OK, or WARNING after trailing garbage (T5).  */
int unzip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work);

        /* in gzip.c */
/* (T3, T13) the macros get_byte and try_byte as functions; input_eof and
   get_method are static in Gzip (T3: called by unzip in unzip.c) */
extern uch get_byte   (void);
extern int try_byte   (void);
extern int input_eof  (void);
extern int get_method (bool first);

        /* in deflate.c */
extern off_t gzip_deflate (int pack_level);
#ifdef GZ_BOTH_MATCHERS
extern void set_unaligned_ok (int u);  /* (T2) */
#endif

        /* in trees.c */
extern void ct_init     (void);                  /* (T1) */
extern int  ct_tally    (int dist, int lc);
extern off_t flush_block (long buf, ulg stored_len, int pad, int eof); /* (T9) */

        /* in bits.c */
extern void     bi_init    (void);               /* (T5) */
extern void     send_bits  (int value, int length);
extern unsigned bi_reverse (unsigned value, int length) _GL_ATTRIBUTE_CONST;
extern void     bi_windup  (void);
extern void     copy_block (unsigned buf, unsigned len, int header); /* (T9) */
/* (T5) read_buf is a function, see zip.c above */

        /* in util.c: */
extern ulg  updcrc        (const uch *s, unsigned n);
extern ulg  getcrc        (void) _GL_ATTRIBUTE_PURE;
extern int  fill_inbuf    (int eof_ok);
extern void flush_outbuf  (void);
extern void flush_window  (void);
_Noreturn extern void gzip_error (void);         /* (T14) no message */

        /* in inflate.c */
extern struct huft *huft_pool;                   /* (T3, T8, T12) */
extern int gzip_inflate (void);

#endif
