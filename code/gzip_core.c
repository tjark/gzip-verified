/* gzip_core.c -- the compressor (compression levels 1 to 9) and the
   decompressor of GNU Gzip for the gzip file format (RFC 1952), extracted
   from zip.c, unzip.c, gzip.c, deflate.c, trees.c, bits.c, inflate.c and
   util.c for verification with Isabelle/AutoCorres2.

   Basis: GNU Gzip release 1.15 (2026-09-20), tag v1.15 of
   git://git.savannah.gnu.org/gzip.git, commit
   e6263160768c73f6117f3c1de78291a60f2cb796.  The CRC-32 is gnulib's
   crc.c (crc.c and crc.h in this directory, see T14), at commit
   331c8d065a8a753de71f084f068473ccd5e4c34a, Gzip 1.15's gnulib submodule.

   Copyright (C) 1997-1999, 2001, 2006-2007, 2009-2026 Free Software
   Foundation, Inc.
   Copyright (C) 1992-1993 Jean-loup Gailly.
   Copyright (C) 2026 Tjark Weber.

   Modified by Tjark Weber in November and December 2026: extracted from
   Gzip 1.15 and changed as described in (T1) to (T17) below.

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

   Configuration: any level (the global level of gzip.c), no --rsyncable,
   no DEBUG, no ASMV, no FORCE_METHOD, no IBM_Z_DFLTCC,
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
   the CRC of at least 16 bytes with these instructions instead (crc.c).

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
         the end of the input, where gzip reports a read error and exits.
         unzip returns an error code where gzip exits or reports an error
         (see unzip).  The caller supplies zip's time stamp, which gzip's
         zip computes from time_stamp (0 if out of range), and the file
         name to store, which gzip's zip computes with gzip_base_name
         (NULL for no name, as for gzip -n or standard input).
   (T8)  Code that only matters for rsync, set_file_type, statistics
         (input_len, hufts), tracing and assertions is omitted.
         gzip_error, which exits in gzip, loops.  Of gzip's input formats,
         unzip handles the gzip format with a single member (get_method's
         first branch); gzip -d also accepts concatenated members, zip,
         pack, compress and lzh files.  unzip behaves like gzip -dc: it
         discards the stored file name and time stamp, which gzip uses to
         name the output file and to set its time.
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
         sets level, is represented by set_level, so that level is a
         variable of the program state like in gzip.
   (T13) With UNALIGNED_OK, longest_match (here longest_match_unaligned,
         T17) reads two bytes of the window at a time as *(ush*)p.  Such
         a load became USH_AT(i), which assembles the two bytes window[i],
         window[i+1] in little-endian order (the byte order of all
         architectures above).  The code only compares such values for
         equality, which is the same in any byte order.
   (T14) The CRC-32 is computed by gnulib's crc32_update (crc.c, adapted
         as described there).  get_method's local arrays magic and lenbuf
         and discard_input_bytes's local c, whose addresses are passed to
         updcrc, live in the caller-supplied buffer hdr (struct gz_work).
   (T15) The C parser does not support compound literals: SH and LG of
         gzip.h use casts, and take the array and an index.  memcmp became
         comparisons.
   (T16) This file includes crc.h, as util.c does; crc.h also provides
         uint32_t and size_t.  It is linked with crc.c, as Gzip is.  The
         C parser translates a single file, so for the verification
         gzip_all.c includes this file and crc.c.
   (T17) Gzip's longest_match selects its UNALIGNED_OK variant with #ifdef
         inside the function.  Here each variant is a function of its own,
         longest_match_unaligned and longest_match_aligned, with the text
         of the corresponding #ifdef branches, and longest_match names the
         one that UNALIGNED_OK selects.  For the verification, gzip_all.c
         defines GZ_BOTH_MATCHERS: both variants are compiled, and
         longest_match calls the one that the variable unaligned_ok
         (set by set_unaligned_ok) selects, so that the proofs cover both.  */

#include "gzip_core.h"
#include "crc.h"

typedef unsigned char  uch;
typedef unsigned short ush;
typedef unsigned long  ulg;
typedef long long      off_t;

#define NULL ((void *) 0)

/* gzip.h */
#define ERROR   1
#define DEFLATED    8
#define HEADER_CRC   0x02 /* bit 1 set: CRC16 for the gzip header */
#define EXTRA_FIELD  0x04 /* bit 2 set: extra field present */
#define ORIG_NAME    0x08 /* bit 3 set: original file name present */
#define COMMENT      0x10 /* bit 4 set: file comment present */
#define ENCRYPTED    0x20 /* bit 5 set: file is encrypted */
#define RESERVED     0xC0 /* bit 6,7:   reserved */

/* tailor.h: Unix */
#define OS_CODE  0x03

#define bool  _Bool     /* stdbool.h */
#define true  1
#define false 0

#define EOF (-1)

/* ===========================================================================
 * tailor.h
 */

#define near            /* not MSDOS */

#if defined __riscv_misaligned_fast && !defined UNALIGNED_OK
#  define UNALIGNED_OK
#endif

/* ===========================================================================
 * gzip.h
 */

#define OK      0

#define MIN_MATCH  3
#define MAX_MATCH  258
#define MIN_LOOKAHEAD (MAX_MATCH+MIN_MATCH+1)
#define MAX_DIST  (WSIZE-MIN_LOOKAHEAD)

/* The large buffers are supplied by the caller (T9):
   inbuf[INBUFSIZ + INBUF_EXTRA], outbuf[OUTBUFSIZ + OUTBUF_EXTRA],
   d_buf[DIST_BUFSIZE], window[2 * WSIZE], prev[1 << BITS], and
   huft_pool[HUFT_POOL] below.  */
static uch *inbuf;
static uch *outbuf;
static ush *d_buf;
static uch *window;
static ush *prev;                     /* prev[0..WSIZE) and head[0..WSIZE) */
#define HEAD(i) prev[WSIZE + (i)]     /* head = prev + WSIZE (T2) */

static unsigned insize;  /* valid bytes in inbuf */
static unsigned inptr;   /* index of next byte to be processed in inbuf */
static unsigned outcnt;  /* bytes in output buffer */

int level = 6;           /* compression level (gzip.c) */

/* gzip.c's options -1 .. -9: level = optc - '0' (T12) */
void set_level (int n)
{
  level = n;
}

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

static void gzip_error (void)
{
  for (;;)
    ;
}

/* ===========================================================================
 * In-memory replacement of the file I/O of util.c and zip.c   (T7)
 */

static const uch *src;
static ulg src_len;
static ulg src_pos;
static uch *dst;
static ulg dst_cap;
ulg gz_dst_len;
int gz_dst_overflow;

static void write_dst (uch c)
{
  if (gz_dst_len < dst_cap) {
    dst[gz_dst_len] = c;
    gz_dst_len++;
  } else {
    gz_dst_overflow = 1;
  }
}

/* ===========================================================================
 * CRC (util.c) and byte counts (gzip.c)
 */

/* crc32_update of gnulib's crc.h (T14) */

static ulg crc = 0L;         /* crc on uncompressed file data */
static off_t bytes_in;       /* number of input bytes */
static off_t bytes_out;      /* number of output bytes */

/* Run a set of bytes through the crc shift register.  If s is a NULL
   pointer, then initialize the crc shift register contents instead.
   Return the current crc in either case.  */
static ulg updcrc (uch const *s, unsigned n)
{
    crc = (s == NULL ? 0 : crc32_update (crc, (const char *) s, n));
    return crc;
}

/* Return a current CRC value.  */
static ulg getcrc (void)
{
  return crc;
}

/* read_buf = file_read: read at most size bytes into window[w..] and
   update the crc and the input size */
static unsigned read_buf (unsigned w, unsigned size)
{
  unsigned len = 0;
  while (len < size && src_pos < src_len) {
    window[w + len] = src[src_pos];
    len++;
    src_pos++;
  }
  if (len == 0) return len;
  updcrc (window + w, len);
  bytes_in += (off_t)len;
  return len;
}

static int fill_inbuf (int eof_ok)
{
  insize = 0;
  while (insize < INBUFSIZ && src_pos < src_len) {
    inbuf[insize] = src[src_pos];
    insize++;
    src_pos++;
  }
  if (insize == 0) {
    if (eof_ok)
      return EOF;
    inbuf[0] = 0;   /* gzip would read its trailer here */
    insize = 1;
  }
  inptr = 1;
  return inbuf[0];
}

static void flush_outbuf (void)
{
  unsigned i;
  if (outcnt == 0)
    return;
  for (i = 0; i < outcnt; i++)
    write_dst (outbuf[i]);
  outcnt = 0;
}

static void flush_window (void)
{
  unsigned i;
  if (outcnt == 0)
    return;
  updcrc (window, outcnt);
  for (i = 0; i < outcnt; i++)
    write_dst (window[i]);
  bytes_out += (off_t)outcnt;
  outcnt = 0;
}

/* ===========================================================================
 * bits.c
 */

static ush bi_buf;
#define Buf_size (8 * 2*sizeof(char))
static int bi_valid;

static void bi_init (void)
{
  bi_buf = 0;
  bi_valid = 0;
}

static void send_bits (int value, int length)
{
  if (bi_valid > (int)Buf_size - length) {
    bi_buf |= (value << bi_valid);
    put_short(bi_buf);
    bi_buf = (ush)value >> (Buf_size - bi_valid);
    bi_valid += length - Buf_size;
  } else {
    bi_buf |= value << bi_valid;
    bi_valid += length;
  }
}

static unsigned bi_reverse (unsigned code, int len)
{
  register unsigned res = 0;
  do {
    res |= code & 1;
    code >>= 1;
    res <<= 1;
  } while (--len > 0);
  return res >> 1;
}

static void bi_windup (void)
{
  if (bi_valid > 8) {
    put_short(bi_buf);
  } else if (bi_valid > 0) {
    put_byte(bi_buf);
  }
  bi_buf = 0;
  bi_valid = 0;
}

/* buf is an index into window (T2) */
static void copy_block (unsigned buf, unsigned len, int header)
{
  bi_windup();
  if (header) {
    put_short((ush)len);
    put_short((ush)~len);
  }
  while (len--) {
    put_byte(window[buf++]);
  }
}

/* ===========================================================================
 * trees.c
 */

#define MAX_BITS 15
#define MAX_BL_BITS 7
#define LENGTH_CODES 29
#define LITERALS  256
#define END_BLOCK 256
#define L_CODES (LITERALS+1+LENGTH_CODES)
#define D_CODES   30
#define BL_CODES  19

static int near extra_lbits[LENGTH_CODES]
   = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};

static int near extra_dbits[D_CODES]
   = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};

static int near extra_blbits[BL_CODES]
   = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,7};

#define STORED_BLOCK 0
#define STATIC_TREES 1
#define DYN_TREES    2

#define LIT_BUFSIZE  0x8000

#define REP_3_6      16
#define REPZ_3_10    17
#define REPZ_11_138  18

/* Without the unions fc and dl (T4) */
typedef struct ct_data {
  ush freq;  /* frequency count */
  ush code;  /* bit string */
  ush dad;   /* father node in Huffman tree */
  ush len;   /* length of bit string */
} ct_data;

#define HEAP_SIZE (2*L_CODES+1)

/* The trees dyn_ltree[HEAP_SIZE], dyn_dtree[2*D_CODES+1],
   static_ltree[L_CODES+2], static_dtree[D_CODES], bl_tree[2*BL_CODES+1]
   at these offsets in trees[] (T2):  */
#define DYN_LTREE    0
#define DYN_DTREE    (DYN_LTREE + HEAP_SIZE)
#define STATIC_LTREE (DYN_DTREE + 2*D_CODES+1)
#define STATIC_DTREE (STATIC_LTREE + L_CODES+2)
#define BL_TREE      (STATIC_DTREE + D_CODES)
#define TREES_SIZE   (BL_TREE + 2*BL_CODES+1)
#define NO_TREE      (-1)

static ct_data near trees[TREES_SIZE];

typedef struct tree_desc {
  int dyn_tree;     /* the dynamic tree */
  int static_tree;  /* corresponding static tree or NO_TREE */
  int near *extra_bits; /* extra bits for each code or NULL */
  int extra_base;   /* base index for extra_bits */
  int elems;        /* max number of elements in the tree */
  int max_length;   /* max bit length for the codes */
  int max_code;     /* largest code with non zero frequency */
} tree_desc;

/* l_desc, d_desc and bl_desc (T2) */
#define L_DESC  0
#define D_DESC  1
#define BL_DESC 2
static tree_desc near descs[3] = {
{DYN_LTREE, STATIC_LTREE, extra_lbits, LITERALS+1, L_CODES, MAX_BITS, 0},
{DYN_DTREE, STATIC_DTREE, extra_dbits, 0,          D_CODES, MAX_BITS, 0},
{BL_TREE,   NO_TREE,      extra_blbits, 0,         BL_CODES, MAX_BL_BITS, 0}};

static ush near bl_count[MAX_BITS+1];

static uch near bl_order[BL_CODES]
   = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};

static int near heap[2*L_CODES+1];
static int heap_len;
static int heap_max;

static uch near depth[2*L_CODES+1];

static uch length_code[MAX_MATCH-MIN_MATCH+1];

static uch dist_code[512];

static int near base_length[LENGTH_CODES];

static int near base_dist[D_CODES];

#define l_buf inbuf

static uch near flag_buf[(LIT_BUFSIZE/8)];

static unsigned last_lit;
static unsigned last_dist;
static unsigned last_flags;
static uch flags;
static uch flag_bit;

static ulg opt_len;
static ulg static_len;

static off_t compressed_len;

extern long block_start;
extern unsigned near strstart;

static void init_block (void);
static void pqdownheap (int tree, int k);
static void gen_bitlen (int desc);
static void gen_codes (int tree, int max_code);
static void build_tree (int desc);
static void scan_tree (int tree, int max_code);
static void send_tree (int tree, int max_code);
static int  build_bl_tree (void);
static void send_all_trees (int lcodes, int dcodes, int blcodes);
static void compress_block (int ltree, int dtree);

#define send_code(c, tree) send_bits(trees[(tree) + (c)].code, trees[(tree) + (c)].len)

#define d_code(dist) \
   ((dist) < 256 ? dist_code[dist] : dist_code[256+((dist)>>7)])

#define MAX(a,b) (a >= b ? a : b)

static void ct_init (void)
{
  int n;
  int bits;
  int length;
  int code;
  int dist;

  compressed_len = 0L;

  if (trees[STATIC_DTREE + 0].len != 0) return; /* ct_init already called */

  length = 0;
  for (code = 0; code < LENGTH_CODES-1; code++) {
    base_length[code] = length;
    for (n = 0; n < (1<<extra_lbits[code]); n++) {
      length_code[length++] = (uch)code;
    }
  }
  length_code[length-1] = (uch)code;

  dist = 0;
  for (code = 0 ; code < 16; code++) {
    base_dist[code] = dist;
    for (n = 0; n < (1<<extra_dbits[code]); n++) {
      dist_code[dist++] = (uch)code;
    }
  }
  dist >>= 7;
  for ( ; code < D_CODES; code++) {
    base_dist[code] = dist << 7;
    for (n = 0; n < (1<<(extra_dbits[code]-7)); n++) {
      dist_code[256 + dist++] = (uch)code;
    }
  }

  for (bits = 0; bits <= MAX_BITS; bits++) bl_count[bits] = 0;
  n = 0;
  while (n <= 143) { trees[STATIC_LTREE + n++].len = 8; bl_count[8]++; }
  while (n <= 255) { trees[STATIC_LTREE + n++].len = 9; bl_count[9]++; }
  while (n <= 279) { trees[STATIC_LTREE + n++].len = 7; bl_count[7]++; }
  while (n <= 287) { trees[STATIC_LTREE + n++].len = 8; bl_count[8]++; }
  gen_codes (STATIC_LTREE, L_CODES+1);

  for (n = 0; n < D_CODES; n++) {
    trees[STATIC_DTREE + n].len = 5;
    trees[STATIC_DTREE + n].code = bi_reverse(n, 5);
  }

  init_block();
}

static void init_block (void)
{
  int n;

  for (n = 0; n < L_CODES;  n++) trees[DYN_LTREE + n].freq = 0;
  for (n = 0; n < D_CODES;  n++) trees[DYN_DTREE + n].freq = 0;
  for (n = 0; n < BL_CODES; n++) trees[BL_TREE + n].freq = 0;

  trees[DYN_LTREE + END_BLOCK].freq = 1;
  opt_len = 0L;
  static_len = 0L;
  last_lit = 0;
  last_dist = 0;
  last_flags = 0;
  flags = 0; flag_bit = 1;
}

#define SMALLEST 1

#define pqremove(tree, top) \
{\
    top = heap[SMALLEST]; \
    heap[SMALLEST] = heap[heap_len]; \
    heap_len--; \
    pqdownheap(tree, SMALLEST); \
}

#define smaller(tree, n, m) \
   (trees[(tree) + (n)].freq < trees[(tree) + (m)].freq || \
   (trees[(tree) + (n)].freq == trees[(tree) + (m)].freq && depth[n] <= depth[m]))

static void pqdownheap (int tree, int k)
{
  int v = heap[k];
  int j = k << 1;
  while (j <= heap_len) {
    if (j < heap_len && smaller(tree, heap[j+1], heap[j])) j++;

    if (smaller(tree, v, heap[j])) break;

    heap[k] = heap[j];  k = j;

    j <<= 1;
  }
  heap[k] = v;
}

static void gen_bitlen (int desc)
{
  int tree       = descs[desc].dyn_tree;
  int *extra     = descs[desc].extra_bits;
  int base       = descs[desc].extra_base;
  int max_code   = descs[desc].max_code;
  int max_length = descs[desc].max_length;
  int stree      = descs[desc].static_tree;
  int h;
  int n, m;
  int bits;
  int xbits;
  ush f;
  int overflow = 0;

  for (bits = 0; bits <= MAX_BITS; bits++) bl_count[bits] = 0;

  trees[tree + heap[heap_max]].len = 0;

  for (h = heap_max+1; h < HEAP_SIZE; h++) {
    n = heap[h];
    bits = trees[tree + trees[tree + n].dad].len + 1;
    if (bits > max_length) { bits = max_length; overflow++; }
    trees[tree + n].len = (ush)bits;

    if (n > max_code) continue;

    bl_count[bits]++;
    xbits = 0;
    if (n >= base) xbits = extra[n-base];
    f = trees[tree + n].freq;
    opt_len += (ulg)f * (bits + xbits);
    if (stree != NO_TREE) static_len += (ulg)f * (trees[stree + n].len + xbits);
  }
  if (overflow == 0) return;

  do {
    bits = max_length-1;
    while (bl_count[bits] == 0) bits--;
    bl_count[bits]--;
    bl_count[bits+1] += 2;
    bl_count[max_length]--;
    overflow -= 2;
  } while (overflow > 0);

  for (bits = max_length; bits != 0; bits--) {
    n = bl_count[bits];
    while (n != 0) {
      m = heap[--h];
      if (m > max_code) continue;
      if (trees[tree + m].len != (unsigned) bits) {
        opt_len += ((long)bits-(long)trees[tree + m].len)*(long)trees[tree + m].freq;
        trees[tree + m].len = (ush)bits;
      }
      n--;
    }
  }
}

static void gen_codes (int tree, int max_code)
{
  ush next_code[MAX_BITS+1];
  ush code = 0;
  int bits;
  int n;

  for (bits = 1; bits <= MAX_BITS; bits++) {
    next_code[bits] = code = (code + bl_count[bits-1]) << 1;
  }

  for (n = 0;  n <= max_code; n++) {
    int len = trees[tree + n].len;
    if (len == 0) continue;
    trees[tree + n].code = bi_reverse(next_code[len], len);
    next_code[len]++;
  }
}

static void build_tree (int desc)
{
  int tree   = descs[desc].dyn_tree;
  int stree  = descs[desc].static_tree;
  int elems  = descs[desc].elems;
  int n, m;
  int max_code = -1;
  int node = elems;

  heap_len = 0; heap_max = HEAP_SIZE;

  for (n = 0; n < elems; n++) {
    if (trees[tree + n].freq != 0) {
      heap_len++;
      heap[heap_len] = max_code = n;
      depth[n] = 0;
    } else {
      trees[tree + n].len = 0;
    }
  }

  while (heap_len < 2) {
    int new;
    heap_len++;
    if (max_code < 2) {
      new = heap[heap_len] = ++max_code;
    } else {
      new = heap[heap_len] = 0;
    }
    trees[tree + new].freq = 1;
    depth[new] = 0;
    opt_len--; if (stree != NO_TREE) static_len -= trees[stree + new].len;
  }
  descs[desc].max_code = max_code;

  for (n = heap_len/2; n >= 1; n--) pqdownheap(tree, n);

  do {
    pqremove(tree, n);
    m = heap[SMALLEST];

    heap_max--; heap[heap_max] = n;
    heap_max--; heap[heap_max] = m;

    trees[tree + node].freq = trees[tree + n].freq + trees[tree + m].freq;
    depth[node] = (uch) (MAX(depth[n], depth[m]) + 1);
    trees[tree + n].dad = trees[tree + m].dad = (ush)node;

    heap[SMALLEST] = node++;
    pqdownheap(tree, SMALLEST);

  } while (heap_len >= 2);

  heap_max--; heap[heap_max] = heap[SMALLEST];

  gen_bitlen (desc);

  gen_codes (tree, max_code);
}

static void scan_tree (int tree, int max_code)
{
  int n;
  int prevlen = -1;
  int curlen;
  int nextlen = trees[tree + 0].len;
  int count = 0;
  int max_count = 7;
  int min_count = 4;

  if (nextlen == 0) { max_count = 138; min_count = 3; }
  trees[tree + max_code+1].len = (ush)0xffff; /* guard */

  for (n = 0; n <= max_code; n++) {
    curlen = nextlen; nextlen = trees[tree + n+1].len;
    if (++count < max_count && curlen == nextlen) {
      continue;
    } else if (count < min_count) {
      trees[BL_TREE + curlen].freq += count;
    } else if (curlen != 0) {
      if (curlen != prevlen) trees[BL_TREE + curlen].freq++;
      trees[BL_TREE + REP_3_6].freq++;
    } else if (count <= 10) {
      trees[BL_TREE + REPZ_3_10].freq++;
    } else {
      trees[BL_TREE + REPZ_11_138].freq++;
    }
    count = 0; prevlen = curlen;
    if (nextlen == 0) {
      max_count = 138; min_count = 3;
    } else if (curlen == nextlen) {
      max_count = 6; min_count = 3;
    } else {
      max_count = 7; min_count = 4;
    }
  }
}

static void send_tree (int tree, int max_code)
{
  int n;
  int prevlen = -1;
  int curlen;
  int nextlen = trees[tree + 0].len;
  int count = 0;
  int max_count = 7;
  int min_count = 4;

  if (nextlen == 0) { max_count = 138; min_count = 3; }

  for (n = 0; n <= max_code; n++) {
    curlen = nextlen; nextlen = trees[tree + n+1].len;
    if (++count < max_count && curlen == nextlen) {
      continue;
    } else if (count < min_count) {
      do { send_code(curlen, BL_TREE); } while (--count != 0);

    } else if (curlen != 0) {
      if (curlen != prevlen) {
        send_code(curlen, BL_TREE); count--;
      }
      send_code(REP_3_6, BL_TREE); send_bits(count-3, 2);

    } else if (count <= 10) {
      send_code(REPZ_3_10, BL_TREE); send_bits(count-3, 3);

    } else {
      send_code(REPZ_11_138, BL_TREE); send_bits(count-11, 7);
    }
    count = 0; prevlen = curlen;
    if (nextlen == 0) {
      max_count = 138; min_count = 3;
    } else if (curlen == nextlen) {
      max_count = 6; min_count = 3;
    } else {
      max_count = 7; min_count = 4;
    }
  }
}

static int build_bl_tree (void)
{
  int max_blindex;

  scan_tree (DYN_LTREE, descs[L_DESC].max_code);
  scan_tree (DYN_DTREE, descs[D_DESC].max_code);

  build_tree (BL_DESC);

  for (max_blindex = BL_CODES-1; max_blindex >= 3; max_blindex--) {
    if (trees[BL_TREE + bl_order[max_blindex]].len != 0) break;
  }
  opt_len += 3*(max_blindex+1) + 5+5+4;

  return max_blindex;
}

static void send_all_trees (int lcodes, int dcodes, int blcodes)
{
  int rank;

  send_bits(lcodes-257, 5);
  send_bits(dcodes-1,   5);
  send_bits(blcodes-4,  4);
  for (rank = 0; rank < blcodes; rank++) {
    send_bits(trees[BL_TREE + bl_order[rank]].len, 3);
  }

  send_tree (DYN_LTREE, lcodes-1);

  send_tree (DYN_DTREE, dcodes-1);
}

/* buf is an index into window, or -1 for NULL (T2) */
static off_t flush_block (long buf, ulg stored_len, int pad, int eof)
{
  ulg opt_lenb, static_lenb;
  int max_blindex;

  flag_buf[last_flags] = flags;

  build_tree (L_DESC);

  build_tree (D_DESC);

  max_blindex = build_bl_tree();

  opt_lenb = (opt_len+3+7)>>3;
  static_lenb = (static_len+3+7)>>3;

  if (static_lenb <= opt_lenb) opt_lenb = static_lenb;

  if (stored_len <= opt_lenb && eof && compressed_len == 0L && seekable()) {
    if (buf == -1)
      gzip_error ();

    copy_block(buf, (unsigned)stored_len, 0);
    compressed_len = stored_len << 3;

  } else if (stored_len+4 <= opt_lenb && buf != -1) {
    send_bits((STORED_BLOCK<<1)+eof, 3);
    compressed_len = (compressed_len + 3 + 7) & ~7L;
    compressed_len += (stored_len + 4) << 3;

    copy_block(buf, (unsigned)stored_len, 1);

  } else if (static_lenb == opt_lenb) {
    send_bits((STATIC_TREES<<1)+eof, 3);
    compress_block (STATIC_LTREE, STATIC_DTREE);
    compressed_len += 3 + static_len;
  } else {
    send_bits((DYN_TREES<<1)+eof, 3);
    send_all_trees(descs[L_DESC].max_code+1, descs[D_DESC].max_code+1, max_blindex+1);
    compress_block (DYN_LTREE, DYN_DTREE);
    compressed_len += 3 + opt_len;
  }
  init_block();

  if (eof) {
    bi_windup();
    compressed_len += 7;
  } else if (pad && (compressed_len % 8) != 0) {
    send_bits((STORED_BLOCK<<1)+eof, 3);
    compressed_len = (compressed_len + 3 + 7) & ~7L;
    copy_block(buf, 0, 1);
  }

  return compressed_len >> 3;
}

static int ct_tally (int dist, int lc)
{
  l_buf[last_lit] = (uch)lc;
  last_lit++;
  if (dist == 0) {
    trees[DYN_LTREE + lc].freq++;
  } else {
    dist--;

    trees[DYN_LTREE + length_code[lc]+LITERALS+1].freq++;
    trees[DYN_DTREE + d_code(dist)].freq++;

    d_buf[last_dist] = (ush)dist;
    last_dist++;
    flags |= flag_bit;
  }
  flag_bit <<= 1;

  if ((last_lit & 7) == 0) {
    flag_buf[last_flags] = flags;
    last_flags++;
    flags = 0; flag_bit = 1;
  }
  if (level > 2 && (last_lit & 0xfff) == 0) {
    ulg out_length = (ulg)last_lit*8L;
    ulg in_length = (ulg)strstart-block_start;
    int dcode;
    for (dcode = 0; dcode < D_CODES; dcode++) {
      out_length += (ulg)trees[DYN_DTREE + dcode].freq*(5L+extra_dbits[dcode]);
    }
    out_length >>= 3;
    if (last_dist < last_lit/2 && out_length < in_length/2) return 1;
  }
  return (last_lit == LIT_BUFSIZE-1 || last_dist == DIST_BUFSIZE);
}

static void compress_block (int ltree, int dtree)
{
  unsigned dist;
  int lc;
  unsigned lx = 0;
  unsigned dx = 0;
  unsigned fx = 0;
  uch flag = 0;
  unsigned code;
  int extra;

  if (last_lit != 0) do {
    if ((lx & 7) == 0) flag = flag_buf[fx++];
    lc = l_buf[lx++];
    if ((flag & 1) == 0) {
      send_code(lc, ltree);
    } else {
      code = length_code[lc];
      send_code(code+LITERALS+1, ltree);
      extra = extra_lbits[code];
      if (extra != 0) {
        lc -= base_length[code];
        send_bits(lc, extra);
      }
      dist = d_buf[dx++];
      code = d_code(dist);

      send_code(code, dtree);
      extra = extra_dbits[code];
      if (extra != 0) {
        dist -= base_dist[code];
        send_bits(dist, extra);
      }
    }
    flag >>= 1;
  } while (lx < last_lit);

  send_code(END_BLOCK, ltree);
}

/* ===========================================================================
 * deflate.c
 */

#define HASH_BITS  15

#define HASH_SIZE (unsigned)(1<<HASH_BITS)
#define HASH_MASK (HASH_SIZE-1)
#define WMASK     (WSIZE-1)

#define NIL 0

#define TOO_FAR 4096

typedef ush Pos;
typedef unsigned IPos;

static ulg window_size = (ulg)2*WSIZE;

long block_start;

static unsigned ins_h;

#define H_SHIFT  ((HASH_BITS+MIN_MATCH-1)/MIN_MATCH)

unsigned int near prev_length;

unsigned near strstart;
unsigned near match_start;
static int eofile;
static unsigned lookahead;

unsigned max_chain_length;

static unsigned int max_lazy_match;
#define max_insert_length  max_lazy_match

unsigned good_match;

typedef struct config {
   ush good_length;
   ush max_lazy;
   ush nice_length;
   ush max_chain;
} config;

static int nice_match;

static config configuration_table[10] = {
/*      good lazy nice chain */
/* 0 */ {0,    0,  0,    0},  /* store only */
/* 1 */ {4,    4,  8,    4},  /* maximum speed, no lazy matches */
/* 2 */ {4,    5, 16,    8},
/* 3 */ {4,    6, 32,   32},

/* 4 */ {4,    4, 16,   16},  /* lazy matches */
/* 5 */ {8,   16, 32,   32},
/* 6 */ {8,   16, 128, 128},
/* 7 */ {8,   32, 128, 256},
/* 8 */ {32, 128, 258, 1024},
/* 9 */ {32, 258, 258, 4096}}; /* maximum compression */

static void fill_window (void);
static off_t deflate_fast (void);

#define UPDATE_HASH(h,c) (h = (((h)<<H_SHIFT) ^ (c)) & HASH_MASK)

/* A statement instead of a comma expression (T1) */
#define INSERT_STRING(s, match_head) \
   { UPDATE_HASH(ins_h, window[(s) + MIN_MATCH-1]); \
     prev[(s) & WMASK] = match_head = HEAD(ins_h); \
     HEAD(ins_h) = (s); }

static void lm_init (int pack_level)
{
  register unsigned j;

  if (pack_level < 1 || pack_level > 9) gzip_error ();

  for (j = 0; j < HASH_SIZE; j++) HEAD(j) = 0;   /* memzero (T6) */

  max_lazy_match   = configuration_table[pack_level].max_lazy;
  good_match       = configuration_table[pack_level].good_length;
  nice_match       = configuration_table[pack_level].nice_length;
  max_chain_length = configuration_table[pack_level].max_chain;

  strstart = 0;
  block_start = 0L;

#define READ_BUF_SIZE (sizeof (int) <= 2 ? (unsigned) WSIZE : 2 * WSIZE)
  lookahead = read_buf (0, READ_BUF_SIZE);

  if (lookahead == 0 || lookahead == (unsigned)EOF) {
    eofile = 1; lookahead = 0;
    return;
  }
  eofile = 0;
  while (lookahead < MIN_LOOKAHEAD && !eofile) fill_window();

  ins_h = 0;
  for (j=0; j<MIN_MATCH-1; j++) UPDATE_HASH(ins_h, window[j]);
}

/* No side effects in the right operand of && (T1) */
#define MATCH_STEP \
  if (window[++scan] != window[++match]) break;

/* longest_match has a variant for UNALIGNED_OK.  Gzip selects it with #ifdef
   inside the function; here each variant is a function of its own (T17). */

#if defined UNALIGNED_OK || defined GZ_BOTH_MATCHERS
/* *(ush*)(window + i) (T13) */
#define USH_AT(i) ((ush) (window[i] | (window[(i) + 1] << 8)))

/* No side effects in the right operand of && (T1) */
#define MATCH_STEP2 \
  scan += 2; match += 2; if (USH_AT(scan) != USH_AT(match)) break;

static int longest_match_unaligned (IPos cur_match)
{
  unsigned chain_length = max_chain_length;
  register unsigned scan = strstart;
  register unsigned match;
  register int len;
  int best_len = prev_length;
  IPos limit = strstart > (IPos)MAX_DIST ? strstart - (IPos)MAX_DIST : NIL;

  register unsigned strend = strstart + MAX_MATCH - 1;
  register ush scan_start = USH_AT(scan);
  register ush scan_end   = USH_AT(scan + best_len-1);

  if (prev_length >= good_match) {
    chain_length >>= 2;
  }

  do {
    match = cur_match;

    if (USH_AT(match + best_len-1) == scan_end &&
        USH_AT(match)              == scan_start) {

      scan++; match++;

      do {
        MATCH_STEP2 MATCH_STEP2 MATCH_STEP2 MATCH_STEP2
      } while (scan < strend);

      if (window[scan] == window[match]) scan++;

      len = (MAX_MATCH - 1) - (int)(strend - scan);
      scan = strend - (MAX_MATCH-1);

      if (len > best_len) {
        match_start = cur_match;
        best_len = len;
        if (len >= nice_match) break;
        scan_end = USH_AT(scan + best_len-1);
      }
    }
    cur_match = prev[cur_match & WMASK];
    if (cur_match <= limit) break;
  } while (--chain_length != 0);

  return best_len;
}
#endif

#if !defined UNALIGNED_OK || defined GZ_BOTH_MATCHERS
static int longest_match_aligned (IPos cur_match)
{
  unsigned chain_length = max_chain_length;
  register unsigned scan = strstart;
  register unsigned match;
  register int len;
  int best_len = prev_length;
  IPos limit = strstart > (IPos)MAX_DIST ? strstart - (IPos)MAX_DIST : NIL;

  register unsigned strend = strstart + MAX_MATCH;
  register uch scan_end1  = window[scan + best_len-1];
  register uch scan_end   = window[scan + best_len];

  if (prev_length >= good_match) {
    chain_length >>= 2;
  }

  do {
    match = cur_match;

    if (window[match + best_len]   == scan_end  &&
        window[match + best_len-1] == scan_end1 &&
        window[match]              == window[scan] &&
        window[match + 1]          == window[scan + 1]) {

      scan += 2; match += 2;

      do {
        MATCH_STEP MATCH_STEP MATCH_STEP MATCH_STEP
        MATCH_STEP MATCH_STEP MATCH_STEP MATCH_STEP
      } while (scan < strend);

      len = MAX_MATCH - (int)(strend - scan);
      scan = strend - MAX_MATCH;

      if (len > best_len) {
        match_start = cur_match;
        best_len = len;
        if (len >= nice_match) break;
        scan_end1  = window[scan + best_len-1];
        scan_end   = window[scan + best_len];
      }
    }
    cur_match = prev[cur_match & WMASK];
    if (cur_match <= limit) break;
  } while (--chain_length != 0);

  return best_len;
}
#endif

#ifdef GZ_BOTH_MATCHERS
/* For the verification (gzip_all.c), both variants are compiled, and
   longest_match calls the one that unaligned_ok selects (T17). */
static int unaligned_ok;

void set_unaligned_ok (int u)
{
  unaligned_ok = u;
}

static int longest_match (IPos cur_match)
{
  if (unaligned_ok) return longest_match_unaligned (cur_match);
  return longest_match_aligned (cur_match);
}
#elif defined UNALIGNED_OK
#  define longest_match longest_match_unaligned
#else
#  define longest_match longest_match_aligned
#endif

static void fill_window (void)
{
  register unsigned n, m;
  unsigned more = (unsigned)(window_size - (ulg)lookahead - (ulg)strstart);

  if ((unsigned) EOF <= more) {
    more = (unsigned) EOF - 1;
  } else if (strstart >= WSIZE+MAX_DIST) {
    for (n = 0; n < WSIZE; n++) window[n] = window[n + WSIZE];   /* memcpy (T6) */
    match_start -= WSIZE;
    strstart    -= WSIZE;

    block_start -= (long) WSIZE;

    for (n = 0; n < HASH_SIZE; n++) {
      m = HEAD(n);
      HEAD(n) = (Pos)(m >= WSIZE ? m-WSIZE : NIL);
    }
    for (n = 0; n < WSIZE; n++) {
      m = prev[n];
      prev[n] = (Pos)(m >= WSIZE ? m-WSIZE : NIL);
    }
    more += WSIZE;
  }
  if (!eofile) {
    n = read_buf(strstart+lookahead, more);
    if (n == 0 || n == (unsigned)EOF) {
      eofile = 1;
      for (m = 0; m < MIN_MATCH - 1; m++)            /* memzero (T6) */
        window[strstart + lookahead + m] = 0;
    } else {
      lookahead += n;
    }
  }
}

#define FLUSH_BLOCK(eof) \
   flush_block(block_start >= 0L ? block_start : -1, \
               (long)strstart - block_start, flush-1, (eof))

static off_t deflate_fast (void)
{
  IPos hash_head;
  int flush = 0;
  unsigned match_length = 0;

  prev_length = MIN_MATCH-1;
  while (lookahead != 0) {
    INSERT_STRING(strstart, hash_head);

    if (hash_head != NIL && strstart - hash_head <= MAX_DIST
        && strstart <= window_size - MIN_LOOKAHEAD) {
      match_length = longest_match (hash_head);
      if (match_length > lookahead) match_length = lookahead;
    }
    if (match_length >= MIN_MATCH) {
      flush = ct_tally(strstart-match_start, match_length - MIN_MATCH);

      lookahead -= match_length;

      if (match_length <= max_insert_length) {
        match_length--;
        do {
          strstart++;
          INSERT_STRING(strstart, hash_head);
        } while (--match_length != 0);
        strstart++;
      } else {
        strstart += match_length;
        match_length = 0;
        ins_h = window[strstart];
        UPDATE_HASH(ins_h, window[strstart+1]);
      }
    } else {
      flush = ct_tally (0, window[strstart]);
      lookahead--;
      strstart++;
    }
    if (flush) { FLUSH_BLOCK(0); block_start = strstart; }

    while (lookahead < MIN_LOOKAHEAD && !eofile) fill_window();
  }
  return FLUSH_BLOCK(1);
}

static off_t gzip_deflate (int pack_level)
{
  IPos hash_head;
  IPos prev_match;
  int flush = 0;
  int match_available = 0;
  register unsigned match_length = MIN_MATCH-1;

  lm_init (pack_level);
  if (pack_level <= 3)
    return deflate_fast();

  while (lookahead != 0) {
    INSERT_STRING(strstart, hash_head);

    prev_length = match_length; prev_match = match_start;
    match_length = MIN_MATCH-1;

    if (hash_head != NIL && prev_length < max_lazy_match &&
        strstart - hash_head <= MAX_DIST &&
        strstart <= window_size - MIN_LOOKAHEAD) {
      match_length = longest_match (hash_head);
      if (match_length > lookahead) match_length = lookahead;

      if (match_length == MIN_MATCH && strstart-match_start > TOO_FAR){
        match_length--;
      }
    }
    if (prev_length >= MIN_MATCH && match_length <= prev_length) {

      flush = ct_tally(strstart-1-prev_match, prev_length - MIN_MATCH);

      lookahead -= prev_length-1;
      prev_length -= 2;
      do {
        strstart++;
        INSERT_STRING(strstart, hash_head);
        prev_length--;           /* global: not in the condition (T1) */
      } while (prev_length != 0);
      match_available = 0;
      match_length = MIN_MATCH-1;
      strstart++;

      if (flush) { FLUSH_BLOCK(0); block_start = strstart; }
    } else if (match_available) {
      flush = ct_tally (0, window[strstart-1]);
      if (flush) { FLUSH_BLOCK(0); block_start = strstart; }
      strstart++;
      lookahead--;
    } else {
      match_available = 1;
      strstart++;
      lookahead--;
    }

    while (lookahead < MIN_LOOKAHEAD && !eofile) fill_window();
  }
  if (match_available) ct_tally (0, window[strstart-1]);

  return FLUSH_BLOCK(1);
}

/* Speed options for the general purpose bit flag (zip.c).  */
#define SLOW 2
#define FAST 4

/* zip.c */
int zip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work,
         const uch *name, ulg stamp)
{
  uch  flags = 0;         /* general purpose bit flags */
  ush  deflate_flags = 0; /* pkzip -es, -en or -ex equivalent */

  inbuf = work->inbuf;
  outbuf = work->outbuf;
  d_buf = work->d_buf;
  window = work->window;
  prev = work->prev;

  src = in;
  src_len = n;
  src_pos = 0;
  dst = out;
  dst_cap = cap;
  gz_dst_len = 0;
  gz_dst_overflow = 0;
  outcnt = 0;
  bytes_in = 0;

  /* Write the header to the gzip file. See algorithm.doc for the format */

  put_byte(0x1f);          /* magic header */
  put_byte(0x8b);
  put_byte(DEFLATED);      /* compression method */

  if (name != NULL) {
      flags |= ORIG_NAME;
  }
  put_byte(flags);         /* general flags */
  put_long (stamp);

  /* Write deflated file to zip file */
  updcrc (NULL, 0);

  bi_init();
  ct_init();
  if (level == 1)
    deflate_flags |= FAST;
  else if (level == 9)
    deflate_flags |= SLOW;

  put_byte((uch)deflate_flags); /* extra flags */
  put_byte(OS_CODE);            /* OS identifier */

  if (name != NULL) {
      const uch *p = name;
      uch c;
      do {
          c = *p;
          put_byte (c);
          p++;
      } while (c);
  }

  gzip_deflate (level);

  /* Write the crc and uncompressed size */
  {
    ulg crc_val = getcrc ();   /* gzip: put_long (getcrc ()) (T1) */
    put_long (crc_val);
  }
  put_long ((ulg)bytes_in);

  flush_outbuf();
  return OK;
}

/* ===========================================================================
 * inflate.c
 */

/* struct huft (without the union v, T4) is defined in gzip_core.h */

static int huft_free (unsigned t);

static bool fresh;

#define slide window
#define wp outcnt
#define flush_output(w) { fresh = false; wp = (w); flush_window (); }

static unsigned border[] = {
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15};
static ush cplens[] = {
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 0, 0};
static ush cplext[] = {
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
        3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 99, 99};
static ush cpdist[] = {
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
        257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
        8193, 12289, 16385, 24577};
static ush cpdext[] = {
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
        7, 7, 8, 8, 9, 9, 10, 10, 11, 11,
        12, 12, 13, 13};

static ulg bb;
static unsigned bk;

static ush mask_bits[] = {
    0x0000,
    0x0001, 0x0003, 0x0007, 0x000f, 0x001f, 0x003f, 0x007f, 0x00ff,
    0x01ff, 0x03ff, 0x07ff, 0x0fff, 0x1fff, 0x3fff, 0x7fff, 0xffff
};

/* GETBYTE and NEXTBYTE are expanded into NEEDBITS as statements (T1) */
#define NEEDBITS(n) {while(k<(n)){ \
    if (inptr < insize) { b|=((ulg)(uch)inbuf[inptr])<<k; inptr++; } \
    else { wp = w; b|=((ulg)(uch)fill_inbuf(0))<<k; } \
    k+=8;}}
#define DUMPBITS(n) {b>>=(n);k-=(n);}

static int lbits = 9;
static int dbits = 6;

#define BMAX 16
#define N_MAX 288

/* malloc replacement (T5) */
static struct huft *huft_pool;
static unsigned huft_used;

static unsigned huft_alloc (unsigned size)
{
  unsigned q;
  if (size > HUFT_POOL - 1 - huft_used)
    return 0;
  q = 1 + huft_used;
  huft_used += size;
  return q;
}

/* code lengths: l[] of inflate_fixed and ll[] of inflate_dynamic (T3) */
static unsigned ll[286+30];

/* output parameters *t and *m of huft_build (T3) */
static unsigned huft_t;
static int huft_m;

/* parameters and locals of huft_build shared with its helpers huft_sort,
   huft_tables and huft_entry (T3, T10) */
static unsigned hb_n;   /* n: number of codes */
static unsigned hb_s;   /* s: number of simple-valued codes (0..s-1) */
static ush *hb_d;       /* d: list of base values for non-simple codes */
static ush *hb_e;       /* e: list of extra bits for non-simple codes */
static unsigned hb_t;   /* t: link field *t points to (0: huft_t) */
static unsigned hb_c[BMAX+1];   /* c: bit length count table */
static int hb_g;        /* g: maximum code length */
static int hb_h;        /* h: table level */
static unsigned hb_i;   /* i: counter, current code */
static int hb_k;        /* k: number of bits in current code */
static int hb_l;        /* l: bits per table (returned in m) */
static unsigned hb_p;   /* p: pointer into v[] (an index) */
static unsigned hb_q;   /* q: points to current table (an index) */
static unsigned hb_u[BMAX];     /* u: table stack */
static unsigned hb_v[N_MAX];    /* v: values in order of bit length */
static int hb_w;        /* w: bits before this table == (l * h) */
static unsigned hb_x[BMAX+1];   /* x: bit offsets, then code stack */
static unsigned hb_z;   /* z: number of entries in current table */

/* Make a table of values in order of bit lengths, from the lengths
   ll[b..b+n) (T10); i is the maximum code length g */
static void huft_sort (unsigned b, unsigned n, unsigned i)
{
  register unsigned j;
  register unsigned p;
  unsigned xp;

  /* Generate starting offsets into the value table for each length */
  hb_x[1] = j = 0;
  p = 1;  xp = 2;
  while (--i) {
    hb_x[xp++] = (j += hb_c[p++]);
  }

  /* Make a table of values in order of bit lengths */
  p = b;  i = 0;
  do {
    if ((j = ll[p++]) != 0) {
      hb_v[hb_x[j]] = i;
      hb_x[j]++;
    }
  } while (++i < n);
}

/* Make tables up to the required level for a code of length k, where
   a codes of this length remain (T10) */
static int huft_tables (unsigned a)
{
  unsigned f;
  register unsigned j;
  struct huft r;
  unsigned xp;

  while (hb_k > hb_w + hb_l)
  {
    hb_h++;
    hb_w += hb_l;

    /* compute minimum size table less than or equal to l bits */
    hb_z = hb_g - hb_w;
    hb_z = hb_z > (unsigned)hb_l ? hb_l : hb_z;
    if ((f = 1 << (j = hb_k - hb_w)) > a + 1)
    {
      f -= a + 1;
      xp = hb_k;
      if (j < hb_z)
        while (++j < hb_z)
        {
          if ((f <<= 1) <= hb_c[++xp])
            break;
          f -= hb_c[xp];
        }
    }
    hb_z = 1 << j;

    /* allocate and link in new table */
    hb_q = huft_alloc (hb_z + 1);
    if (hb_q == 0)
    {
      if (hb_h)
        huft_free(hb_u[0]);
      return 3;
    }
    if (hb_t == 0)
      huft_t = hb_q + 1;
    else
      huft_pool[hb_t].t = hb_q + 1;
    hb_t = hb_q;
    huft_pool[hb_t].t = 0;
    hb_q++;
    hb_u[hb_h] = hb_q;

    /* connect to last table, if there is one */
    if (hb_h)
    {
      hb_x[hb_h] = hb_i;
      r.b = (uch)hb_l;
      r.e = (uch)(16 + j);
      r.t = hb_q;
      j = hb_i >> (hb_w - hb_l);
      huft_pool[hb_u[hb_h-1] + j] = r;
    }
  }
  return 0;
}

/* Enter the code i of length k (T10) */
static void huft_entry (void)
{
  unsigned f;
  register unsigned j;
  struct huft r;

  /* set up table entry in r */
  r.b = (uch)(hb_k - hb_w);
  if (hb_p >= hb_n)
    r.e = 99;
  else if (hb_v[hb_p] < hb_s)
  {
    r.e = (uch)(hb_v[hb_p] < 256 ? 16 : 15);
    r.n = (ush)(hb_v[hb_p]);
    hb_p++;
  }
  else
  {
    r.e = (uch)hb_e[hb_v[hb_p] - hb_s];
    r.n = hb_d[hb_v[hb_p] - hb_s];
    hb_p++;
  }

  /* fill code-like entries with r */
  f = 1 << (hb_k - hb_w);
  for (j = hb_i >> hb_w; j < hb_z; j += f)
    huft_pool[hb_q + j] = r;

  /* backwards increment the k-bit code i */
  for (j = 1 << (hb_k - 1); hb_i & j; j >>= 1)
    hb_i ^= j;
  hb_i ^= j;

  /* backup over finished tables */
  while ((hb_i & ((1 << hb_w) - 1)) != hb_x[hb_h])
  {
    hb_h--;
    hb_w -= hb_l;
  }
}

/* b: offset of the code lengths in ll (T2, T3) */
static int huft_build (unsigned b, unsigned n, unsigned s, ush *d, ush *e)
{
  unsigned a;
  register unsigned i;
  register unsigned j;
  register unsigned p;
  register unsigned q;
  int y;
  int r;

  hb_n = n; hb_s = s; hb_d = d; hb_e = e; hb_t = 0;

  /* Generate counts for each bit length */
  for (i = 0; i <= BMAX; i++) hb_c[i] = 0;   /* memzero (T6) */
  p = b;  i = n;
  do {
    hb_c[ll[p]]++;
    p++;
  } while (--i);
  if (hb_c[0] == n)
  {
    q = huft_alloc (3);
    if (q == 0)
      return 3;
    huft_pool[q].t = 0;
    huft_pool[q + 1].e = 99;
    huft_pool[q + 1].b = 1;
    huft_pool[q + 2].e = 99;
    huft_pool[q + 2].b = 1;
    huft_t = q + 1;
    huft_m = 1;
    return 0;
  }

  /* Find minimum and maximum length, bound *m by those */
  hb_l = huft_m;
  for (j = 1; j <= BMAX; j++)
    if (hb_c[j])
      break;
  hb_k = j;
  if ((unsigned)hb_l < j)
    hb_l = j;
  for (i = BMAX; i; i--)
    if (hb_c[i])
      break;
  hb_g = i;
  if ((unsigned)hb_l > i)
    hb_l = i;
  huft_m = hb_l;

  /* Adjust last length count to fill out codes, if needed */
  for (y = 1 << j; j < i; j++) {
    if ((y -= hb_c[j]) < 0)
      return 2;
    y <<= 1;
  }
  if ((y -= hb_c[i]) < 0)
    return 2;
  hb_c[i] += y;

  huft_sort (b, n, i);
  hb_n = hb_x[hb_g];

  /* Generate the Huffman codes and for each, make the table entries */
  hb_x[0] = 0; hb_i = 0;
  hb_p = 0;
  hb_h = -1;
  hb_w = -hb_l;
  hb_u[0] = 0;
  hb_q = 0;
  hb_z = 0;

  for (; hb_k <= hb_g; hb_k++)
  {
    a = hb_c[hb_k];
    while (a--)
    {
      if ((r = huft_tables (a)) != 0)
        return r;
      huft_entry ();
    }
  }

  /* Return true (1) if we were given an incomplete table */
  return y != 0 && hb_g != 1;
}

/* free is a no-op on the pool (T5) */
static int huft_free (unsigned t)
{
  return 0;
}

static int inflate_codes (unsigned tl, unsigned td, int bl, int bd)
{
  register unsigned e;
  unsigned n, d;
  unsigned w;
  unsigned t;
  unsigned ml, md;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  ml = mask_bits[bl];
  md = mask_bits[bd];
  for (;;)
  {
    NEEDBITS((unsigned)bl)
    if ((e = huft_pool[t = tl + ((unsigned)b & ml)].e) > 16)
      do {
        if (e == 99)
          return 1;
        DUMPBITS(huft_pool[t].b)
        e -= 16;
        NEEDBITS(e)
      } while ((e = huft_pool[t = huft_pool[t].t + ((unsigned)b & mask_bits[e])].e) > 16);
    DUMPBITS(huft_pool[t].b)
    if (e == 16)
    {
      slide[w++] = (uch)huft_pool[t].n;
      if (w == WSIZE)
      {
        flush_output(w);
        w = 0;
      }
    }
    else
    {
      if (e == 15)
        break;

      NEEDBITS(e)
      n = huft_pool[t].n + ((unsigned)b & mask_bits[e]);
      DUMPBITS(e);

      NEEDBITS((unsigned)bd)
      if ((e = huft_pool[t = td + ((unsigned)b & md)].e) > 16)
        do {
          if (e == 99)
            return 1;
          DUMPBITS(huft_pool[t].b)
          e -= 16;
          NEEDBITS(e)
        } while ((e = huft_pool[t = huft_pool[t].t + ((unsigned)b & mask_bits[e])].e) > 16);
      DUMPBITS(huft_pool[t].b)
      NEEDBITS(e)
      d = w - huft_pool[t].n - ((unsigned)b & mask_bits[e]);
      DUMPBITS(e)

      if (fresh && w <= d)
        return 1;

      do {
        /* no overlapping writes to e in one expression (T1) */
        e = WSIZE - ((d &= WSIZE-1) > w ? d : w);
        n -= (e = e > n ? n : e);
        /* the byte-wise loop of DEBUG instead of memcpy (T6) */
        do {
          slide[w++] = slide[d++];
        } while (--e);
        if (w == WSIZE)
        {
          flush_output(w);
          w = 0;
        }
      } while (n);
    }
  }

  wp = w;
  bb = b;
  bk = k;

  return 0;
}

static int inflate_stored (void)
{
  unsigned n;
  unsigned w;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  n = k & 7;
  DUMPBITS(n);

  NEEDBITS(16)
  n = ((unsigned)b & 0xffff);
  DUMPBITS(16)
  NEEDBITS(16)
  if (n != (unsigned)((~b) & 0xffff))
    return 1;
  DUMPBITS(16)

  while (n--)
  {
    NEEDBITS(8)
    slide[w++] = (uch)b;
    if (w == WSIZE)
    {
      flush_output(w);
      w = 0;
    }
    DUMPBITS(8)
  }

  wp = w;
  bb = b;
  bk = k;
  return 0;
}

static int inflate_fixed (void)
{
  int i;
  unsigned tl;
  unsigned td;
  int bl;
  int bd;

  for (i = 0; i < 144; i++)
    ll[i] = 8;
  for (; i < 256; i++)
    ll[i] = 9;
  for (; i < 280; i++)
    ll[i] = 7;
  for (; i < 288; i++)
    ll[i] = 8;
  bl = 7;
  huft_m = bl;
  i = huft_build(0, 288, 257, cplens, cplext);
  tl = huft_t; bl = huft_m;
  if (i != 0)
    return i;

  for (i = 0; i < 30; i++)
    ll[i] = 5;
  bd = 5;
  huft_m = bd;
  i = huft_build(0, 30, 0, cpdist, cpdext);
  td = huft_t; bd = huft_m;
  if (i > 1)
  {
    huft_free(tl);
    return i;
  }

  if (inflate_codes(tl, td, bl, bd))
    return 1;

  huft_free(tl);
  huft_free(td);
  return 0;
}

static int inflate_dynamic (void)
{
  int i;
  unsigned j;
  unsigned l;
  unsigned m;
  unsigned n;
  unsigned w;
  unsigned tl;
  unsigned td;
  int bl;
  int bd;
  unsigned nb;
  unsigned nl;
  unsigned nd;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  NEEDBITS(5)
  nl = 257 + ((unsigned)b & 0x1f);
  DUMPBITS(5)
  NEEDBITS(5)
  nd = 1 + ((unsigned)b & 0x1f);
  DUMPBITS(5)
  NEEDBITS(4)
  nb = 4 + ((unsigned)b & 0xf);
  DUMPBITS(4)
  if (nl > 286 || nd > 30)
    return 1;

  for (j = 0; j < nb; j++)
  {
    NEEDBITS(3)
    ll[border[j]] = (unsigned)b & 7;
    DUMPBITS(3)
  }
  for (; j < 19; j++)
    ll[border[j]] = 0;

  bl = 7;
  huft_m = bl;
  i = huft_build(0, 19, 19, (ush *)0, (ush *)0);
  tl = huft_t; bl = huft_m;
  if (i != 0)
  {
    if (i == 1)
      huft_free(tl);
    return i;
  }

  if (tl == 0)
        return 2;

  n = nl + nd;
  m = mask_bits[bl];
  i = l = 0;
  while ((unsigned)i < n)
  {
    NEEDBITS((unsigned)bl)
    j = huft_pool[td = tl + ((unsigned)b & m)].b;
    DUMPBITS(j)
    if (huft_pool[td].e == 99)
      {
        huft_free (tl);
        return 2;
      }
    j = huft_pool[td].n;
    if (j < 16)
      ll[i++] = l = j;
    else if (j == 16)
    {
      NEEDBITS(2)
      j = 3 + ((unsigned)b & 3);
      DUMPBITS(2)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = l;
    }
    else if (j == 17)
    {
      NEEDBITS(3)
      j = 3 + ((unsigned)b & 7);
      DUMPBITS(3)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = 0;
      l = 0;
    }
    else
    {
      NEEDBITS(7)
      j = 11 + ((unsigned)b & 0x7f);
      DUMPBITS(7)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = 0;
      l = 0;
    }
  }

  huft_free(tl);

  bb = b;
  bk = k;

  bl = lbits;
  huft_m = bl;
  i = huft_build(0, nl, 257, cplens, cplext);
  tl = huft_t; bl = huft_m;
  if (i != 0)
  {
    if (i == 1) {
      huft_free(tl);
    }
    return i;
  }
  bd = dbits;
  huft_m = bd;
  i = huft_build(nl, nd, 0, cpdist, cpdext);
  td = huft_t; bd = huft_m;
  if (i != 0)
  {
    if (i == 1) {
      huft_free(td);
    }
    huft_free(tl);
    return i;
  }

  {
    int err = inflate_codes(tl, td, bl, bd) ? 1 : 0;
    huft_free(tl);
    huft_free(td);
    return err;
  }
}

/* *e of gzip's inflate_block (T3) */
static int inflate_e;

static int inflate_block (void)
{
  unsigned t;
  unsigned w;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  NEEDBITS(1)
  inflate_e = (int)b & 1;
  DUMPBITS(1)

  NEEDBITS(2)
  t = (unsigned)b & 3;
  DUMPBITS(2)

  bb = b;
  bk = k;

  if (t == 2)
    return inflate_dynamic();
  if (t == 0)
    return inflate_stored();
  if (t == 1)
    return inflate_fixed();

  return 2;
}

static int gzip_inflate (void)
{
  int r;

  wp = 0;
  bk = 0;
  bb = 0;

  fresh = true;

  do {
    huft_used = 0;   /* the pool is free (T5) */
    if ((r = inflate_block()) != 0)
      return r;
  } while (!inflate_e);

  while (bk >= 8) {
    bk -= 8;
    inptr--;
  }

  /* flush_output(wp) without the self-assignment wp = wp (T11), on which
     AutoCorres2 fails */
  fresh = false; flush_window ();

  return 0;
}

/* ===========================================================================
 * gzip.c and unzip.c
 */

static uch *hdr;   /* magic[0..9], lenbuf[0..1] = hdr[10..11], c = hdr[12] (T14) */

/* get_byte() of gzip.h as a function (T1) */
static uch get_byte (void)
{
  uch c;
  if (inptr < insize) {
    c = inbuf[inptr];
    inptr++;
  } else {
    c = (uch) fill_inbuf (0);
  }
  return c;
}

/* Discard NBYTES input bytes from the input, or up through the next
   zero byte if NBYTES == (size_t) -1.  If FLAGS say that the header CRC
   should be computed, update the CRC accordingly.  */
static void discard_input_bytes (size_t nbytes, unsigned int flags)
{
  uch c;
  while (nbytes != 0)
    {
      c = get_byte ();
      hdr[12] = c;
      if (flags & HEADER_CRC)
        updcrc (hdr + 12, 1);
      if (nbytes != (size_t) -1)
        nbytes--;
      else if (! hdr[12])
        break;
    }
}

/* get_method of gzip.c for the gzip format, without --force and --list,
   and as for gzip -dc (T8): check the magic header of the input and read
   the rest of the header.  Return the compression method, or -1 for an
   error.  */
static int get_method (void)
{
    uch flags;     /* compression flags */
    ulg stamp;     /* timestamp */
    int method;
    uch c;

    c = get_byte ();
    hdr[0] = c;
    c = get_byte ();
    hdr[1] = c;
    method = -1;                 /* unknown yet */

    if ((hdr[0] == 0x1f && hdr[1] == 0x8b)      /* GZIP_MAGIC (T15) */
        || (hdr[0] == 0x1f && hdr[1] == 0x9e)) { /* OLD_GZIP_MAGIC */

        method = get_byte();
        if (method != DEFLATED) {
            return -1;
        }
        flags  = get_byte();

        if ((flags & ENCRYPTED) != 0) {
            return -1;
        }
        if ((flags & RESERVED) != 0) {
            return -1;
        }
        c = get_byte();
        stamp  = (ulg)c;
        c = get_byte();
        stamp |= ((ulg)c) << 8;
        c = get_byte();
        stamp |= ((ulg)c) << 16;
        c = get_byte();
        stamp |= ((ulg)c) << 24;

        c = get_byte ();
        hdr[8] = c;            /* Ignore extra flags.  */
        c = get_byte ();
        hdr[9] = c;            /* Ignore OS type.  */

        if (flags & HEADER_CRC)
          {
            hdr[2] = DEFLATED;
            hdr[3] = flags;
            hdr[4] = stamp & 0xff;
            hdr[5] = (stamp >> 8) & 0xff;
            hdr[6] = (stamp >> 16) & 0xff;
            hdr[7] = stamp >> 24;
            updcrc (NULL, 0);
            updcrc (hdr, 10);
          }

        if ((flags & EXTRA_FIELD) != 0) {
            unsigned int len;
            c = get_byte ();
            hdr[10] = c;
            len = hdr[10];
            c = get_byte ();
            hdr[11] = c;
            len |= hdr[11] << 8;
            if (flags & HEADER_CRC)
              updcrc (hdr + 10, 2);
            discard_input_bytes (len, flags);
        }

        if ((flags & ORIG_NAME) != 0) {
            /* Discard the old name (gzip -dc) */
            discard_input_bytes (-1, flags);
        }

        /* Discard file comment if any */
        if ((flags & COMMENT) != 0) {
            discard_input_bytes (-1, flags);
        }

        if (flags & HEADER_CRC)
          {
            ulg r;
            unsigned int crc16;
            unsigned int header16;
            r = updcrc (hdr, 0);
            crc16 = r & 0xffff;
            c = get_byte ();
            header16 = c;
            c = get_byte ();
            header16 |= ((unsigned int) c) << 8;
            if (header16 != crc16)
              {
                return -1;
              }
          }
    }
    return method;
}

/* unzip.c for the gzip format: read the header (get_method), inflate, and
   check the trailer.  Returns OK (0); -1 if the header is not supported
   (gzip: "not in gzip format" and others); the error code of gzip_inflate
   (1, 2: invalid data; 3: out of table memory), where gzip exits; or ERROR
   (1) for a crc or length error.  */
int unzip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work)
{
  off_t orig_bytes_out;
  int i;
  uch buf[8];             /* gzip trailer */
  int err = OK;
  ulg orig_crc;
  ulg orig_len;
  ulg crc_val;            /* gzip: crc (T15) */
  off_t len;

  inbuf = work->inbuf;
  window = work->window;
  huft_pool = work->huft_pool;
  hdr = work->hdr;

  src = in;
  src_len = n;
  src_pos = 0;
  dst = out;
  dst_cap = cap;
  gz_dst_len = 0;
  gz_dst_overflow = 0;
  inptr = 0;
  insize = 0;
  outcnt = 0;
  bytes_out = 0;

  {
    int method = get_method ();   /* gzip.c (T1) */
    if (method < 0)
      return -1;
  }

  orig_bytes_out = bytes_out;

  updcrc(NULL, 0);           /* initialize crc */

  /* Decompress */
  {
    int res = gzip_inflate ();
    /* gzip exits here if res != 0: xalloc_die for 3, gzip_error otherwise */
    if (res != 0)
      return res;
  }

  /* Uncompressed data CRC and length.  */
  crc_val = getcrc ();
  len = bytes_out - orig_bytes_out;

  /* Check crc and length in the gzip trailer.  */
  for (i = 0; i < 8; i++) {
    uch c = get_byte ();   /* May cause an error if EOF.  */
    buf[i] = c;
  }
  orig_crc = LG (buf, 0);
  orig_len = LG (buf, 4);
  len &= 0xffffffff;          /* compare modulo 2^32 */

  /* Validate decompression */
  if (orig_crc != crc_val)
    err = ERROR;
  if ((off_t) orig_len != len)
    err = ERROR;

  return err;
}

