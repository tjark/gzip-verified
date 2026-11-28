/* gzip_core.h -- in-memory interface to the DEFLATE compressor (levels 1-9)
   and decompressor of GNU Gzip, as extracted in gzip_core.c.

   Copyright (C) 1997-1999, 2001, 2006-2007, 2009-2026 Free Software
   Foundation, Inc.
   Copyright (C) 1992-1993 Jean-loup Gailly.
   Copyright (C) 2026 Tjark Weber.

   Modified by Tjark Weber in November 2026: buffer sizes and struct huft
   from Gzip 1.15's gzip.h, lzw.h and inflate.c, together with the
   in-memory interface of gzip_core.c (see its header).

   This program is free software; you can redistribute it and/or modify
   it under the terms of the GNU General Public License as published by
   the Free Software Foundation; either version 3, or (at your option)
   any later version.

   This program is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program.  If not, see <https://www.gnu.org/licenses/>.  */

#ifndef GZIP_CORE_H
#define GZIP_CORE_H

#define INBUFSIZ     0x8000
#define INBUF_EXTRA  64
#define OUTBUFSIZ    0x8000
#define OUTBUF_EXTRA 2048
#define DIST_BUFSIZE 0x8000
#define BITS 16
#define WSIZE 0x8000
#define HUFT_POOL 0x4000

/* Huffman decoding table entry of inflate.c */
struct huft {
  unsigned char e;    /* number of extra bits or operation */
  unsigned char b;    /* number of bits in this code or subcode */
  unsigned short n;   /* literal, length base, or distance base */
  unsigned short t;   /* index of next level of table in huft_pool */
};

/* Work space: inbuf[INBUFSIZ + INBUF_EXTRA], outbuf[OUTBUFSIZ +
   OUTBUF_EXTRA], d_buf[DIST_BUFSIZE], window[2 * WSIZE], prev[1 << BITS],
   huft_pool[HUFT_POOL]; gz_inflate uses only inbuf, window, huft_pool.  */
struct gz_work {
  unsigned char *inbuf;
  unsigned char *outbuf;
  unsigned short *d_buf;
  unsigned char *window;
  unsigned short *prev;
  struct huft *huft_pool;
};

/* Compression level 1..9 of zip, as gzip's option -1 .. -9 (default 6).
   Other levels are an error (gzip_error, which does not return).  */
extern int level;
void set_level (int n);

/* Compress in[0..n) into a raw DEFLATE stream (RFC 1951) at out[0..cap),
   exactly as "gzip -LEVEL --no-rsyncable" produces it between the gzip
   header and trailer, for LEVEL = level.  Returns 0 (OK).  The compressed
   length is left in gz_dst_len; gz_dst_overflow is set if the output did
   not fit into cap bytes.  */
int zip (const unsigned char *in, unsigned long n,
         unsigned char *out, unsigned long cap, struct gz_work *work);

/* Decompress the raw DEFLATE stream in[0..n) into out[0..cap).  Returns 0
   on success, otherwise the error code of gzip_inflate (1, 2: invalid
   data; 3: out of table memory), where gzip would exit.  The decompressed
   length is left in gz_dst_len.  */
int unzip (const unsigned char *in, unsigned long n,
           unsigned char *out, unsigned long cap, struct gz_work *work);

extern unsigned long gz_dst_len;
extern int gz_dst_overflow;

#endif
