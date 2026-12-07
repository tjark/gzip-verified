/* util.c -- utility functions for gzip support

   Copyright (C) 1997-1999, 2001-2002, 2006, 2009-2026 Free Software
   Foundation, Inc.
   Copyright (C) 1992-1993 Jean-loup Gailly
   Copyright (C) 2026 Tjark Weber.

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

   Modified by Tjark Weber in November and December 2026 for verification
   with Isabelle/AutoCorres2: the CRC and the buffer handling of Gzip
   1.15's util.c, with in-memory input and output, changed as described in
   gzip.h, (T1) to (T18); the code marks each change with its number.  */

#include "tailor.h"
#include "gzip.h"

/* In-memory replacement of the file I/O of util.c and zip.c (T7) */

const uch *src;
ulg src_len;
ulg src_pos;
int src_eof;
uch *dst;
ulg dst_cap;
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

/* crc32_update of gnulib's crc.h (T14) */

static ulg crc = 0L;         /* crc on uncompressed file data */

/* Run a set of bytes through the crc shift register.  If s is a NULL
   pointer, then initialize the crc shift register contents instead.
   Return the current crc in either case.  */
ulg updcrc (uch const *s, unsigned n)
{
    crc = (s == NULL ? 0 : crc32_update (crc, (const char *) s, n));
    return crc;
}

/* Return a current CRC value.  */
ulg getcrc (void)
{
  return crc;
}

int fill_inbuf (int eof_ok)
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
    /* gzip: read_error, "unexpected end of file", and exit (T18) */
    src_eof = 1;
    inbuf[0] = 0;
    insize = 1;
  }
  inptr = 1;
  return inbuf[0];
}

void flush_outbuf (void)
{
  unsigned i;
  if (outcnt == 0)
    return;
  for (i = 0; i < outcnt; i++)
    write_dst (outbuf[i]);
  outcnt = 0;
}

void flush_window (void)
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

void gzip_error (void)
{
  for (;;)
    ;
}
