/* unzip.c -- decompress files in gzip or pkzip format.

   Copyright (C) 1997-1999, 2009-2026 Free Software Foundation, Inc.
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
   with Isabelle/AutoCorres2: unzip of Gzip 1.15's unzip.c for the gzip
   format, changed as described in gzip.h, (T1) to (T18); the code marks
   each change with its number.  */

#include "tailor.h"
#include "gzip.h"

/* unzip of unzip.c for one member of the gzip format (T8): inflate, and
   check the trailer.  Returns OK (0); the error code of gzip_inflate (1, 2:
   invalid data; 3: out of table memory), where gzip exits; 4 if the input
   ends too early (gzip: "unexpected end of file"); or ERROR (1) for a crc
   or length error.  */
static int unzip_member (void)
{
  off_t orig_bytes_out;
  int i;
  uch buf[8];             /* gzip trailer */
  int err = OK;
  ulg orig_crc;
  ulg orig_len;
  ulg crc_val;            /* gzip: crc (T15) */
  off_t len;

  orig_bytes_out = bytes_out;

  updcrc(NULL, 0);           /* initialize crc */

  /* Decompress */
  {
    int res = gzip_inflate ();
    if (src_eof)                  /* T18 */
      return 4;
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
  if (src_eof)                    /* T18 */
    return 4;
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

/* Decompress the gzip file in[0..n) into out[0..cap), as gzip -dc does
   (gzip.c's treat_stdin with decompress and to_stdout, T7, T8): read the
   header of the first member (get_method), and decompress member after
   member until the input ends or only trailing garbage or zero bytes
   follow.  Returns OK (0); -1 if a header is not supported (gzip: "not in
   gzip format" and others); the error code of unzip_member; or 4 if the
   input ends too early (gzip: "unexpected end of file").  */
int unzip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work)
{
  inbuf = work->inbuf;
  window = work->window;
  huft_pool = work->huft_pool;
  hdr = work->hdr;

  src = in;
  src_len = n;
  src_pos = 0;
  src_eof = 0;
  dst = out;
  dst_cap = cap;
  gz_dst_len = 0;
  gz_dst_overflow = 0;
  inptr = 0;
  insize = 0;
  outcnt = 0;
  bytes_out = 0;

  {
    int method = get_method (1);  /* gzip.c (T1) */
    if (src_eof)                  /* gzip exits on reading past the end (T18) */
      return 4;
    if (method < 0)
      return -1;
  }

  /* Loop over the members, as gzip's treat_stdin.  */
  for (;;) {
    int res = unzip_member ();
    if (res != OK)
      return res;

    if (input_eof ())
      break;

    {
      int method = get_method (0);
      if (src_eof)                /* T18 */
        return 4;
      if (method == -1)
        return -1;
      if (method < 0)             /* trailing garbage or zero bytes */
        break;
    }
  }
  return OK;
}
