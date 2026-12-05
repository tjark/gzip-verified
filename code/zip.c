/* zip.c -- compress files to the gzip or pkzip format

   Copyright (C) 1997-1999, 2006-2007, 2009-2026 Free Software Foundation, Inc.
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
   with Isabelle/AutoCorres2: zip and file_read (here read_buf) of Gzip
   1.15's zip.c, changed as described in gzip.h, (T1) to (T17); the code
   marks each change with its number.  */

#include "tailor.h"
#include "gzip.h"

/* Speed options for the general purpose bit flag.  */
#define SLOW 2
#define FAST 4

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


/* read_buf = file_read: read at most size bytes into window[w..] and
   update the crc and the input size */
unsigned read_buf (unsigned w, unsigned size)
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
