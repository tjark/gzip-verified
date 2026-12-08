/* gzip (GNU zip) -- compress files with zip algorithm and 'compress' interface

   Copyright (C) 1999, 2001-2002, 2006-2007, 2009-2026 Free Software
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
   with Isabelle/AutoCorres2: the global variables of Gzip 1.15's gzip.c
   that the code uses, and get_method for the gzip format, changed as
   described in gzip.h, (T1) to (T18); the code marks each change with its
   number.  */

#include "tailor.h"
#include "gzip.h"

/* The large buffers are supplied by the caller (T9):
   inbuf[INBUFSIZ + INBUF_EXTRA], outbuf[OUTBUFSIZ + OUTBUF_EXTRA],
   d_buf[DIST_BUFSIZE], window[2 * WSIZE], prev[1 << BITS], and
   huft_pool[HUFT_POOL] in inflate.c.  */
uch *inbuf;
uch *outbuf;
ush *d_buf;
uch *window;
ush *prev;                     /* prev[0..WSIZE) and head[0..WSIZE) */

unsigned insize;  /* valid bytes in inbuf */
unsigned inptr;   /* index of next byte to be processed in inbuf */
unsigned outcnt;  /* bytes in output buffer */

off_t bytes_in;       /* number of input bytes */
off_t bytes_out;      /* number of output bytes */

int level = 6;           /* compression level */

/* gzip.c's options -1 .. -9: level = optc - '0' (T12) */
void set_level (int n)
{
  level = n;
}

int rsync = 0;             /* make rsyncable chunks */

/* gzip.c's option --rsyncable: rsync = 1 (T12) */
void set_rsync (int r)
{
  rsync = r;
}

uch *hdr;   /* magic[0..9], lenbuf[0..1] = hdr[10..11], c = hdr[12] (T14) */

/* get_byte() of gzip.h as a function (T1) */
uch get_byte (void)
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

/* try_byte() of gzip.h as a function (T1) */
int try_byte (void)
{
  int c;
  if (inptr < insize) {
    c = inbuf[inptr];
    inptr++;
  } else {
    c = fill_inbuf (1);
  }
  return c;
}

/* input_eof of gzip.c for decompression (T8): return nonzero when at end
   of file on input.  */
int input_eof (void)
{
  if (inptr == insize)
    {
      if (insize != INBUFSIZ || fill_inbuf (1) == EOF)
        return 1;

      /* Unget the char that fill_inbuf got.  */
      inptr = 0;
    }

  return 0;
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
   the rest of the header.  FIRST is nonzero for the first member (gzip:
   part_nb == 1).  Return the compression method; -1 for an error; or,
   after the first member, -2 for trailing garbage and -3 for trailing
   zero bytes, which gzip ignores with a warning.  */
int get_method (int first)
{
    uch flags;     /* compression flags */
    int imagic1;   /* like magic[1], but can represent EOF */
    ulg stamp;     /* timestamp */
    int method;
    int inbyte;
    uch c;

    c = get_byte ();
    hdr[0] = c;
    if (hdr[0]) {
        c = get_byte ();
        hdr[1] = c;
        imagic1 = 0; /* avoid lint warning */
    } else {
        imagic1 = try_byte ();
        hdr[1] = imagic1;
    }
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
    } else if (hdr[0] == 0x1f
               && (hdr[1] == 0x1e || hdr[1] == 0x9d || hdr[1] == 0xa0)) {
        /* PACK_MAGIC, LZW_MAGIC, LZH_MAGIC: gzip -d decompresses such a
           member with unpack, unlzw or unlzh, which are omitted (T8) */
        return -1;
    }
    if (method >= 0) return method;

    if (first) {
        /* gzip: "not in gzip format" */
        return -1;
    } else {
        if (hdr[0] == 0)
          {
            inbyte = imagic1;
            while (inbyte == 0)
              inbyte = try_byte ();
            if (inbyte == EOF)
              {
                /* gzip: "decompression OK, trailing zero bytes ignored" */
                return -3;
              }
          }

        /* gzip: "decompression OK, trailing garbage ignored" */
        return -2;
    }
}
