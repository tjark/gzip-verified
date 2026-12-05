/* bits.c -- output variable-length bit strings

   Copyright (C) 1999, 2009-2026 Free Software Foundation, Inc.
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
   with Isabelle/AutoCorres2: Gzip 1.15's bits.c without the statistics,
   changed as described in gzip.h, (T1) to (T17); the code marks each
   change with its number.  */

#include "tailor.h"
#include "gzip.h"

static ush bi_buf;
#define Buf_size (8 * 2*sizeof(char))
static int bi_valid;

void bi_init (void)
{
  bi_buf = 0;
  bi_valid = 0;
}

void send_bits (int value, int length)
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

unsigned bi_reverse (unsigned code, int len)
{
  register unsigned res = 0;
  do {
    res |= code & 1;
    code >>= 1;
    res <<= 1;
  } while (--len > 0);
  return res >> 1;
}

void bi_windup (void)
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
void copy_block (unsigned buf, unsigned len, int header)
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
