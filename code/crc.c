/* crc.c -- cyclic redundancy checks
   Copyright (C) 2005-2006, 2009-2026 Free Software Foundation, Inc.

   This file is free software: you can redistribute it and/or modify
   it under the terms of the GNU General Public License as
   published by the Free Software Foundation, either version 3 of the
   License, or (at your option) any later version.

   This file is distributed in the hope that it will be useful,
   but WITHOUT ANY WARRANTY; without even the implied warranty of
   MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
   GNU General Public License for more details.

   You should have received a copy of the GNU General Public License
   along with this program.  If not, see <https://www.gnu.org/licenses/>.  */

/* Written by Simon Josefsson.  */

/* Gnulib's lib/crc.c at commit 331c8d065a8a753de71f084f068473ccd5e4c34a,
   the gnulib submodule of Gzip 1.15, modified by Tjark Weber in December
   2026 for verification with Isabelle/AutoCorres2.

   Configuration: GL_CRC_SLICE_BY_8 (gnulib's default, which Gzip keeps),
   no GL_CRC_X86_64_PCLMUL.  On x86-64 with the gnulib module crc-x86_64,
   which Gzip uses, crc32_update_no_xor calls a PCLMUL implementation for
   at least 16 bytes when the processor supports pclmul and avx; that
   implementation is not part of this file.  On the other architectures,
   and on x86-64 processors without these instructions, Gzip runs the
   code below.  crc-sliceby8.h is the table that gnulib generates at build
   time with crc-generate-table.c (included, changed only in its licence
   notice and in the notice it prints).

   Gnulib distributes this file under the GNU Lesser General Public
   License, version 3 or later.  That licence is the GNU General Public
   License plus additional permissions, which section 7 of the GPL allows
   a distributor to remove; this file and crc-sliceby8.h are distributed
   under the GPL only.

   Changes, which preserve behaviour:
   (C1)  memcpy (&local_buf, buf, n) followed by le64toh became load_le,
         which assembles the n bytes in little-endian order: the C parser
         does not allow taking the address of a local variable.  In
         crc32_update_no_xor_slice_by_n, gnulib leaves the bytes of
         local_buf from n on uninitialised; load_le sets them to zero.
         The code only uses the n low bytes.
   (C2)  The bytes are read as unsigned char (gnulib reads them through
         memcpy, which copies them unchanged; buf[n] is only used in the
         omitted table-driven variant).
   (C3)  The C parser rejects function calls inside expressions: the
         result of crc32_update_no_xor is stored in a local before the
         final XOR.  Loop variables are declared before the loops.
   (C4)  The table-driven variant for !GL_CRC_SLICE_BY_8, the PCLMUL
         dispatch, and the includes of config.h, endian.h and string.h
         are omitted.  */

#include "crc.h"

#include "crc-sliceby8.h"

/*
 * When we calculate the CRC32 byte-by-byte we take the checksum
 * up to the previous byte, XOR it with our new byte, run CRC32
 * and then XOR against the remaining bytes from the prior checksum:
 *
 * c0 = prior checksum
 * d0,d1 = bytes 0 and 1 of our data
 * c1 = (c0 >> 8)
 * c2 = CRC32(c0 ^ d0) ^ c1
 * c3 = (c2 >> 8)
 * c4 = CRC32(c2 ^ d1) ^ c3
 *
 * The CRC32 function is "affine" which means that
 * CRC32(a ^ b) = CRC32(a) ^ CRC32(b)
 *
 * and therefore we can move some of the terms around, e.g.
 *
 * c4 = CRC32(CRC32(c0 ^ d0) ^ c1 ^ d1) ^ c3
 * c4 = CRC32(CRC32(c0 ^ d0)) ^ CRC32(c1 ^ d1) ^ c3
 *
 * Another way to look at this is
 *
 * CRC32(0x1200) ^ CRC32(0x34) = CRC32(0x1234)
 *
 * With the slice-by-8 method, we extend the table-lookup technique
 * from a single table of 0x00 to 0xFF, but also every 0x100 from
 * 0x0000 to 0xFF00, and for 0x000000 to 0xFF0000 etc.
 *
 * We can then calculate by taking 8 bytes of plaintext and then
 * looking up each one individually and XORing them together
 * at the end.
 *
 * This approach has been mentioned by multiple sources but one of
 * the common references is 10.1109/TC.2008.85 by Kounavis
 * and Berry
 */

/* memcpy (&local_buf, buf, num_bytes); le64toh (local_buf) (C1, C2) */
static uint64_t
load_le (const char *buf, size_t num_bytes)
{
  const unsigned char *p = (const unsigned char *) buf;
  uint64_t v = 0;
  size_t i;
  for (i = num_bytes; i > 0; i--)
    v = (v << 8) | p[i - 1];
  return v;
}

static uint32_t
crc32_update_no_xor_slice_by_8 (uint32_t crc, const char *buf)
{
  uint64_t local_buf;
  local_buf = load_le (buf, 8);
  local_buf = local_buf ^ crc;

  uint32_t final_crc = crc32_sliceby8_table[0][(local_buf >> 56) & 0xFF]
                       ^ crc32_sliceby8_table[1][(local_buf >> 48) & 0xFF]
                       ^ crc32_sliceby8_table[2][(local_buf >> 40) & 0xFF]
                       ^ crc32_sliceby8_table[3][(local_buf >> 32) & 0xFF]
                       ^ crc32_sliceby8_table[4][(local_buf >> 24) & 0xFF]
                       ^ crc32_sliceby8_table[5][(local_buf >> 16) & 0xFF]
                       ^ crc32_sliceby8_table[6][(local_buf >> 8) & 0xFF]
                       ^ crc32_sliceby8_table[7][local_buf & 0xFF];

  return final_crc;
}

static uint32_t
crc32_update_no_xor_slice_by_n (uint32_t crc, const char *buf,
                                size_t num_bytes)
{
  uint64_t local_buf;
  size_t i;
  local_buf = load_le (buf, num_bytes);
  local_buf = local_buf ^ crc;

  if (num_bytes >= 4)
    crc = 0;
  else
    crc = crc >> (num_bytes * 8);

  for (i = 0; i < num_bytes; i++)
    {
      size_t shift_amount = ((num_bytes - i - 1) * 8);
      crc = crc ^ crc32_sliceby8_table[i][(local_buf >> shift_amount) & 0xFF];
    }

  return crc;
}

uint32_t
crc32_update_no_xor (uint32_t crc, const char *buf, size_t len)
{
  size_t slice_alignment = (len & (-8));

  size_t n;
  for (n = 0; n < slice_alignment; n += 8)
    crc = crc32_update_no_xor_slice_by_8 (crc, buf + n);

  if (len > n)
    crc = crc32_update_no_xor_slice_by_n (crc, buf + n, len - n);

  return crc;
}

uint32_t
crc32_no_xor (const char *buf, size_t len)
{
  return crc32_update_no_xor (0L, buf, len);
}

uint32_t
crc32_update (uint32_t crc, const char *buf, size_t len)
{
  uint32_t r = crc32_update_no_xor (crc ^ 0xffffffff, buf, len);   /* (C3) */
  return r ^ 0xffffffff;
}

uint32_t
crc32 (const char *buf, size_t len)
{
  return crc32_update (0L, buf, len);
}
