/* crc.h -- cyclic redundancy checks
   Copyright (C) 2005, 2009-2026 Free Software Foundation, Inc.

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

/* Gnulib's lib/crc.h at commit 331c8d065a8a753de71f084f068473ccd5e4c34a,
   the gnulib submodule of Gzip 1.15, modified by Tjark Weber in December
   2026 for verification with Isabelle/AutoCorres2 (see crc.c): the
   includes of stddef.h and stdint.h are replaced by typedefs of the same
   widths as on the architectures of the extracted Gzip code (see gzip.h).
   (On 32-bit ARM, stddef.h defines size_t as unsigned int, which has the
   width of unsigned long there.)  config.h, which defines
   _GL_CONFIG_H_INCLUDED and _GL_ATTRIBUTE_PURE, is replaced by tailor.h
   and by the definitions at the start of crc.c.

   Gnulib distributes this file under the GNU Lesser General Public
   License, version 3 or later.  That licence is the GNU General Public
   License plus additional permissions, which section 7 of the GPL allows
   a distributor to remove; this modified version is distributed under the
   GPL only.  */

#ifndef CRC_H
#define CRC_H 1

/* This file uses _GL_ATTRIBUTE_PURE.  */
#if !_GL_CONFIG_H_INCLUDED
 #error "Please include config.h first."
#endif

typedef unsigned int       uint32_t;   /* stdint.h */
typedef unsigned long long uint64_t;   /* stdint.h */
typedef unsigned long      size_t;     /* stddef.h */

#ifdef __cplusplus
extern "C" {
#endif


/* Compute CRC-32 value of LEN bytes long BUF, and return it. */
extern uint32_t crc32 (const char *buf, size_t len) _GL_ATTRIBUTE_PURE;

/* Incrementally update CRC-32 value CRC using LEN bytes long BUF.  In
   the first call, use 0 as the value for CRC.  Return the updated
   CRC-32 value.  */
extern uint32_t crc32_update (uint32_t crc, const char *buf, size_t len)
  _GL_ATTRIBUTE_PURE;

/* Compute modified-CRC-32 value of LEN bytes long BUF, and return it.
   The "modification" is to avoid the initial and final XOR operation.
   Due to historic implementation errors, this variant is sometimes
   used (i.e., in RFC 3961). */
extern uint32_t crc32_no_xor (const char *buf, size_t len)
  _GL_ATTRIBUTE_PURE;

/* Incrementally update modified-CRC-32 value CRC using LEN bytes long
   BUF.  In the first call, use 0 as the value for CRC.  Return the
   updated modified-CRC-32 value.  The "modification" is to avoid the
   initial and final XOR operation.  Due to historic implementation
   errors, this variant is sometimes used (i.e., in RFC 3961).  */
extern uint32_t
crc32_update_no_xor (uint32_t crc, const char *buf, size_t len)
  _GL_ATTRIBUTE_PURE;


#ifdef __cplusplus
}
#endif

#endif /* CRC_H */
