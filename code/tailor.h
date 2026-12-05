/* tailor.h -- target dependent definitions

   Copyright (C) 1997-1999, 2002, 2006, 2009-2026 Free Software Foundation,
   Inc.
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
   with Isabelle/AutoCorres2: the definitions of Gzip 1.15's tailor.h for
   Unix that the code uses, and the declarations of the system headers that
   the code uses (T16).  */

#ifndef TAILOR_H
#define TAILOR_H

/* Declarations of the system headers that the code uses (T16) */

#include "gnulib/crc.h"       /* uint32_t and size_t */

typedef long long      off_t;  /* sys/types.h */

#define NULL ((void *) 0)      /* stddef.h */

#define bool  _Bool            /* stdbool.h */
#define true  1
#define false 0

#define EOF (-1)               /* stdio.h */

#define OS_CODE  0x03    /* Unix */

#define near            /* not MSDOS */

#if defined __riscv_misaligned_fast && !defined UNALIGNED_OK
#  define UNALIGNED_OK
#endif

#endif
