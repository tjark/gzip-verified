/* gzip_all.c -- the code translated by the C parser (Gzip_C.thy)

   The C parser translates a single file, so this file includes Gzip's
   compressor and decompressor (gzip_core.c) and gnulib's CRC-32 (crc.c),
   which Gzip links together.  It is not needed to compile the code: the
   tests compile gzip_core.c and crc.c separately.

   GZ_BOTH_MATCHERS compiles both variants of longest_match, which
   unaligned_ok selects (gzip_core.c, T17).  */

#define GZ_BOTH_MATCHERS
#include "gzip_core.c"
#include "crc.c"
