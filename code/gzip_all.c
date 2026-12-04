/* gzip_all.c -- the code translated by the C parser (Gzip_C.thy)

   The C parser translates a single file, so this file includes Gzip's
   compressor and decompressor (gzip_core.c) and gnulib's CRC-32 (crc.c),
   which Gzip links together.  It is not needed to compile the code: the
   tests compile gzip_core.c and crc.c separately.  */

#include "gzip_core.c"
#include "crc.c"
