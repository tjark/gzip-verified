/* gzip_all.c -- the code translated by the C parser (Gzip_C.thy)

   The C parser translates a single file, so this file includes the
   extracted Gzip modules and gnulib's CRC-32 (gnulib/crc.c), which Gzip
   links together.  It is not needed to compile the code: the tests compile
   the .c files separately, as Gzip's build does.

   GZ_BOTH_MATCHERS compiles both variants of longest_match, which
   unaligned_ok selects (deflate.c, T17).  */

#define GZ_BOTH_MATCHERS
#include "util.c"
#include "bits.c"
#include "trees.c"
#include "deflate.c"
#include "zip.c"
#include "inflate.c"
#include "gzip.c"
#include "unzip.c"
#include "gnulib/crc.c"
