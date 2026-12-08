/* Test harness for the extracted Gzip code (not part of the verification).
   harness c IN OUT [LEVEL [NAME [STAMP]]]
                             compress IN into the gzip file OUT (LEVEL 1..9,
                             default 1, followed by r for --rsyncable; file
                             name NAME, "-" or none for no name; time stamp
                             STAMP, default 0)
   harness d IN OUT          decompress the gzip file IN into OUT
   harness r IN [LEVEL]      round trip IN, exit status 0 iff identical  */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <stdbool.h>
/* What gzip.h needs from tailor.h, which conflicts with the system headers */
#define near
#define _GL_ATTRIBUTE_CONST __attribute__ ((__const__))
#define _GL_ATTRIBUTE_PURE  __attribute__ ((__pure__))
#include "../code/gzip.h"

static struct gz_work w;

static void do_zip (const char *lev, unsigned char *in, unsigned long n,
                     unsigned char *out, unsigned long cap,
                     const char *name, const char *stamp)
{
  set_level (lev ? atoi (lev) : 1);
  set_rsync (lev && strchr (lev, 'r') != NULL);
  zip (in, n, out, cap, &w,
       name && strcmp (name, "-") ? (const unsigned char *) name : NULL,
       stamp ? strtoul (stamp, NULL, 10) : 0);
}
static void alloc_work (void)
{
  w.inbuf = malloc (INBUFSIZ + INBUF_EXTRA);
  w.outbuf = malloc (OUTBUFSIZ + OUTBUF_EXTRA);
  w.d_buf = malloc (DIST_BUFSIZE * sizeof (unsigned short));
  w.window = malloc (2 * WSIZE);
  w.prev = malloc ((1L << BITS) * sizeof (unsigned short));
  w.huft_pool = malloc (HUFT_POOL * sizeof (struct huft));
  w.hdr = malloc (HDR_SIZE);
}

static unsigned char *slurp (const char *name, unsigned long *n)
{
  FILE *f = fopen (name, "rb");
  unsigned char *buf;
  long len;
  if (!f) { perror (name); exit (2); }
  fseek (f, 0, SEEK_END);
  len = ftell (f);
  fseek (f, 0, SEEK_SET);
  buf = malloc (len + 1);
  if (fread (buf, 1, len, f) != (size_t) len) { perror (name); exit (2); }
  fclose (f);
  *n = len;
  return buf;
}

static void spit (const char *name, const unsigned char *buf, unsigned long n)
{
  FILE *f = fopen (name, "wb");
  if (!f || fwrite (buf, 1, n, f) != n) { perror (name); exit (2); }
  fclose (f);
}

int main (int argc, char **argv)
{
  unsigned long n, cap;
  unsigned char *in, *out, *back;
  if (argc < 3) return 2;
  alloc_work ();
  in = slurp (argv[2], &n);
  cap = 2 * n + 4096;
  out = malloc (cap);
  if (argv[1][0] == 'c') {
    do_zip (argc > 4 ? argv[4] : NULL, in, n, out, cap,
             argc > 5 ? argv[5] : NULL, argc > 6 ? argv[6] : NULL);
    if (gz_dst_overflow) return 3;
    spit (argv[3], out, gz_dst_len);
  } else if (argv[1][0] == 'd') {
    cap = 2000 * n + 1024;
    out = realloc (out, cap);
    int r = unzip (in, n, out, cap, &w);
    if (r || gz_dst_overflow) { fprintf (stderr, "inflate error %d\n", r); return 3; }
    spit (argv[3], out, gz_dst_len);
  } else {
    unsigned long m;
    do_zip (argc > 3 ? argv[3] : NULL, in, n, out, cap, NULL, NULL);
    if (gz_dst_overflow) return 3;
    m = gz_dst_len;
    back = malloc (n + 1);
    int r = unzip (out, m, back, n + 1, &w);
    if (r || gz_dst_overflow || gz_dst_len != n || memcmp (in, back, n)) {
      fprintf (stderr, "round trip failed: r=%d len=%lu/%lu\n", r, gz_dst_len, n);
      return 1;
    }
  }
  return 0;
}
