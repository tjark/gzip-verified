/* Batch driver for differential testing of the extracted Gzip code.

   Reads requests from stdin and writes responses to stdout, so that one
   process can serve many test cases.

   Request:  1 byte mode ('c' compress, 'n' compress with name and time
             stamp, 'd' decompress), 1 byte level (plus 0x80 for
             --rsyncable),
             4 bytes input length n, 4 bytes output capacity cap
             (little endian), then n bytes of input.
   Response: 4 bytes return value, 4 bytes overflow flag, 4 bytes output
             length m, then m bytes of output.

   Before each call, all work buffers are cleared, as in a freshly started
   gzip process (gzip's buffers are static and zero-initialised).
   Mode 'c' stores no file name and time stamp 0, as gzip -n.  In mode
   'n' the input starts with the time stamp (4 bytes, little endian) and
   the 0-terminated file name, followed by the data to compress.

   Built with -DGZ_BOTH_MATCHERS, as the code is verified (gzip_all.c), the
   driver contains both variants of longest_match and uses the UNALIGNED_OK
   one if the environment variable GZ_UNALIGNED_OK is set.  */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <sys/types.h>
#include <stdbool.h>
/* What gzip.h needs from tailor.h, which conflicts with the system headers */
#define near
#define _GL_ATTRIBUTE_CONST __attribute__ ((__const__))
#define _GL_ATTRIBUTE_PURE  __attribute__ ((__pure__))
#include "../../code/gzip.h"

static struct gz_work w;

/* Exit normally on SIGTERM, so that coverage data is written.  */
static void on_term (int sig) { (void) sig; exit (3); }

static void die (const char *m) { fprintf (stderr, "batch: %s\n", m); exit (2); }

static void get (void *p, size_t n)
{
  if (fread (p, 1, n, stdin) != n) { if (feof (stdin) && n) exit (0); die ("read"); }
}

static unsigned get32 (void)
{
  unsigned char b[4];
  get (b, 4);
  return b[0] | b[1] << 8 | b[2] << 16 | (unsigned) b[3] << 24;
}

static void put32 (unsigned v)
{
  unsigned char b[4] = { v & 255, v >> 8 & 255, v >> 16 & 255, v >> 24 };
  fwrite (b, 1, 4, stdout);
}

#define SZ_IN   (INBUFSIZ + INBUF_EXTRA)
#define SZ_OUT  (OUTBUFSIZ + OUTBUF_EXTRA)
#define SZ_D    (DIST_BUFSIZE * sizeof (unsigned short))
#define SZ_WIN  (2 * WSIZE)
#define SZ_PREV ((1L << BITS) * sizeof (unsigned short))
#define SZ_HUFT (HUFT_POOL * sizeof (struct huft))

static void clear (void)
{
  memset (w.inbuf, 0, SZ_IN);
  memset (w.outbuf, 0, SZ_OUT);
  memset (w.d_buf, 0, SZ_D);
  memset (w.window, 0, SZ_WIN);
  memset (w.prev, 0, SZ_PREV);
  memset (w.huft_pool, 0, SZ_HUFT);
  memset (w.hdr, 0, HDR_SIZE);
}

int main (void)
{
  unsigned char *in = NULL, *out = NULL;
  size_t in_cap = 0, out_cap = 0;
  signal (SIGTERM, on_term);
#ifdef GZ_BOTH_MATCHERS
  set_unaligned_ok (getenv ("GZ_UNALIGNED_OK") != NULL);
#endif
  w.inbuf = malloc (SZ_IN);
  w.outbuf = malloc (SZ_OUT);
  w.d_buf = malloc (SZ_D);
  w.window = malloc (SZ_WIN);
  w.prev = malloc (SZ_PREV);
  w.huft_pool = malloc (SZ_HUFT);
  w.hdr = malloc (HDR_SIZE);
  for (;;) {
    unsigned char hd[2];
    unsigned n, cap;
    int r;
    if (fread (hd, 1, 2, stdin) != 2) return 0;
    n = get32 ();
    cap = get32 ();
    if (n + 1 > in_cap) { in_cap = n + 1; in = realloc (in, in_cap); }
    if (cap + 1 > out_cap) { out_cap = cap + 1; out = realloc (out, out_cap); }
    if (!in || !out) die ("out of memory");
    get (in, n);
    clear ();
    if (hd[0] == 'c') {
      set_level (hd[1] & 0x7f);
      set_rsync (hd[1] >> 7);
      r = zip (in, n, out, cap, &w, NULL, 0);
    } else if (hd[0] == 'n') {
      unsigned long stamp;
      size_t k;
      if (n < 5) die ("short 'n' request");
      stamp = in[0] | in[1] << 8 | in[2] << 16 | (unsigned long) in[3] << 24;
      in[n] = 0;
      k = 4 + strlen ((char *) in + 4) + 1;
      if (k > n) die ("unterminated name");
      set_level (hd[1] & 0x7f);
      set_rsync (hd[1] >> 7);
      r = zip (in + k, n - k, out, cap, &w, in + 4, stamp);
    } else {
      r = unzip (in, n, out, cap, &w);
    }
    put32 ((unsigned) r);
    put32 ((unsigned) gz_dst_overflow);
    put32 ((unsigned) exit_code);   /* gzip's exit status (unzip only) */
    put32 ((unsigned) gz_dst_len);
    fwrite (out, 1, gz_dst_len <= cap ? gz_dst_len : cap, stdout);
    fflush (stdout);
  }
}
