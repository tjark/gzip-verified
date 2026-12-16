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
   gzip process (gzip's buffers are static and zero-initialised).  zip and
   unzip get work buffers of their own, as from two callers.
   Mode 'c' stores no file name and time stamp 0, as gzip -n.  In mode
   'n' the input starts with the time stamp (4 bytes, little endian) and
   the 0-terminated file name, followed by the data to compress.

   Built with -DGZ_BOTH_MATCHERS, as the code is verified (gzip_all.c), the
   driver contains both variants of longest_match and uses the UNALIGNED_OK
   one if the environment variable GZ_UNALIGNED_OK is set.

   If the environment variable GZ_DIRTY is set, the work buffers other
   than zip's window are not cleared before a call but filled with
   arbitrary bytes, as they may be when gzip processes a second file: the
   results must be the same.  (zip's window stays cleared: longest_match
   reads the old contents of the window behind the end of the input, so
   that gzip's output can depend on them.)

   The driver first decompresses a member of one byte, so that unzip runs
   before zip has set any global variable.  */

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

static struct gz_work wz, wu;   /* for zip and for unzip */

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

/* Arbitrary bytes for GZ_DIRTY, and where the next buffer starts in them */
static unsigned char *junk;
static size_t junk_at;

static void fill (void *p, size_t n)
{
  if (junk) {
    memcpy (p, junk + junk_at, n);
    junk_at = (junk_at + 4099) % SZ_IN;
  } else
    memset (p, 0, n);
}

static void clear (struct gz_work *w, int for_unzip)
{
  fill (w->inbuf, SZ_IN);
  if (for_unzip) {
    fill (w->window, SZ_WIN);
    fill (w->huft_pool, SZ_HUFT);
    fill (w->hdr, HDR_SIZE);
  } else {
    memset (w->window, 0, SZ_WIN);
    fill (w->outbuf, SZ_OUT);
    fill (w->d_buf, SZ_D);
    fill (w->prev, SZ_PREV);
  }
}

int main (void)
{
  unsigned char *in = NULL, *out = NULL;
  size_t in_cap = 0, out_cap = 0;
  signal (SIGTERM, on_term);
#ifdef GZ_BOTH_MATCHERS
  set_unaligned_ok (getenv ("GZ_UNALIGNED_OK") != NULL);
#endif
  if (getenv ("GZ_DIRTY") != NULL) {
    size_t i, n = SZ_HUFT + SZ_IN;
    unsigned long long x = 1;
    junk = malloc (n);
    if (!junk) die ("out of memory");
    for (i = 0; i < n; i++) {
      x = x * 6364136223846793005ULL + 1442695040888963407ULL;
      junk[i] = x >> 56;
    }
  }
  wz.inbuf = malloc (SZ_IN);
  wz.outbuf = malloc (SZ_OUT);
  wz.d_buf = malloc (SZ_D);
  wz.window = malloc (SZ_WIN);
  wz.prev = malloc (SZ_PREV);
  wu.inbuf = malloc (SZ_IN);       /* unzip uses only these four */
  wu.window = malloc (SZ_WIN);
  wu.huft_pool = malloc (SZ_HUFT);
  wu.hdr = malloc (HDR_SIZE);
  {
    /* gzip's output for the input "a" */
    static const unsigned char a_gz[21] = {
      0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 3, 0x4b, 4, 0, 0x43, 0xbe, 0xb7, 0xe8, 1, 0, 0, 0 };
    unsigned char a[1];
    clear (&wu, 1);
    if (unzip (a_gz, sizeof a_gz, a, 1, &wu) != 0 || gz_dst_len != 1 || a[0] != 'a')
      die ("unzip fails on the first call");
  }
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
    clear (hd[0] == 'c' || hd[0] == 'n' ? &wz : &wu, hd[0] != 'c' && hd[0] != 'n');
    if (hd[0] == 'c') {
      set_level (hd[1] & 0x7f);
      set_rsync (hd[1] >> 7);
      r = zip (in, n, out, cap, &wz, NULL, 0);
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
      r = zip (in + k, n - k, out, cap, &wz, in + 4, stamp);
    } else {
      r = unzip (in, n, out, cap, &wu);
    }
    put32 ((unsigned) r);
    put32 ((unsigned) gz_dst_overflow);
    put32 ((unsigned) exit_code);   /* gzip's exit status (unzip only) */
    put32 ((unsigned) gz_dst_len);
    fwrite (out, 1, gz_dst_len <= cap ? gz_dst_len : cap, stdout);
    fflush (stdout);
  }
}
