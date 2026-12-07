/* Inflate deflated data

   Copyright (C) 1997-1999, 2002, 2006, 2009-2026 Free Software Foundation,
   Inc.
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
   with Isabelle/AutoCorres2: Gzip 1.15's inflate.c, changed as described
   in gzip.h, (T1) to (T18); the code marks each change with its number.  */

#include "tailor.h"
#include "gzip.h"

/* struct huft (without the union v, T4) is defined in gzip.h */

static int huft_free (unsigned t);

static bool fresh;

#define slide window
#define wp outcnt
#define flush_output(w) { fresh = false; wp = (w); flush_window (); }

static unsigned border[] = {
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15};
static ush cplens[] = {
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 0, 0};
static ush cplext[] = {
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
        3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 99, 99};
static ush cpdist[] = {
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
        257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
        8193, 12289, 16385, 24577};
static ush cpdext[] = {
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
        7, 7, 8, 8, 9, 9, 10, 10, 11, 11,
        12, 12, 13, 13};

static ulg bb;
static unsigned bk;

static ush mask_bits[] = {
    0x0000,
    0x0001, 0x0003, 0x0007, 0x000f, 0x001f, 0x003f, 0x007f, 0x00ff,
    0x01ff, 0x03ff, 0x07ff, 0x0fff, 0x1fff, 0x3fff, 0x7fff, 0xffff
};

/* GETBYTE and NEXTBYTE are expanded into NEEDBITS as statements (T1) */
#define NEEDBITS(n) {while(k<(n)){ \
    if (inptr < insize) { b|=((ulg)(uch)inbuf[inptr])<<k; inptr++; } \
    else { wp = w; b|=((ulg)(uch)fill_inbuf(0))<<k; } \
    k+=8;}}
#define DUMPBITS(n) {b>>=(n);k-=(n);}

static int lbits = 9;
static int dbits = 6;

#define BMAX 16
#define N_MAX 288

/* malloc replacement (T5) */
struct huft *huft_pool;
static unsigned huft_used;

static unsigned huft_alloc (unsigned size)
{
  unsigned q;
  if (size > HUFT_POOL - 1 - huft_used)
    return 0;
  q = 1 + huft_used;
  huft_used += size;
  return q;
}

/* code lengths: l[] of inflate_fixed and ll[] of inflate_dynamic (T3) */
static unsigned ll[286+30];

/* output parameters *t and *m of huft_build (T3) */
static unsigned huft_t;
static int huft_m;

/* parameters and locals of huft_build shared with its helpers huft_sort,
   huft_tables and huft_entry (T3, T10) */
static unsigned hb_n;   /* n: number of codes */
static unsigned hb_s;   /* s: number of simple-valued codes (0..s-1) */
static ush *hb_d;       /* d: list of base values for non-simple codes */
static ush *hb_e;       /* e: list of extra bits for non-simple codes */
static unsigned hb_t;   /* t: link field *t points to (0: huft_t) */
static unsigned hb_c[BMAX+1];   /* c: bit length count table */
static int hb_g;        /* g: maximum code length */
static int hb_h;        /* h: table level */
static unsigned hb_i;   /* i: counter, current code */
static int hb_k;        /* k: number of bits in current code */
static int hb_l;        /* l: bits per table (returned in m) */
static unsigned hb_p;   /* p: pointer into v[] (an index) */
static unsigned hb_q;   /* q: points to current table (an index) */
static unsigned hb_u[BMAX];     /* u: table stack */
static unsigned hb_v[N_MAX];    /* v: values in order of bit length */
static int hb_w;        /* w: bits before this table == (l * h) */
static unsigned hb_x[BMAX+1];   /* x: bit offsets, then code stack */
static unsigned hb_z;   /* z: number of entries in current table */

/* Make a table of values in order of bit lengths, from the lengths
   ll[b..b+n) (T10); i is the maximum code length g */
static void huft_sort (unsigned b, unsigned n, unsigned i)
{
  register unsigned j;
  register unsigned p;
  unsigned xp;

  /* Generate starting offsets into the value table for each length */
  hb_x[1] = j = 0;
  p = 1;  xp = 2;
  while (--i) {
    hb_x[xp++] = (j += hb_c[p++]);
  }

  /* Make a table of values in order of bit lengths */
  p = b;  i = 0;
  do {
    if ((j = ll[p++]) != 0) {
      hb_v[hb_x[j]] = i;
      hb_x[j]++;
    }
  } while (++i < n);
}

/* Make tables up to the required level for a code of length k, where
   a codes of this length remain (T10) */
static int huft_tables (unsigned a)
{
  unsigned f;
  register unsigned j;
  struct huft r;
  unsigned xp;

  while (hb_k > hb_w + hb_l)
  {
    hb_h++;
    hb_w += hb_l;

    /* compute minimum size table less than or equal to l bits */
    hb_z = hb_g - hb_w;
    hb_z = hb_z > (unsigned)hb_l ? hb_l : hb_z;
    if ((f = 1 << (j = hb_k - hb_w)) > a + 1)
    {
      f -= a + 1;
      xp = hb_k;
      if (j < hb_z)
        while (++j < hb_z)
        {
          if ((f <<= 1) <= hb_c[++xp])
            break;
          f -= hb_c[xp];
        }
    }
    hb_z = 1 << j;

    /* allocate and link in new table */
    hb_q = huft_alloc (hb_z + 1);
    if (hb_q == 0)
    {
      if (hb_h)
        huft_free(hb_u[0]);
      return 3;
    }
    if (hb_t == 0)
      huft_t = hb_q + 1;
    else
      huft_pool[hb_t].t = hb_q + 1;
    hb_t = hb_q;
    huft_pool[hb_t].t = 0;
    hb_q++;
    hb_u[hb_h] = hb_q;

    /* connect to last table, if there is one */
    if (hb_h)
    {
      hb_x[hb_h] = hb_i;
      r.b = (uch)hb_l;
      r.e = (uch)(16 + j);
      r.t = hb_q;
      j = hb_i >> (hb_w - hb_l);
      huft_pool[hb_u[hb_h-1] + j] = r;
    }
  }
  return 0;
}

/* Enter the code i of length k (T10) */
static void huft_entry (void)
{
  unsigned f;
  register unsigned j;
  struct huft r;

  /* set up table entry in r */
  r.b = (uch)(hb_k - hb_w);
  if (hb_p >= hb_n)
    r.e = 99;
  else if (hb_v[hb_p] < hb_s)
  {
    r.e = (uch)(hb_v[hb_p] < 256 ? 16 : 15);
    r.n = (ush)(hb_v[hb_p]);
    hb_p++;
  }
  else
  {
    r.e = (uch)hb_e[hb_v[hb_p] - hb_s];
    r.n = hb_d[hb_v[hb_p] - hb_s];
    hb_p++;
  }

  /* fill code-like entries with r */
  f = 1 << (hb_k - hb_w);
  for (j = hb_i >> hb_w; j < hb_z; j += f)
    huft_pool[hb_q + j] = r;

  /* backwards increment the k-bit code i */
  for (j = 1 << (hb_k - 1); hb_i & j; j >>= 1)
    hb_i ^= j;
  hb_i ^= j;

  /* backup over finished tables */
  while ((hb_i & ((1 << hb_w) - 1)) != hb_x[hb_h])
  {
    hb_h--;
    hb_w -= hb_l;
  }
}

/* b: offset of the code lengths in ll (T2, T3) */
static int huft_build (unsigned b, unsigned n, unsigned s, ush *d, ush *e)
{
  unsigned a;
  register unsigned i;
  register unsigned j;
  register unsigned p;
  register unsigned q;
  int y;
  int r;

  hb_n = n; hb_s = s; hb_d = d; hb_e = e; hb_t = 0;

  /* Generate counts for each bit length */
  for (i = 0; i <= BMAX; i++) hb_c[i] = 0;   /* memzero (T6) */
  p = b;  i = n;
  do {
    hb_c[ll[p]]++;
    p++;
  } while (--i);
  if (hb_c[0] == n)
  {
    q = huft_alloc (3);
    if (q == 0)
      return 3;
    huft_pool[q].t = 0;
    huft_pool[q + 1].e = 99;
    huft_pool[q + 1].b = 1;
    huft_pool[q + 2].e = 99;
    huft_pool[q + 2].b = 1;
    huft_t = q + 1;
    huft_m = 1;
    return 0;
  }

  /* Find minimum and maximum length, bound *m by those */
  hb_l = huft_m;
  for (j = 1; j <= BMAX; j++)
    if (hb_c[j])
      break;
  hb_k = j;
  if ((unsigned)hb_l < j)
    hb_l = j;
  for (i = BMAX; i; i--)
    if (hb_c[i])
      break;
  hb_g = i;
  if ((unsigned)hb_l > i)
    hb_l = i;
  huft_m = hb_l;

  /* Adjust last length count to fill out codes, if needed */
  for (y = 1 << j; j < i; j++) {
    if ((y -= hb_c[j]) < 0)
      return 2;
    y <<= 1;
  }
  if ((y -= hb_c[i]) < 0)
    return 2;
  hb_c[i] += y;

  huft_sort (b, n, i);
  hb_n = hb_x[hb_g];

  /* Generate the Huffman codes and for each, make the table entries */
  hb_x[0] = 0; hb_i = 0;
  hb_p = 0;
  hb_h = -1;
  hb_w = -hb_l;
  hb_u[0] = 0;
  hb_q = 0;
  hb_z = 0;

  for (; hb_k <= hb_g; hb_k++)
  {
    a = hb_c[hb_k];
    while (a--)
    {
      if ((r = huft_tables (a)) != 0)
        return r;
      huft_entry ();
    }
  }

  /* Return true (1) if we were given an incomplete table */
  return y != 0 && hb_g != 1;
}

/* free is a no-op on the pool (T5) */
static int huft_free (unsigned t)
{
  return 0;
}

static int inflate_codes (unsigned tl, unsigned td, int bl, int bd)
{
  register unsigned e;
  unsigned n, d;
  unsigned w;
  unsigned t;
  unsigned ml, md;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  ml = mask_bits[bl];
  md = mask_bits[bd];
  for (;;)
  {
    if (src_eof)       /* gzip has exited on reading past the end (T18) */
      return 1;
    NEEDBITS((unsigned)bl)
    if ((e = huft_pool[t = tl + ((unsigned)b & ml)].e) > 16)
      do {
        if (e == 99)
          return 1;
        DUMPBITS(huft_pool[t].b)
        e -= 16;
        NEEDBITS(e)
      } while ((e = huft_pool[t = huft_pool[t].t + ((unsigned)b & mask_bits[e])].e) > 16);
    DUMPBITS(huft_pool[t].b)
    if (e == 16)
    {
      slide[w++] = (uch)huft_pool[t].n;
      if (w == WSIZE)
      {
        flush_output(w);
        w = 0;
      }
    }
    else
    {
      if (e == 15)
        break;

      NEEDBITS(e)
      n = huft_pool[t].n + ((unsigned)b & mask_bits[e]);
      DUMPBITS(e);

      NEEDBITS((unsigned)bd)
      if ((e = huft_pool[t = td + ((unsigned)b & md)].e) > 16)
        do {
          if (e == 99)
            return 1;
          DUMPBITS(huft_pool[t].b)
          e -= 16;
          NEEDBITS(e)
        } while ((e = huft_pool[t = huft_pool[t].t + ((unsigned)b & mask_bits[e])].e) > 16);
      DUMPBITS(huft_pool[t].b)
      NEEDBITS(e)
      d = w - huft_pool[t].n - ((unsigned)b & mask_bits[e]);
      DUMPBITS(e)

      if (fresh && w <= d)
        return 1;

      do {
        /* no overlapping writes to e in one expression (T1) */
        e = WSIZE - ((d &= WSIZE-1) > w ? d : w);
        n -= (e = e > n ? n : e);
        /* the byte-wise loop of DEBUG instead of memcpy (T6) */
        do {
          slide[w++] = slide[d++];
        } while (--e);
        if (w == WSIZE)
        {
          flush_output(w);
          w = 0;
        }
      } while (n);
    }
  }

  wp = w;
  bb = b;
  bk = k;

  return 0;
}

static int inflate_stored (void)
{
  unsigned n;
  unsigned w;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  n = k & 7;
  DUMPBITS(n);

  NEEDBITS(16)
  n = ((unsigned)b & 0xffff);
  DUMPBITS(16)
  NEEDBITS(16)
  if (n != (unsigned)((~b) & 0xffff))
    return 1;
  DUMPBITS(16)

  while (n--)
  {
    NEEDBITS(8)
    slide[w++] = (uch)b;
    if (w == WSIZE)
    {
      flush_output(w);
      w = 0;
    }
    DUMPBITS(8)
  }

  wp = w;
  bb = b;
  bk = k;
  return 0;
}

static int inflate_fixed (void)
{
  int i;
  unsigned tl;
  unsigned td;
  int bl;
  int bd;

  for (i = 0; i < 144; i++)
    ll[i] = 8;
  for (; i < 256; i++)
    ll[i] = 9;
  for (; i < 280; i++)
    ll[i] = 7;
  for (; i < 288; i++)
    ll[i] = 8;
  bl = 7;
  huft_m = bl;
  i = huft_build(0, 288, 257, cplens, cplext);
  tl = huft_t; bl = huft_m;
  if (i != 0)
    return i;

  for (i = 0; i < 30; i++)
    ll[i] = 5;
  bd = 5;
  huft_m = bd;
  i = huft_build(0, 30, 0, cpdist, cpdext);
  td = huft_t; bd = huft_m;
  if (i > 1)
  {
    huft_free(tl);
    return i;
  }

  if (inflate_codes(tl, td, bl, bd))
    return 1;

  huft_free(tl);
  huft_free(td);
  return 0;
}

static int inflate_dynamic (void)
{
  int i;
  unsigned j;
  unsigned l;
  unsigned m;
  unsigned n;
  unsigned w;
  unsigned tl;
  unsigned td;
  int bl;
  int bd;
  unsigned nb;
  unsigned nl;
  unsigned nd;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  NEEDBITS(5)
  nl = 257 + ((unsigned)b & 0x1f);
  DUMPBITS(5)
  NEEDBITS(5)
  nd = 1 + ((unsigned)b & 0x1f);
  DUMPBITS(5)
  NEEDBITS(4)
  nb = 4 + ((unsigned)b & 0xf);
  DUMPBITS(4)
  if (nl > 286 || nd > 30)
    return 1;

  for (j = 0; j < nb; j++)
  {
    NEEDBITS(3)
    ll[border[j]] = (unsigned)b & 7;
    DUMPBITS(3)
  }
  for (; j < 19; j++)
    ll[border[j]] = 0;

  bl = 7;
  huft_m = bl;
  i = huft_build(0, 19, 19, (ush *)0, (ush *)0);
  tl = huft_t; bl = huft_m;
  if (i != 0)
  {
    if (i == 1)
      huft_free(tl);
    return i;
  }

  if (tl == 0)
        return 2;

  n = nl + nd;
  m = mask_bits[bl];
  i = l = 0;
  while ((unsigned)i < n)
  {
    NEEDBITS((unsigned)bl)
    j = huft_pool[td = tl + ((unsigned)b & m)].b;
    DUMPBITS(j)
    if (huft_pool[td].e == 99)
      {
        huft_free (tl);
        return 2;
      }
    j = huft_pool[td].n;
    if (j < 16)
      ll[i++] = l = j;
    else if (j == 16)
    {
      NEEDBITS(2)
      j = 3 + ((unsigned)b & 3);
      DUMPBITS(2)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = l;
    }
    else if (j == 17)
    {
      NEEDBITS(3)
      j = 3 + ((unsigned)b & 7);
      DUMPBITS(3)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = 0;
      l = 0;
    }
    else
    {
      NEEDBITS(7)
      j = 11 + ((unsigned)b & 0x7f);
      DUMPBITS(7)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = 0;
      l = 0;
    }
  }

  huft_free(tl);

  bb = b;
  bk = k;

  bl = lbits;
  huft_m = bl;
  i = huft_build(0, nl, 257, cplens, cplext);
  tl = huft_t; bl = huft_m;
  if (i != 0)
  {
    if (i == 1) {
      huft_free(tl);
    }
    return i;
  }
  bd = dbits;
  huft_m = bd;
  i = huft_build(nl, nd, 0, cpdist, cpdext);
  td = huft_t; bd = huft_m;
  if (i != 0)
  {
    if (i == 1) {
      huft_free(td);
    }
    huft_free(tl);
    return i;
  }

  {
    int err = inflate_codes(tl, td, bl, bd) ? 1 : 0;
    huft_free(tl);
    huft_free(td);
    return err;
  }
}

/* *e of gzip's inflate_block (T3) */
static int inflate_e;

static int inflate_block (void)
{
  unsigned t;
  unsigned w;
  register ulg b;
  register unsigned k;

  b = bb;
  k = bk;
  w = wp;

  NEEDBITS(1)
  inflate_e = (int)b & 1;
  DUMPBITS(1)

  NEEDBITS(2)
  t = (unsigned)b & 3;
  DUMPBITS(2)

  bb = b;
  bk = k;

  if (t == 2)
    return inflate_dynamic();
  if (t == 0)
    return inflate_stored();
  if (t == 1)
    return inflate_fixed();

  return 2;
}

int gzip_inflate (void)
{
  int r;

  wp = 0;
  bk = 0;
  bb = 0;

  fresh = true;

  do {
    huft_used = 0;   /* the pool is free (T5) */
    if ((r = inflate_block()) != 0)
      return r;
  } while (!inflate_e && !src_eof);   /* T18 */

  while (bk >= 8) {
    bk -= 8;
    inptr--;
  }

  /* flush_output(wp) without the self-assignment wp = wp (T11), on which
     AutoCorres2 fails */
  fresh = false; flush_window ();

  return 0;
}
