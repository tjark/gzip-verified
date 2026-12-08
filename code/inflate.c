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
   in gzip.h, (T1) to (T16); the code marks each change with its number.  */

/* Not copyrighted 1992 by Mark Adler
   version c10p1, 10 January 1993 */

/* You can do whatever you like with this source file, though I would
   prefer that if you modify it and redistribute it that you include
   comments to that effect with your name and the date.  Thank you.
   [The history has been moved to the file ChangeLog.]
 */

/*
   Inflate deflated (PKZIP's method 8 compressed) data.  The compression
   method searches for as much of the current string of bytes (up to a
   length of 258) in the previous 32K bytes.  If it doesn't find any
   matches (of at least length 3), it codes the next byte.  Otherwise, it
   codes the length of the matched string and its distance backwards from
   the current position.  There is a single Huffman code that codes both
   single bytes (called "literals") and match lengths.  A second Huffman
   code codes the distance information, which follows a length code.  Each
   length or distance code actually represents a base value and a number
   of "extra" (sometimes zero) bits to get to add to the base value.  At
   the end of each deflated block is a special end-of-block (EOB) literal/
   length code.  The decoding process is basically: get a literal/length
   code; if EOB then done; if a literal, emit the decoded byte; if a
   length then get the distance and emit the referred-to bytes from the
   sliding window of previously emitted data.

   There are (currently) three kinds of inflate blocks: stored, fixed, and
   dynamic.  The compressor deals with some chunk of data at a time, and
   decides which method to use on a chunk-by-chunk basis.  A chunk might
   typically be 32K or 64K.  If the chunk is incompressible, then the
   "stored" method is used.  In this case, the bytes are simply stored as
   is, eight bits per byte, with none of the above coding.  The bytes are
   preceded by a count, since there is no longer an EOB code.

   If the data is compressible, then either the fixed or dynamic methods
   are used.  In the dynamic method, the compressed data is preceded by
   an encoding of the literal/length and distance Huffman codes that are
   to be used to decode this block.  The representation is itself Huffman
   coded, and so is preceded by a description of that code.  These code
   descriptions take up a little space, and so for small blocks, there is
   a predefined set of codes, called the fixed codes.  The fixed method is
   used if the block codes up smaller that way (usually for quite small
   chunks), otherwise the dynamic method is used.  In the latter case, the
   codes are customized to the probabilities in the current block, and so
   can code it much better than the pre-determined fixed codes.

   The Huffman codes themselves are decoded using a multi-level table
   lookup, in order to maximize the speed of decoding plus the speed of
   building the decoding tables.  See the comments below that precede the
   lbits and dbits tuning parameters.
 */


/*
   Notes beyond the 1.93a appnote.txt:

   1. Distance pointers never point before the beginning of the output
      stream.
   2. Distance pointers can point back across blocks, up to 32k away.
   3. There is an implied maximum of 7 bits for the bit length table and
      15 bits for the actual data.
   4. If only one code exists, then it is encoded using one bit.  (Zero
      would be more efficient, but perhaps a little confusing.)  If two
      codes exist, they are coded using one bit each (0 and 1).
   5. There is no way of sending zero distance codes--a dummy must be
      sent if there are none.  (History: a pre 2.0 version of PKZIP would
      store blocks with no distance codes, but this was discovered to be
      too harsh a criterion.)  Valid only for 1.93a.  2.04c does allow
      zero distance codes, which is sent as one code of zero bits in
      length.
   6. There are up to 286 literal/length codes.  Code 256 represents the
      end-of-block.  Note however that the static length tree defines
      288 codes just to fill out the Huffman codes.  Codes 286 and 287
      cannot be used though, since there is no length base or extra bits
      defined for them.  Similarly, there are up to 30 distance codes.
      However, static trees define 32 codes (all 5 bits) to fill out the
      Huffman codes, but the last two had better not show up in the data.
   7. Unzip can check dynamic Huffman blocks for complete code sets.
      The exception is that a single code would not be complete (see #4).
   8. The five bits following the block type is really the number of
      literal codes sent minus 257.
   9. Length codes 8,16,16 are interpreted as 13 length codes of 8 bits
      (1+6+6).  Therefore, to output three times the length, you output
      three codes (1+1+1), whereas to output four times the same length,
      you only need two codes (1+3).  Hmm.
  10. In the tree reconstruction algorithm, Code = Code + Increment
      only if BitLength(i) is not zero.  (Pretty obvious.)
  11. Correction: 4 Bits: # of Bit Length codes - 4     (4 - 19)
  12. Note: length code 284 can represent 227-258, but length code 285
      really is 258.  The last length deserves its own, short code
      since it gets used a lot in very redundant files.  The length
      258 is special since 258 - 3 (the min match length) is 255.
  13. The literal/length and distance code bit lengths are read as a
      single stream of lengths.  It is possible (and advantageous) for
      a repeat code (16, 17, or 18) to go across the boundary between
      the two sets of lengths.
 */

/* (T3) config.h and stdlib.h omitted */

#include "tailor.h"
#include "gzip.h"
#define slide window

/* Huffman code lookup table entry--this entry is four bytes for machines
   that have 16-bit pointers (e.g. PC's in the small or medium model).
   Valid extra bits are 0..13.  e == 15 is EOB (end of block), e == 16
   means that v is a literal, 16 < e < 32 means that v is a pointer to
   the next table, which codes e - 16 bits, and lastly e == 99 indicates
   an unused code.  If a code with e == 99 is looked up, this implies an
   error in the data. */
/* (T3) struct huft is defined in gzip.h, without the union v (T11): v.n
   is n, and v.t is t, the index of the next table in huft_pool (T9) */


/* Function prototypes */
static int huft_free (unsigned t);      /* (T9) */


/* The inflate algorithm uses a sliding 32K byte window on the uncompressed
   stream to find repeated byte strings.  This is implemented here as a
   circular buffer.  The index is updated simply by incrementing and then
   and'ing with 0x7fff (32K-1). */
/* It is left to other modules to supply the 32K area.  It is assumed
   to be usable as if it were declared "uch slide[32768];" or as just
   "uch *slide;" and then malloc'ed in the latter case.  The definition
   must be in unzip.h, included above. */
/* unsigned wp;             current position in slide */
static bool fresh;
#define wp outcnt
#define flush_output(w) { fresh = false; wp = (w); flush_window (); }  /* (T13) */

/* Tables for deflate from PKZIP's appnote.txt. */
static unsigned border[] = {    /* Order of the bit length code lengths */
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15};
static ush cplens[] = {         /* Copy lengths for literal codes 257..285 */
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 0, 0};
        /* note: see note #13 above about the 258 in this list. */
static ush cplext[] = {         /* Extra bits for literal codes 257..285 */
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
        3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 99, 99}; /* 99==invalid */
static ush cpdist[] = {         /* Copy offsets for distance codes 0..29 */
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
        257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145,
        8193, 12289, 16385, 24577};
static ush cpdext[] = {         /* Extra bits for distance codes */
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
        7, 7, 8, 8, 9, 9, 10, 10, 11, 11,
        12, 12, 13, 13};



/* Macros for gzip_inflate () bit peeking and grabbing.
   The usage is:

        NEEDBITS(j)
        x = b & mask_bits[j];
        DUMPBITS(j)

   where NEEDBITS makes sure that b has at least j bits in it, and
   DUMPBITS removes the bits from b.  The macros use the variable k
   for the number of bits in b.  Normally, b and k are register
   variables for speed, and are initialized at the beginning of a
   routine that uses these macros from a global bit buffer and count.
   The macros also use the variable w, which is a cached copy of wp.

   If we assume that EOB will be the longest code, then we will never
   ask for bits with NEEDBITS that are beyond the end of the stream.
   So, NEEDBITS should not read any more bytes than are needed to
   meet the request.  Then no bytes need to be "returned" to the buffer
   at the end of the last block.

   However, this assumption is not true for fixed blocks--the EOB code
   is 7 bits, but the other literal/length codes can be 8 or 9 bits.
   (The EOB code is shorter than other codes because fixed blocks are
   generally short.  So, while a block always has an EOB, many other
   literal/length codes have a significantly lower probability of
   showing up at all.)  However, by making the first table have a
   lookup of seven bits, the EOB code will be found in that first
   lookup, and so will not require that too many bits be pulled from
   the stream.
 */

static ulg bb;                         /* bit buffer */
static unsigned bk;                    /* bits in bit buffer */

static ush mask_bits[] = {
    0x0000,
    0x0001, 0x0003, 0x0007, 0x000f, 0x001f, 0x003f, 0x007f, 0x00ff,
    0x01ff, 0x03ff, 0x07ff, 0x0fff, 0x1fff, 0x3fff, 0x7fff, 0xffff
};

/* (T13) GETBYTE and NEXTBYTE are expanded into NEEDBITS as statements */
#define NEEDBITS(n) {while(k<(n)){ \
    if (inptr < insize) { b|=((ulg)(uch)inbuf[inptr])<<k; inptr++; } \
    else { wp = w; b|=((ulg)(uch)fill_inbuf(0))<<k; } \
    k+=8;}}
#define DUMPBITS(n) {b>>=(n);k-=(n);}


/*
   Huffman code decoding is performed using a multi-level table lookup.
   The fastest way to decode is to simply build a lookup table whose
   size is determined by the longest code.  However, the time it takes
   to build this table can also be a factor if the data being decoded
   is not very long.  The most common codes are necessarily the
   shortest codes, so those codes dominate the decoding time, and hence
   the speed.  The idea is you can have a shorter table that decodes the
   shorter, more probable codes, and then point to subsidiary tables for
   the longer codes.  The time it costs to decode the longer codes is
   then traded against the time it takes to make longer tables.

   This results of this trade are in the variables lbits and dbits
   below.  lbits is the number of bits the first level table for literal/
   length codes can decode in one step, and dbits is the same thing for
   the distance codes.  Subsequent tables are also less than or equal to
   those sizes.  These values may be adjusted either when all of the
   codes are shorter than that, in which case the longest code length in
   bits is used, or when the shortest code is *longer* than the requested
   table size, in which case the length of the shortest code in bits is
   used.

   There are two different values for the two tables, since they code a
   different number of possibilities each.  The literal/length table
   codes 286 possible values, or in a flat code, a little over eight
   bits.  The distance table codes 30 possible values, or a little less
   than five bits, flat.  The optimum values for speed end up being
   about one bit more than those, so lbits is 8+1 and dbits is 5+1.
   The optimum values may differ though from machine to machine, and
   possibly even between compilers.  Your mileage may vary.
 */


static int lbits = 9;   /* bits in base literal/length lookup table */
static int dbits = 6;   /* bits in base distance lookup table */


/* If BMAX needs to be larger than 16, then h and x[] should be ulg. */
#define BMAX 16         /* maximum bit length of any code (16 for explode) */
#define N_MAX 288       /* maximum number of codes in any set */


/* (T1) hufts omitted */

/* (T12) malloc replacement: a bump allocator over huft_pool, which the
   caller supplies (T8) and which unzip.c sets (T3).  Index 0 is the
   NULL pointer (T9).  An exhausted pool returns 0 like a failing
   malloc. */
struct huft *huft_pool;
static unsigned huft_used;

static unsigned
huft_alloc (unsigned size)
{
  unsigned q;
  if (size > HUFT_POOL - 1 - huft_used)
    return 0;
  q = 1 + huft_used;
  huft_used += size;
  return q;
}

/* (T10) code lengths: l[] of inflate_fixed and ll[] of inflate_dynamic,
   the b[] of huft_build */
static unsigned ll[286+30];

/* (T10) output parameters *t and *m of huft_build */
static unsigned huft_t;         /* result: starting table */
static int huft_m;              /* maximum lookup bits, returns actual */

/* (T16) parameters and locals of huft_build that its helpers huft_sort,
   huft_tables and huft_entry share */
static unsigned hb_n;           /* n: number of codes (assumed <= N_MAX) */
static unsigned hb_s;           /* s: number of simple-valued codes (0..s-1) */
static ush *hb_d;               /* d: list of base values for non-simple codes */
static ush *hb_e;               /* e: list of extra bits for non-simple codes */
static unsigned hb_t;           /* t: link field *t points to (0: huft_t) */
static unsigned hb_c[BMAX+1];   /* c: bit length count table */
static int hb_g;                /* g: maximum code length */
static int hb_h;                /* h: table level */
static unsigned hb_i;           /* i: counter, current code */
static int hb_k;                /* k: number of bits in current code */
static int hb_l;                /* l: bits per table (returned in m) */
static unsigned hb_p;           /* p: pointer into v[] (T9: an index) */
static unsigned hb_q;           /* q: points to current table (T9: an index) */
static unsigned hb_u[BMAX];     /* u: table stack */
static unsigned hb_v[N_MAX];    /* v: values in order of bit length */
static int hb_w;                /* w: bits before this table == (l * h) */
static unsigned hb_x[BMAX+1];   /* x: bit offsets, then code stack */
static unsigned hb_z;           /* z: number of entries in current table */


/* (T16) Part of huft_build: make a table of values in order of bit
   lengths from the code lengths ll[b..b+n); i is g, the maximum code
   length */
static void
huft_sort (unsigned b, unsigned n, unsigned i)
{
  register unsigned j;          /* counter */
  register unsigned p;          /* pointer into c[] or b[] (T9: an index) */
  unsigned xp;                  /* pointer into x (T9: an index) */

  /* Generate starting offsets into the value table for each length */
  hb_x[1] = j = 0;
  p = 1;  xp = 2;
  while (--i) {                 /* note that i == g from above */
    hb_x[xp++] = (j += hb_c[p++]);
  }


  /* Make a table of values in order of bit lengths */
  p = b;  i = 0;
  do {
    if ((j = ll[p++]) != 0) {
      hb_v[hb_x[j]] = i;        /* (T13) */
      hb_x[j]++;
    }
  } while (++i < n);
}


/* (T16) Part of huft_build: make tables up to the required level for the
   code i of length k, where a further codes of length k follow.  Return
   zero on success and three if not enough memory. */
static int
huft_tables (unsigned a)
{
  unsigned f;                   /* i repeats in table every f entries */
  register unsigned j;          /* counter */
  struct huft r;                /* table entry for structure assignment */
  unsigned xp;                  /* pointer into c (T9: an index) */

  /* make tables up to required level */
  while (hb_k > hb_w + hb_l)
  {
    hb_h++;
    hb_w += hb_l;               /* previous table always l bits */

    /* compute minimum size table less than or equal to l bits */
    hb_z = hb_g - hb_w;         /* (T13) */
    hb_z = hb_z > (unsigned)hb_l ? hb_l : hb_z;  /* upper limit on table size */
    if ((f = 1 << (j = hb_k - hb_w)) > a + 1)    /* try a k-w bit table */
    {                           /* too few codes for k-w bit table */
      f -= a + 1;               /* deduct codes from patterns left */
      xp = hb_k;
      if (j < hb_z)
        while (++j < hb_z)      /* try smaller tables up to z bits */
        {
          if ((f <<= 1) <= hb_c[++xp])
            break;              /* enough codes to use up j bits */
          f -= hb_c[xp];        /* else deduct codes from patterns */
        }
    }
    hb_z = 1 << j;              /* table entries for j-bit table */

    /* allocate and link in new table (T12) */
    hb_q = huft_alloc (hb_z + 1);
    if (hb_q == 0)
    {
      if (hb_h)
        huft_free(hb_u[0]);
      return 3;                 /* not enough memory */
    }
    /* (T1) hufts omitted */
    if (hb_t == 0)              /* link to list for huft_free() (T10) */
      huft_t = hb_q + 1;
    else
      huft_pool[hb_t].t = hb_q + 1;
    hb_t = hb_q;                /* (T9, T13) */
    huft_pool[hb_t].t = 0;
    hb_q++;                     /* table starts after link (T13) */
    hb_u[hb_h] = hb_q;

    /* connect to last table, if there is one */
    if (hb_h)
    {
      hb_x[hb_h] = hb_i;        /* save pattern for backing up */
      r.b = (uch)hb_l;          /* bits to dump before this table */
      r.e = (uch)(16 + j);      /* bits in this table */
      r.t = hb_q;               /* pointer to this table (T9, T11) */
      j = hb_i >> (hb_w - hb_l);  /* (get around Turbo C bug) */
      huft_pool[hb_u[hb_h-1] + j] = r;  /* connect to last table */
    }
  }
  return 0;
}


/* (T16) Part of huft_build: make the table entries for the Huffman code i
   of length k and go to the next code */
static void
huft_entry (void)
{
  unsigned f;                   /* i repeats in table every f entries */
  register unsigned j;          /* counter */
  struct huft r;                /* table entry for structure assignment */

  /* set up table entry in r */
  r.b = (uch)(hb_k - hb_w);
  if (hb_p >= hb_n)
    r.e = 99;                   /* out of values--invalid code */
  else if (hb_v[hb_p] < hb_s)
  {
    r.e = (uch)(hb_v[hb_p] < 256 ? 16 : 15);    /* 256 is end-of-block code */
    r.n = (ush)(hb_v[hb_p]);           /* simple code is just the value */
    hb_p++;                            /* one compiler does not like *p++ */
  }
  else
  {
    r.e = (uch)hb_e[hb_v[hb_p] - hb_s]; /* non-simple--look up in lists */
    r.n = hb_d[hb_v[hb_p] - hb_s];      /* (T13) */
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
    hb_h--;                     /* don't need to update q */
    hb_w -= hb_l;
  }
}


/* (T16) The tables are built by huft_build with its helpers huft_sort,
   huft_tables and huft_entry. */
static int
huft_build(
unsigned b,             /* code lengths in bits (all assumed <= BMAX):
                           ll[b..b+n) (T9, T10) */
unsigned n,             /* number of codes (assumed <= N_MAX) */
unsigned s,             /* number of simple-valued codes (0..s-1) */
ush *d,                 /* list of base values for non-simple codes */
ush *e                  /* list of extra bits for non-simple codes */
                        /* (T10) result t: huft_t */
                        /* (T10) maximum lookup bits m: huft_m */
           )
/* Given a list of code lengths and a maximum table size, make a set of
   tables to decode that set of codes.  Return zero on success, one if
   the given code set is incomplete (the tables are still built in this
   case), two if the input is invalid (all zero length codes or an
   oversubscribed set of lengths), and three if not enough memory. */
{
  unsigned a;                   /* counter for codes of length k */
  /* (T16) c, f, g, h, k, l, struct huft r, u, v, w, x, xp, z: see hb_c
     etc. above and the helpers */
  register unsigned i;          /* counter, current code */
  register unsigned j;          /* counter */
  register unsigned p;          /* pointer into c[], b[], or v[] (T9: an index) */
  register unsigned q;          /* points to current table (T9: an index) */
  int y;                        /* number of dummy codes added */
  int r;                        /* result of huft_tables (T16) */

  hb_n = n; hb_s = s; hb_d = d; hb_e = e; hb_t = 0;     /* (T16) */

  /* Generate counts for each bit length */
  for (i = 0; i <= BMAX; i++) hb_c[i] = 0;   /* memzero (T4) */
  p = b;  i = n;
  do {
    hb_c[ll[p]]++;              /* assume all entries <= BMAX */
    p++;                      /* Can't combine with above line (Solaris bug) */
  } while (--i);
  if (hb_c[0] == n)             /* null input--all zero length codes */
  {
    q = huft_alloc (3);         /* (T12) */
    if (q == 0)
      return 3;
    /* (T1) hufts omitted */
    huft_pool[q].t = 0;         /* (T9) */
    huft_pool[q + 1].e = 99;    /* invalid code marker */
    huft_pool[q + 1].b = 1;
    huft_pool[q + 2].e = 99;    /* invalid code marker */
    huft_pool[q + 2].b = 1;
    huft_t = q + 1;             /* (T10) */
    huft_m = 1;
    return 0;
  }


  /* Find minimum and maximum length, bound *m by those */
  hb_l = huft_m;
  for (j = 1; j <= BMAX; j++)
    if (hb_c[j])
      break;
  hb_k = j;                     /* minimum code length */
  if ((unsigned)hb_l < j)
    hb_l = j;
  for (i = BMAX; i; i--)
    if (hb_c[i])
      break;
  hb_g = i;                     /* maximum code length */
  if ((unsigned)hb_l > i)
    hb_l = i;
  huft_m = hb_l;


  /* Adjust last length count to fill out codes, if needed */
  for (y = 1 << j; j < i; j++, y <<= 1)
    if ((y -= hb_c[j]) < 0)     /* (T16) */
      return 2;                 /* bad input: more codes than bits */
  if ((y -= hb_c[i]) < 0)
    return 2;
  hb_c[i] += y;


  /* Generate starting offsets into the value table for each length,
     make a table of values in order of bit lengths (T16) */
  huft_sort (b, n, i);
  hb_n = hb_x[hb_g];            /* set n to length of v */


  /* Generate the Huffman codes and for each, make the table entries */
  hb_x[0] = 0; hb_i = 0;        /* first Huffman code is zero (T13) */
  hb_p = 0;                     /* grab values in bit order */
  hb_h = -1;                    /* no tables yet--level -1 */
  hb_w = -hb_l;                 /* bits decoded == (l * h) */
  hb_u[0] = 0;                  /* just to keep compilers happy */
  hb_q = 0;                     /* ditto */
  hb_z = 0;                     /* ditto */

  /* go through the bit lengths (k already is bits in shortest code) */
  for (; hb_k <= hb_g; hb_k++)
  {
    a = hb_c[hb_k];
    while (a--)
    {
      /* here i is the Huffman code of length k bits for value *p */
      /* make tables up to required level (T16) */
      if ((r = huft_tables (a)) != 0)
        return r;
      /* set up table entry, fill the table and go to the next code (T16) */
      huft_entry ();
    }
  }


  /* Return true (1) if we were given an incomplete table */
  return y != 0 && hb_g != 1;
}



/* Free the malloc'ed tables T built by huft_build(), which makes a linked
   list of the tables it made, with the links in a dummy first entry of
   each table. */
/* (T12) free is a no-op on the pool */
static int
huft_free(unsigned t)
{
  return 0;
}


/* tl, td:   literal/length and distance decoder tables */
/* bl, bd:   number of bits decoded by tl[] and td[] */
/* gzip_inflate (decompress) the codes in a deflated (compressed) block.
   Return an error code or zero if it all goes ok. */
static int
inflate_codes(unsigned tl, unsigned td, int bl, int bd)  /* (T9) */
{
  register unsigned e;  /* table entry flag/number of extra bits */
  unsigned n, d;        /* length and index for copy */
  unsigned w;           /* current window position */
  unsigned t;           /* pointer to table entry (T9) */
  unsigned ml, md;      /* masks for bl and bd bits */
  register ulg b;       /* bit buffer */
  register unsigned k;  /* number of bits in bit buffer */


  /* make local copies of globals */
  b = bb;                       /* initialize bit buffer */
  k = bk;
  w = wp;                       /* initialize window position */

  /* inflate the coded data */
  ml = mask_bits[bl];           /* precompute masks for speed */
  md = mask_bits[bd];
  for (;;)                      /* do until end of block */
  {
    if (src_eof)       /* gzip has exited on reading past the end (T6) */
      return 1;
    NEEDBITS((unsigned)bl)
    if ((e = huft_pool[t = tl + ((unsigned)b & ml)].e) > 16)    /* (T9) */
      do {
        if (e == 99)
          return 1;
        DUMPBITS(huft_pool[t].b)
        e -= 16;
        NEEDBITS(e)
      } while ((e = huft_pool[t = huft_pool[t].t + ((unsigned)b & mask_bits[e])].e) > 16);
    DUMPBITS(huft_pool[t].b)
    if (e == 16)                /* then it's a literal */
    {
      slide[w++] = (uch)huft_pool[t].n;
      if (w == WSIZE)
      {
        flush_output(w);
        w = 0;
      }
    }
    else                        /* it's an EOB or a length */
    {
      /* exit if end of block */
      if (e == 15)
        break;

      /* get length of block to copy */
      NEEDBITS(e)
      n = huft_pool[t].n + ((unsigned)b & mask_bits[e]);
      DUMPBITS(e);

      /* decode distance of block to copy */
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

      /* do the copy */
      do {
        e = WSIZE - ((d &= WSIZE-1) > w ? d : w);       /* (T13) */
        n -= (e = e > n ? n : e);
        /* (T4) the byte-wise loop of DEBUG instead of memcpy */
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


  /* restore the globals from the locals */
  wp = w;                       /* restore global window pointer */
  bb = b;                       /* restore global bit buffer */
  bk = k;

  /* done */
  return 0;
}



/* "decompress" an inflated type 0 (stored) block. */
static int
inflate_stored(void)
{
  unsigned n;           /* number of bytes in block */
  unsigned w;           /* current window position */
  register ulg b;       /* bit buffer */
  register unsigned k;  /* number of bits in bit buffer */


  /* make local copies of globals */
  b = bb;                       /* initialize bit buffer */
  k = bk;
  w = wp;                       /* initialize window position */


  /* go to byte boundary */
  n = k & 7;
  DUMPBITS(n);


  /* get the length and its complement */
  NEEDBITS(16)
  n = ((unsigned)b & 0xffff);
  DUMPBITS(16)
  NEEDBITS(16)
  if (n != (unsigned)((~b) & 0xffff))
    return 1;                   /* error in compressed data */
  DUMPBITS(16)


  /* read and output the compressed data */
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


  /* restore the globals from the locals */
  wp = w;                       /* restore global window pointer */
  bb = b;                       /* restore global bit buffer */
  bk = k;
  return 0;
}



/* decompress an inflated type 1 (fixed Huffman codes) block.  We should
   either replace this with a custom decoder, or at least precompute the
   Huffman tables. */
static int
inflate_fixed(void)
{
  int i;                /* temporary variable */
  unsigned tl;          /* literal/length code table (T9) */
  unsigned td;          /* distance code table (T9) */
  int bl;               /* lookup bits for tl */
  int bd;               /* lookup bits for td */
                        /* (T10) length list l[288] for huft_build: ll */


  /* set up literal table */
  for (i = 0; i < 144; i++)
    ll[i] = 8;
  for (; i < 256; i++)
    ll[i] = 9;
  for (; i < 280; i++)
    ll[i] = 7;
  for (; i < 288; i++)          /* make a complete, but wrong code set */
    ll[i] = 8;
  bl = 7;
  huft_m = bl;                                  /* (T10) */
  i = huft_build(0, 288, 257, cplens, cplext);  /* (T9, T10) */
  tl = huft_t; bl = huft_m;
  if (i != 0)
    return i;


  /* set up distance table */
  for (i = 0; i < 30; i++)      /* make an incomplete code set */
    ll[i] = 5;
  bd = 5;
  huft_m = bd;                                  /* (T10) */
  i = huft_build(0, 30, 0, cpdist, cpdext);     /* (T9, T10) */
  td = huft_t; bd = huft_m;
  if (i > 1)
  {
    huft_free(tl);
    return i;
  }


  /* decompress until an end-of-block code */
  if (inflate_codes(tl, td, bl, bd))
    return 1;


  /* free the decoding tables, return */
  huft_free(tl);
  huft_free(td);
  return 0;
}



/* decompress an inflated type 2 (dynamic Huffman codes) block. */
static int
inflate_dynamic(void)
{
  int i;                /* temporary variables */
  unsigned j;
  unsigned l;           /* last length */
  unsigned m;           /* mask for bit lengths table */
  unsigned n;           /* number of lengths to get */
  unsigned w;           /* current window position */
  unsigned tl;          /* literal/length code table (T9) */
  unsigned td;          /* distance code table (T9) */
  int bl;               /* lookup bits for tl */
  int bd;               /* lookup bits for td */
  unsigned nb;          /* number of bit length codes */
  unsigned nl;          /* number of literal/length codes */
  unsigned nd;          /* number of distance codes */
                        /* (T10) literal/length and distance code lengths ll */
  register ulg b;       /* bit buffer */
  register unsigned k;  /* number of bits in bit buffer */


  /* make local bit buffer */
  b = bb;
  k = bk;
  w = wp;


  /* read in table lengths */
  NEEDBITS(5)
  nl = 257 + ((unsigned)b & 0x1f);      /* number of literal/length codes */
  DUMPBITS(5)
  NEEDBITS(5)
  nd = 1 + ((unsigned)b & 0x1f);        /* number of distance codes */
  DUMPBITS(5)
  NEEDBITS(4)
  nb = 4 + ((unsigned)b & 0xf);         /* number of bit length codes */
  DUMPBITS(4)
  if (nl > 286 || nd > 30)
    return 1;                   /* bad lengths */


  /* read in bit-length-code lengths */
  for (j = 0; j < nb; j++)
  {
    NEEDBITS(3)
    ll[border[j]] = (unsigned)b & 7;
    DUMPBITS(3)
  }
  for (; j < 19; j++)
    ll[border[j]] = 0;


  /* build decoding table for trees--single level, 7 bit lookup */
  bl = 7;
  huft_m = bl;                                  /* (T10) */
  i = huft_build(0, 19, 19, NULL, NULL);        /* (T9, T10) */
  tl = huft_t; bl = huft_m;
  if (i != 0)
  {
    if (i == 1)
      huft_free(tl);
    return i;                   /* incomplete code set */
  }

  if (tl == 0)          /* Grrrhhh (T9) */
        return 2;

  /* read in literal and distance code lengths */
  n = nl + nd;
  m = mask_bits[bl];
  i = l = 0;
  while ((unsigned)i < n)
  {
    NEEDBITS((unsigned)bl)
    j = huft_pool[td = tl + ((unsigned)b & m)].b;       /* (T9) */
    DUMPBITS(j)
    if (huft_pool[td].e == 99)
      {
        /* Invalid code.  */
        huft_free (tl);
        return 2;
      }
    j = huft_pool[td].n;
    if (j < 16)                 /* length of code in bits (0..15) */
      ll[i++] = l = j;          /* save last length in l */
    else if (j == 16)           /* repeat last length 3 to 6 times */
    {
      NEEDBITS(2)
      j = 3 + ((unsigned)b & 3);
      DUMPBITS(2)
      if ((unsigned)i + j > n)
        return 1;
      while (j--)
        ll[i++] = l;
    }
    else if (j == 17)           /* 3 to 10 zero length codes */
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
    else                        /* j == 18: 11 to 138 zero length codes */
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


  /* free decoding table for trees */
  huft_free(tl);


  /* restore the global bit buffer */
  bb = b;
  bk = k;


  /* build the decoding tables for literal/length and distance codes */
  bl = lbits;
  huft_m = bl;                                  /* (T10) */
  i = huft_build(0, nl, 257, cplens, cplext);   /* (T9, T10) */
  tl = huft_t; bl = huft_m;
  if (i != 0)
  {
    if (i == 1) {
      huft_free(tl);
    }
    return i;                   /* incomplete code set */
  }
  bd = dbits;
  huft_m = bd;                                  /* (T10) */
  i = huft_build(nl, nd, 0, cpdist, cpdext);    /* (T9, T10) */
  td = huft_t; bd = huft_m;
  if (i != 0)
  {
    if (i == 1) {
      huft_free(td);
    }
    huft_free(tl);
    return i;                   /* incomplete code set */
  }


  {
    /* decompress until an end-of-block code */
    int err = inflate_codes(tl, td, bl, bd) ? 1 : 0;

    /* free the decoding tables */
    huft_free(tl);
    huft_free(td);

    return err;
  }
}



/* (T10) *e of inflate_block */
static int inflate_e;

/* decompress an inflated block */
/* E is the last block flag (T10: inflate_e) */
static int inflate_block(void)
{
  unsigned t;           /* block type */
  unsigned w;           /* current window position */
  register ulg b;       /* bit buffer */
  register unsigned k;  /* number of bits in bit buffer */


  /* make local bit buffer */
  b = bb;
  k = bk;
  w = wp;


  /* read in last block bit */
  NEEDBITS(1)
  inflate_e = (int)b & 1;
  DUMPBITS(1)


  /* read in block type */
  NEEDBITS(2)
  t = (unsigned)b & 3;
  DUMPBITS(2)


  /* restore the global bit buffer */
  bb = b;
  bk = k;


  /* inflate that block type */
  if (t == 2)
    return inflate_dynamic();
  if (t == 0)
    return inflate_stored();
  if (t == 1)
    return inflate_fixed();


  /* bad block type */
  return 2;
}



int
gzip_inflate ()
/* decompress an inflated entry */
{
                        /* (T10) last block flag e: inflate_e */
  int r;                /* result code */
                        /* (T1) h omitted */


  /* initialize window, bit buffer */
  wp = 0;
  bk = 0;
  bb = 0;
  fresh = true;


  /* decompress until the last block */
  do {
    huft_used = 0;      /* the pool is free (T12) */
    if ((r = inflate_block()) != 0)
      return r;
  } while (!inflate_e && !src_eof);     /* (T6, T10) */

  /* Undo too much lookahead. The next read will be byte aligned so we
   * can discard unused bits in the last meaningful byte.
   */
  while (bk >= 8) {
    bk -= 8;
    inptr--;
  }

  /* flush out slide */
  /* flush_output(wp) without the self-assignment wp = wp (T13), on which
     AutoCorres2 fails */
  fresh = false; flush_window ();


  /* return success */
  return 0;
}
