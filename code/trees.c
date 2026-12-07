/* trees.c -- output deflated data using Huffman coding

   Copyright (C) 1997-1999, 2009-2026 Free Software Foundation, Inc.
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
   with Isabelle/AutoCorres2: Gzip 1.15's trees.c, changed as described in
   gzip.h, (T1) to (T18); the code marks each change with its number.  */

#include "tailor.h"
#include "gzip.h"

#define MAX_BITS 15
#define MAX_BL_BITS 7
#define LENGTH_CODES 29
#define LITERALS  256
#define END_BLOCK 256
#define L_CODES (LITERALS+1+LENGTH_CODES)
#define D_CODES   30
#define BL_CODES  19

static int near extra_lbits[LENGTH_CODES]
   = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};

static int near extra_dbits[D_CODES]
   = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};

static int near extra_blbits[BL_CODES]
   = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,7};

#define STORED_BLOCK 0
#define STATIC_TREES 1
#define DYN_TREES    2

#define LIT_BUFSIZE  0x8000

#define REP_3_6      16
#define REPZ_3_10    17
#define REPZ_11_138  18

/* Without the unions fc and dl (T4) */
typedef struct ct_data {
  ush freq;  /* frequency count */
  ush code;  /* bit string */
  ush dad;   /* father node in Huffman tree */
  ush len;   /* length of bit string */
} ct_data;

#define HEAP_SIZE (2*L_CODES+1)

/* The trees dyn_ltree[HEAP_SIZE], dyn_dtree[2*D_CODES+1],
   static_ltree[L_CODES+2], static_dtree[D_CODES], bl_tree[2*BL_CODES+1]
   at these offsets in trees[] (T2):  */
#define DYN_LTREE    0
#define DYN_DTREE    (DYN_LTREE + HEAP_SIZE)
#define STATIC_LTREE (DYN_DTREE + 2*D_CODES+1)
#define STATIC_DTREE (STATIC_LTREE + L_CODES+2)
#define BL_TREE      (STATIC_DTREE + D_CODES)
#define TREES_SIZE   (BL_TREE + 2*BL_CODES+1)
#define NO_TREE      (-1)

static ct_data near trees[TREES_SIZE];

typedef struct tree_desc {
  int dyn_tree;     /* the dynamic tree */
  int static_tree;  /* corresponding static tree or NO_TREE */
  int near *extra_bits; /* extra bits for each code or NULL */
  int extra_base;   /* base index for extra_bits */
  int elems;        /* max number of elements in the tree */
  int max_length;   /* max bit length for the codes */
  int max_code;     /* largest code with non zero frequency */
} tree_desc;

/* l_desc, d_desc and bl_desc (T2) */
#define L_DESC  0
#define D_DESC  1
#define BL_DESC 2
static tree_desc near descs[3] = {
{DYN_LTREE, STATIC_LTREE, extra_lbits, LITERALS+1, L_CODES, MAX_BITS, 0},
{DYN_DTREE, STATIC_DTREE, extra_dbits, 0,          D_CODES, MAX_BITS, 0},
{BL_TREE,   NO_TREE,      extra_blbits, 0,         BL_CODES, MAX_BL_BITS, 0}};

static ush near bl_count[MAX_BITS+1];

static uch near bl_order[BL_CODES]
   = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};

static int near heap[2*L_CODES+1];
static int heap_len;
static int heap_max;

static uch near depth[2*L_CODES+1];

static uch length_code[MAX_MATCH-MIN_MATCH+1];

static uch dist_code[512];

static int near base_length[LENGTH_CODES];

static int near base_dist[D_CODES];

#define l_buf inbuf

static uch near flag_buf[(LIT_BUFSIZE/8)];

static unsigned last_lit;
static unsigned last_dist;
static unsigned last_flags;
static uch flags;
static uch flag_bit;

static ulg opt_len;
static ulg static_len;

static off_t compressed_len;

extern long block_start;
extern unsigned near strstart;

static void init_block (void);
static void pqdownheap (int tree, int k);
static void gen_bitlen (int desc);
static void gen_codes (int tree, int max_code);
static void build_tree (int desc);
static void scan_tree (int tree, int max_code);
static void send_tree (int tree, int max_code);
static int  build_bl_tree (void);
static void send_all_trees (int lcodes, int dcodes, int blcodes);
static void compress_block (int ltree, int dtree);

#define send_code(c, tree) send_bits(trees[(tree) + (c)].code, trees[(tree) + (c)].len)

#define d_code(dist) \
   ((dist) < 256 ? dist_code[dist] : dist_code[256+((dist)>>7)])

#define MAX(a,b) (a >= b ? a : b)

void ct_init (void)
{
  int n;
  int bits;
  int length;
  int code;
  int dist;

  compressed_len = 0L;

  if (trees[STATIC_DTREE + 0].len != 0) return; /* ct_init already called */

  length = 0;
  for (code = 0; code < LENGTH_CODES-1; code++) {
    base_length[code] = length;
    for (n = 0; n < (1<<extra_lbits[code]); n++) {
      length_code[length++] = (uch)code;
    }
  }
  length_code[length-1] = (uch)code;

  dist = 0;
  for (code = 0 ; code < 16; code++) {
    base_dist[code] = dist;
    for (n = 0; n < (1<<extra_dbits[code]); n++) {
      dist_code[dist++] = (uch)code;
    }
  }
  dist >>= 7;
  for ( ; code < D_CODES; code++) {
    base_dist[code] = dist << 7;
    for (n = 0; n < (1<<(extra_dbits[code]-7)); n++) {
      dist_code[256 + dist++] = (uch)code;
    }
  }

  for (bits = 0; bits <= MAX_BITS; bits++) bl_count[bits] = 0;
  n = 0;
  while (n <= 143) { trees[STATIC_LTREE + n++].len = 8; bl_count[8]++; }
  while (n <= 255) { trees[STATIC_LTREE + n++].len = 9; bl_count[9]++; }
  while (n <= 279) { trees[STATIC_LTREE + n++].len = 7; bl_count[7]++; }
  while (n <= 287) { trees[STATIC_LTREE + n++].len = 8; bl_count[8]++; }
  gen_codes (STATIC_LTREE, L_CODES+1);

  for (n = 0; n < D_CODES; n++) {
    trees[STATIC_DTREE + n].len = 5;
    trees[STATIC_DTREE + n].code = bi_reverse(n, 5);
  }

  init_block();
}

static void init_block (void)
{
  int n;

  for (n = 0; n < L_CODES;  n++) trees[DYN_LTREE + n].freq = 0;
  for (n = 0; n < D_CODES;  n++) trees[DYN_DTREE + n].freq = 0;
  for (n = 0; n < BL_CODES; n++) trees[BL_TREE + n].freq = 0;

  trees[DYN_LTREE + END_BLOCK].freq = 1;
  opt_len = 0L;
  static_len = 0L;
  last_lit = 0;
  last_dist = 0;
  last_flags = 0;
  flags = 0; flag_bit = 1;
}

#define SMALLEST 1

#define pqremove(tree, top) \
{\
    top = heap[SMALLEST]; \
    heap[SMALLEST] = heap[heap_len]; \
    heap_len--; \
    pqdownheap(tree, SMALLEST); \
}

#define smaller(tree, n, m) \
   (trees[(tree) + (n)].freq < trees[(tree) + (m)].freq || \
   (trees[(tree) + (n)].freq == trees[(tree) + (m)].freq && depth[n] <= depth[m]))

static void pqdownheap (int tree, int k)
{
  int v = heap[k];
  int j = k << 1;
  while (j <= heap_len) {
    if (j < heap_len && smaller(tree, heap[j+1], heap[j])) j++;

    if (smaller(tree, v, heap[j])) break;

    heap[k] = heap[j];  k = j;

    j <<= 1;
  }
  heap[k] = v;
}

static void gen_bitlen (int desc)
{
  int tree       = descs[desc].dyn_tree;
  int *extra     = descs[desc].extra_bits;
  int base       = descs[desc].extra_base;
  int max_code   = descs[desc].max_code;
  int max_length = descs[desc].max_length;
  int stree      = descs[desc].static_tree;
  int h;
  int n, m;
  int bits;
  int xbits;
  ush f;
  int overflow = 0;

  for (bits = 0; bits <= MAX_BITS; bits++) bl_count[bits] = 0;

  trees[tree + heap[heap_max]].len = 0;

  for (h = heap_max+1; h < HEAP_SIZE; h++) {
    n = heap[h];
    bits = trees[tree + trees[tree + n].dad].len + 1;
    if (bits > max_length) { bits = max_length; overflow++; }
    trees[tree + n].len = (ush)bits;

    if (n > max_code) continue;

    bl_count[bits]++;
    xbits = 0;
    if (n >= base) xbits = extra[n-base];
    f = trees[tree + n].freq;
    opt_len += (ulg)f * (bits + xbits);
    if (stree != NO_TREE) static_len += (ulg)f * (trees[stree + n].len + xbits);
  }
  if (overflow == 0) return;

  do {
    bits = max_length-1;
    while (bl_count[bits] == 0) bits--;
    bl_count[bits]--;
    bl_count[bits+1] += 2;
    bl_count[max_length]--;
    overflow -= 2;
  } while (overflow > 0);

  for (bits = max_length; bits != 0; bits--) {
    n = bl_count[bits];
    while (n != 0) {
      m = heap[--h];
      if (m > max_code) continue;
      if (trees[tree + m].len != (unsigned) bits) {
        opt_len += ((long)bits-(long)trees[tree + m].len)*(long)trees[tree + m].freq;
        trees[tree + m].len = (ush)bits;
      }
      n--;
    }
  }
}

static void gen_codes (int tree, int max_code)
{
  ush next_code[MAX_BITS+1];
  ush code = 0;
  int bits;
  int n;

  for (bits = 1; bits <= MAX_BITS; bits++) {
    next_code[bits] = code = (code + bl_count[bits-1]) << 1;
  }

  for (n = 0;  n <= max_code; n++) {
    int len = trees[tree + n].len;
    if (len == 0) continue;
    trees[tree + n].code = bi_reverse(next_code[len], len);
    next_code[len]++;
  }
}

static void build_tree (int desc)
{
  int tree   = descs[desc].dyn_tree;
  int stree  = descs[desc].static_tree;
  int elems  = descs[desc].elems;
  int n, m;
  int max_code = -1;
  int node = elems;

  heap_len = 0; heap_max = HEAP_SIZE;

  for (n = 0; n < elems; n++) {
    if (trees[tree + n].freq != 0) {
      heap_len++;
      heap[heap_len] = max_code = n;
      depth[n] = 0;
    } else {
      trees[tree + n].len = 0;
    }
  }

  while (heap_len < 2) {
    int new;
    heap_len++;
    if (max_code < 2) {
      new = heap[heap_len] = ++max_code;
    } else {
      new = heap[heap_len] = 0;
    }
    trees[tree + new].freq = 1;
    depth[new] = 0;
    opt_len--; if (stree != NO_TREE) static_len -= trees[stree + new].len;
  }
  descs[desc].max_code = max_code;

  for (n = heap_len/2; n >= 1; n--) pqdownheap(tree, n);

  do {
    pqremove(tree, n);
    m = heap[SMALLEST];

    heap_max--; heap[heap_max] = n;
    heap_max--; heap[heap_max] = m;

    trees[tree + node].freq = trees[tree + n].freq + trees[tree + m].freq;
    depth[node] = (uch) (MAX(depth[n], depth[m]) + 1);
    trees[tree + n].dad = trees[tree + m].dad = (ush)node;

    heap[SMALLEST] = node++;
    pqdownheap(tree, SMALLEST);

  } while (heap_len >= 2);

  heap_max--; heap[heap_max] = heap[SMALLEST];

  gen_bitlen (desc);

  gen_codes (tree, max_code);
}

static void scan_tree (int tree, int max_code)
{
  int n;
  int prevlen = -1;
  int curlen;
  int nextlen = trees[tree + 0].len;
  int count = 0;
  int max_count = 7;
  int min_count = 4;

  if (nextlen == 0) { max_count = 138; min_count = 3; }
  trees[tree + max_code+1].len = (ush)0xffff; /* guard */

  for (n = 0; n <= max_code; n++) {
    curlen = nextlen; nextlen = trees[tree + n+1].len;
    if (++count < max_count && curlen == nextlen) {
      continue;
    } else if (count < min_count) {
      trees[BL_TREE + curlen].freq += count;
    } else if (curlen != 0) {
      if (curlen != prevlen) trees[BL_TREE + curlen].freq++;
      trees[BL_TREE + REP_3_6].freq++;
    } else if (count <= 10) {
      trees[BL_TREE + REPZ_3_10].freq++;
    } else {
      trees[BL_TREE + REPZ_11_138].freq++;
    }
    count = 0; prevlen = curlen;
    if (nextlen == 0) {
      max_count = 138; min_count = 3;
    } else if (curlen == nextlen) {
      max_count = 6; min_count = 3;
    } else {
      max_count = 7; min_count = 4;
    }
  }
}

static void send_tree (int tree, int max_code)
{
  int n;
  int prevlen = -1;
  int curlen;
  int nextlen = trees[tree + 0].len;
  int count = 0;
  int max_count = 7;
  int min_count = 4;

  if (nextlen == 0) { max_count = 138; min_count = 3; }

  for (n = 0; n <= max_code; n++) {
    curlen = nextlen; nextlen = trees[tree + n+1].len;
    if (++count < max_count && curlen == nextlen) {
      continue;
    } else if (count < min_count) {
      do { send_code(curlen, BL_TREE); } while (--count != 0);

    } else if (curlen != 0) {
      if (curlen != prevlen) {
        send_code(curlen, BL_TREE); count--;
      }
      send_code(REP_3_6, BL_TREE); send_bits(count-3, 2);

    } else if (count <= 10) {
      send_code(REPZ_3_10, BL_TREE); send_bits(count-3, 3);

    } else {
      send_code(REPZ_11_138, BL_TREE); send_bits(count-11, 7);
    }
    count = 0; prevlen = curlen;
    if (nextlen == 0) {
      max_count = 138; min_count = 3;
    } else if (curlen == nextlen) {
      max_count = 6; min_count = 3;
    } else {
      max_count = 7; min_count = 4;
    }
  }
}

static int build_bl_tree (void)
{
  int max_blindex;

  scan_tree (DYN_LTREE, descs[L_DESC].max_code);
  scan_tree (DYN_DTREE, descs[D_DESC].max_code);

  build_tree (BL_DESC);

  for (max_blindex = BL_CODES-1; max_blindex >= 3; max_blindex--) {
    if (trees[BL_TREE + bl_order[max_blindex]].len != 0) break;
  }
  opt_len += 3*(max_blindex+1) + 5+5+4;

  return max_blindex;
}

static void send_all_trees (int lcodes, int dcodes, int blcodes)
{
  int rank;

  send_bits(lcodes-257, 5);
  send_bits(dcodes-1,   5);
  send_bits(blcodes-4,  4);
  for (rank = 0; rank < blcodes; rank++) {
    send_bits(trees[BL_TREE + bl_order[rank]].len, 3);
  }

  send_tree (DYN_LTREE, lcodes-1);

  send_tree (DYN_DTREE, dcodes-1);
}

/* buf is an index into window, or -1 for NULL (T2) */
off_t flush_block (long buf, ulg stored_len, int pad, int eof)
{
  ulg opt_lenb, static_lenb;
  int max_blindex;

  flag_buf[last_flags] = flags;

  build_tree (L_DESC);

  build_tree (D_DESC);

  max_blindex = build_bl_tree();

  opt_lenb = (opt_len+3+7)>>3;
  static_lenb = (static_len+3+7)>>3;

  if (static_lenb <= opt_lenb) opt_lenb = static_lenb;

  if (stored_len <= opt_lenb && eof && compressed_len == 0L && seekable()) {
    if (buf == -1)
      gzip_error ();

    copy_block(buf, (unsigned)stored_len, 0);
    compressed_len = stored_len << 3;

  } else if (stored_len+4 <= opt_lenb && buf != -1) {
    send_bits((STORED_BLOCK<<1)+eof, 3);
    compressed_len = (compressed_len + 3 + 7) & ~7L;
    compressed_len += (stored_len + 4) << 3;

    copy_block(buf, (unsigned)stored_len, 1);

  } else if (static_lenb == opt_lenb) {
    send_bits((STATIC_TREES<<1)+eof, 3);
    compress_block (STATIC_LTREE, STATIC_DTREE);
    compressed_len += 3 + static_len;
  } else {
    send_bits((DYN_TREES<<1)+eof, 3);
    send_all_trees(descs[L_DESC].max_code+1, descs[D_DESC].max_code+1, max_blindex+1);
    compress_block (DYN_LTREE, DYN_DTREE);
    compressed_len += 3 + opt_len;
  }
  init_block();

  if (eof) {
    bi_windup();
    compressed_len += 7;
  } else if (pad && (compressed_len % 8) != 0) {
    send_bits((STORED_BLOCK<<1)+eof, 3);
    compressed_len = (compressed_len + 3 + 7) & ~7L;
    copy_block(buf, 0, 1);
  }

  return compressed_len >> 3;
}

int ct_tally (int dist, int lc)
{
  l_buf[last_lit] = (uch)lc;
  last_lit++;
  if (dist == 0) {
    trees[DYN_LTREE + lc].freq++;
  } else {
    dist--;

    trees[DYN_LTREE + length_code[lc]+LITERALS+1].freq++;
    trees[DYN_DTREE + d_code(dist)].freq++;

    d_buf[last_dist] = (ush)dist;
    last_dist++;
    flags |= flag_bit;
  }
  flag_bit <<= 1;

  if ((last_lit & 7) == 0) {
    flag_buf[last_flags] = flags;
    last_flags++;
    flags = 0; flag_bit = 1;
  }
  if (level > 2 && (last_lit & 0xfff) == 0) {
    ulg out_length = (ulg)last_lit*8L;
    ulg in_length = (ulg)strstart-block_start;
    int dcode;
    for (dcode = 0; dcode < D_CODES; dcode++) {
      out_length += (ulg)trees[DYN_DTREE + dcode].freq*(5L+extra_dbits[dcode]);
    }
    out_length >>= 3;
    if (last_dist < last_lit/2 && out_length < in_length/2) return 1;
  }
  return (last_lit == LIT_BUFSIZE-1 || last_dist == DIST_BUFSIZE);
}

static void compress_block (int ltree, int dtree)
{
  unsigned dist;
  int lc;
  unsigned lx = 0;
  unsigned dx = 0;
  unsigned fx = 0;
  uch flag = 0;
  unsigned code;
  int extra;

  if (last_lit != 0) do {
    if ((lx & 7) == 0) flag = flag_buf[fx++];
    lc = l_buf[lx++];
    if ((flag & 1) == 0) {
      send_code(lc, ltree);
    } else {
      code = length_code[lc];
      send_code(code+LITERALS+1, ltree);
      extra = extra_lbits[code];
      if (extra != 0) {
        lc -= base_length[code];
        send_bits(lc, extra);
      }
      dist = d_buf[dx++];
      code = d_code(dist);

      send_code(code, dtree);
      extra = extra_dbits[code];
      if (extra != 0) {
        dist -= base_dist[code];
        send_bits(dist, extra);
      }
    }
    flag >>= 1;
  } while (lx < last_lit);

  send_code(END_BLOCK, ltree);
}
