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
   gzip.h, (T1) to (T16); the code marks each change with its number.  */

/*
 *  PURPOSE
 *
 *      Encode various sets of source values using variable-length
 *      binary code trees.
 *
 *  DISCUSSION
 *
 *      The PKZIP "deflation" process uses several Huffman trees. The more
 *      common source values are represented by shorter bit sequences.
 *
 *      Each code tree is stored in the ZIP file in a compressed form
 *      which is itself a Huffman encoding of the lengths of
 *      all the code strings (in ascending order by source values).
 *      The actual code strings are reconstructed from the lengths in
 *      the UNZIP process, as described in the "application note"
 *      (APPNOTE.TXT) distributed as part of PKWARE's PKZIP program.
 *
 *  REFERENCES
 *
 *      Lynch, Thomas J.
 *          Data Compression:  Techniques and Applications, pp. 53-55.
 *          Lifetime Learning Publications, 1985.  ISBN 0-534-03418-7.
 *
 *      Storer, James A.
 *          Data Compression:  Methods and Theory, pp. 49-50.
 *          Computer Science Press, 1988.  ISBN 0-7167-8156-5.
 *
 *      Sedgewick, R.
 *          Algorithms, p290.
 *          Addison-Wesley, 1983. ISBN 0-201-06672-6.
 *
 *  INTERFACE
 *
 *      void ct_init (ush *attr, int *methodp)
 *          Allocate the match buffer, initialize the various tables and save
 *          the location of the internal file attribute (ascii/binary) and
 *          method (DEFLATE/STORE)
 *          (T1: here void ct_init (void), which saves neither.)
 *
 *      void ct_tally (int dist, int lc);
 *          Save the match info and tally the frequency counts.
 *
 *      off_t flush_block (char *buf, ulg stored_len, int eof)
 *          Determine the best encoding for the current block: dynamic trees,
 *          static trees or store, and output the encoded block to the zip
 *          file. Returns the total compressed length for the file so far.
 *          (T9: here off_t flush_block (long buf, ulg stored_len, int pad,
 *          int eof), where buf is an index into window.)
 *
 */

/* (T3) #include <config.h> omitted */

#include "tailor.h"
#include "gzip.h"

/* (T3) #include <c-ctype.h> omitted (only used for tracing, T1) */

/* ===========================================================================
 * Constants
 */

#define MAX_BITS 15
/* All codes must not exceed MAX_BITS bits */

#define MAX_BL_BITS 7
/* Bit length codes must not exceed MAX_BL_BITS bits */

#define LENGTH_CODES 29
/* number of length codes, not counting the special END_BLOCK code */

#define LITERALS  256
/* number of literal bytes 0..255 */

#define END_BLOCK 256
/* end of block literal code */

#define L_CODES (LITERALS+1+LENGTH_CODES)
/* number of Literal or Length codes, including the END_BLOCK code */

#define D_CODES   30
/* number of distance codes */

#define BL_CODES  19
/* number of codes used to transfer the bit lengths */


static int near extra_lbits[LENGTH_CODES] /* extra bits for each length code */
   = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};

static int near extra_dbits[D_CODES] /* extra bits for each distance code */
   = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};

static int near extra_blbits[BL_CODES]/* extra bits for each bit length code */
   = {0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,7};

#define STORED_BLOCK 0
#define STATIC_TREES 1
#define DYN_TREES    2
/* The three kinds of block type */

#ifndef LIT_BUFSIZE
#  ifdef SMALL_MEM
#    define LIT_BUFSIZE  0x2000
#  else
#  ifdef MEDIUM_MEM
#    define LIT_BUFSIZE  0x4000
#  else
#    define LIT_BUFSIZE  0x8000
#  endif
#  endif
#endif
#ifndef DIST_BUFSIZE
#  define DIST_BUFSIZE  LIT_BUFSIZE
#endif
/* Sizes of match buffers for literals/lengths and distances.  There are
 * 4 reasons for limiting LIT_BUFSIZE to 64K:
 *   - frequencies can be kept in 16 bit counters
 *   - if compression is not successful for the first block, all input data is
 *     still in the window so we can still emit a stored block even when input
 *     comes from standard input.  (This can also be done for all blocks if
 *     LIT_BUFSIZE is not greater than 32K.)
 *   - if compression is not successful for a file smaller than 64K, we can
 *     even emit a stored file instead of a stored block (saving 5 bytes).
 *   - creating new Huffman trees less frequently may not provide fast
 *     adaptation to changes in the input data statistics. (Take for
 *     example a binary file with poorly compressible code followed by
 *     a highly compressible string table.) Smaller buffer sizes give
 *     fast adaptation but have of course the overhead of transmitting trees
 *     more frequently.
 *   - I can't count above 4
 * The current code is general and allows DIST_BUFSIZE < LIT_BUFSIZE (to save
 * memory at the expense of compression). Some optimizations would be possible
 * if we rely on DIST_BUFSIZE == LIT_BUFSIZE.
 */
#if LIT_BUFSIZE > INBUFSIZ
    error cannot overlay l_buf and inbuf
#endif

#define REP_3_6      16
/* repeat previous bit length 3-6 times (2 bits of repeat count) */

#define REPZ_3_10    17
/* repeat a zero length 3-10 times  (3 bits of repeat count) */

#define REPZ_11_138  18
/* repeat a zero length 11-138 times  (7 bits of repeat count) */

/* ===========================================================================
 * Local data
 */

/* Data structure describing a single value and its code string.
 * (T11) Without the unions fc (freq, code) and dl (dad, len), and so without
 * the macros Freq, Code, Dad and Len: the fields are accessed directly.
 */
typedef struct ct_data {
    ush  freq;       /* frequency count */
    ush  code;       /* bit string */
    ush  dad;        /* father node in Huffman tree */
    ush  len;        /* length of bit string */
} ct_data;

#define HEAP_SIZE (2*L_CODES+1)
/* maximum heap size */

/* (T9) The five trees dyn_ltree, dyn_dtree, static_ltree, static_dtree and
 * bl_tree share the array trees[]; a tree is represented by its offset in
 * trees[], and NO_TREE replaces the NULL tree.
 */
#define DYN_LTREE    0                         /* literal and length tree */
#define DYN_DTREE    (DYN_LTREE + HEAP_SIZE)   /* distance tree */

#define STATIC_LTREE (DYN_DTREE + 2*D_CODES+1)
/* The static literal tree. Since the bit lengths are imposed, there is no
 * need for the L_CODES extra codes used during heap construction. However
 * The codes 286 and 287 are needed to build a canonical tree (see ct_init
 * below).
 */

#define STATIC_DTREE (STATIC_LTREE + L_CODES+2)
/* The static distance tree. (Actually a trivial tree since all codes use
 * 5 bits.)
 */

#define BL_TREE      (STATIC_DTREE + D_CODES)
/* Huffman tree for the bit lengths */

#define TREES_SIZE   (BL_TREE + 2*BL_CODES+1)
#define NO_TREE      (-1)

static ct_data near trees[TREES_SIZE];

typedef struct tree_desc {
    int dyn_tree;                /* the dynamic tree (T9) */
    int static_tree;             /* corresponding static tree or NO_TREE */
    int     near *extra_bits;    /* extra bits for each code or NULL */
    int     extra_base;          /* base index for extra_bits */
    int     elems;               /* max number of elements in the tree */
    int     max_length;          /* max bit length for the codes */
    int     max_code;            /* largest code with non zero frequency */
} tree_desc;

/* (T9) l_desc, d_desc and bl_desc are descs[L_DESC], descs[D_DESC] and
 * descs[BL_DESC]; a tree descriptor is represented by its index in descs[].
 */
#define L_DESC  0
#define D_DESC  1
#define BL_DESC 2
static tree_desc near descs[3] = {
{DYN_LTREE, STATIC_LTREE, extra_lbits, LITERALS+1, L_CODES, MAX_BITS, 0},
{DYN_DTREE, STATIC_DTREE, extra_dbits, 0,          D_CODES, MAX_BITS, 0},
{BL_TREE,   NO_TREE,      extra_blbits, 0,         BL_CODES, MAX_BL_BITS, 0}};


static ush near bl_count[MAX_BITS+1];
/* number of codes at each bit length for an optimal tree */

static uch near bl_order[BL_CODES]
   = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};
/* The lengths of the bit length codes are sent in order of decreasing
 * probability, to avoid transmitting the lengths for unused bit length codes.
 */

static int near heap[2*L_CODES+1]; /* heap used to build the Huffman trees */
static int heap_len;               /* number of elements in the heap */
static int heap_max;               /* element of largest frequency */
/* The sons of heap[n] are heap[2*n] and heap[2*n+1]. heap[0] is not used.
 * The same heap array is used to build all trees.
 */

static uch near depth[2*L_CODES+1];
/* Depth of each subtree used as tie breaker for trees of equal frequency */

static uch length_code[MAX_MATCH-MIN_MATCH+1];
/* length code for each normalized match length (0 == MIN_MATCH) */

static uch dist_code[512];
/* distance codes. The first 256 values correspond to the distances
 * 3 .. 258, the last 256 values correspond to the top 8 bits of
 * the 15 bit distances.
 */

static int near base_length[LENGTH_CODES];
/* First normalized length for each code (0 = MIN_MATCH) */

static int near base_dist[D_CODES];
/* First normalized distance for each code (0 = distance of 1) */

#define l_buf inbuf
/* DECLARE(uch, l_buf, LIT_BUFSIZE);  buffer for literals or lengths */

/* DECLARE(ush, d_buf, DIST_BUFSIZE); buffer for distances */

static uch near flag_buf[(LIT_BUFSIZE/8)];
/* flag_buf is a bit array distinguishing literals from lengths in
 * l_buf, thus indicating the presence or absence of a distance.
 */

static unsigned last_lit;    /* running index in l_buf */
static unsigned last_dist;   /* running index in d_buf */
static unsigned last_flags;  /* running index in flag_buf */
static uch flags;            /* current flags not yet saved in flag_buf */
static uch flag_bit;         /* current bit used in flags */
/* bits are filled in flags starting at bit 0 (least significant).
 * Note: these flags are overkill in the current code since we don't
 * take advantage of DIST_BUFSIZE == LIT_BUFSIZE.
 */

static ulg opt_len;        /* bit length of current block with optimal trees */
static ulg static_len;     /* bit length of current block with static trees */

static off_t compressed_len; /* total bit length of compressed file */

/* (T1) input_len and file_type omitted, (T1) file_method omitted */

extern long block_start;       /* window offset of current block */
extern unsigned near strstart; /* window offset of current string */

/* ===========================================================================
 * Local (static) routines in this file.
 * (T9) Trees and tree descriptors are passed as offsets in trees[] and
 * indices in descs[].
 */

static void init_block (void);
static void pqdownheap (int tree, int k);
static void gen_bitlen (int desc);
static void gen_codes (int tree, int max_code);
static void build_tree (int desc);
static void scan_tree (int tree, int max_code);
static void send_tree (int tree, int max_code);
static int  build_bl_tree  (void);
static void send_all_trees (int lcodes, int dcodes, int blcodes);
static void compress_block (int ltree, int dtree);
/* (T1) set_file_type omitted */


#define send_code(c, tree) \
   send_bits(trees[(tree) + (c)].code, trees[(tree) + (c)].len) /* (T9) */
   /* Send a code of the given tree. c and tree must not have side effects */

#define d_code(dist) \
   ((dist) < 256 ? dist_code[dist] : dist_code[256+((dist)>>7)])
/* Mapping from a distance to a distance code. dist is the distance - 1 and
 * must not have side effects. dist_code[256] and dist_code[257] are never
 * used.
 */

#define MAX(a,b) (a >= b ? a : b)
/* the arguments must not have side effects */

/* ===========================================================================
 * Allocate the match buffer, initialize the various tables and save the
 * location of the internal file attribute (ascii/binary) and method
 * (DEFLATE/STORE).
 * ATTR points to internal file attribute.
 * METHODP points to the compression method.
 * (T1) Here without ATTR and METHODP, see file_type and file_method.
 */
void
ct_init (void)    /* (T1) */
{
    int n;        /* iterates over tree elements */
    int bits;     /* bit counter */
    int length;   /* length value */
    int code;     /* code value */
    int dist;     /* distance index */

    /* (T1) file_type = attr and (T1) file_method = methodp omitted */
    compressed_len = 0L;    /* (T1) without input_len */

    if (trees[STATIC_DTREE + 0].len != 0) return; /* ct_init already called (T9) */

    /* Initialize the mapping length (0..255) -> length code (0..28) */
    length = 0;
    for (code = 0; code < LENGTH_CODES-1; code++) {
        base_length[code] = length;
        for (n = 0; n < (1<<extra_lbits[code]); n++) {
            length_code[length++] = (uch)code;
        }
    }
    /* Note that the length 255 (match length 258) can be represented
     * in two different ways: code 284 + 5 bits or code 285, so we
     * overwrite length_code[255] to use the best encoding:
     */
    length_code[length-1] = (uch)code;

    /* Initialize the mapping dist (0..32K) -> dist code (0..29) */
    dist = 0;
    for (code = 0 ; code < 16; code++) {
        base_dist[code] = dist;
        for (n = 0; n < (1<<extra_dbits[code]); n++) {
            dist_code[dist++] = (uch)code;
        }
    }
    dist >>= 7; /* from now on, all distances are divided by 128 */
    for ( ; code < D_CODES; code++) {
        base_dist[code] = dist << 7;
        for (n = 0; n < (1<<(extra_dbits[code]-7)); n++) {
            dist_code[256 + dist++] = (uch)code;
        }
    }

    /* Construct the codes of the static literal tree */
    for (bits = 0; bits <= MAX_BITS; bits++) bl_count[bits] = 0;
    n = 0;
    /* (T9, T13) */
    while (n <= 143) { trees[STATIC_LTREE + n++].len = 8; bl_count[8]++; }
    while (n <= 255) { trees[STATIC_LTREE + n++].len = 9; bl_count[9]++; }
    while (n <= 279) { trees[STATIC_LTREE + n++].len = 7; bl_count[7]++; }
    while (n <= 287) { trees[STATIC_LTREE + n++].len = 8; bl_count[8]++; }
    /* Codes 286 and 287 do not exist, but we must include them in the
     * tree construction to get a canonical Huffman tree (longest code
     * all ones)
     */
    gen_codes (STATIC_LTREE, L_CODES+1);    /* (T9) */

    /* The static distance tree is trivial: */
    for (n = 0; n < D_CODES; n++) {
        trees[STATIC_DTREE + n].len = 5;                    /* (T9) */
        trees[STATIC_DTREE + n].code = bi_reverse(n, 5);
    }

    /* Initialize the first block of the first file: */
    init_block();
}

/* ===========================================================================
 * Initialize a new block.
 */
static void
init_block ()
{
    int n; /* iterates over tree elements */

    /* Initialize the trees. (T9) */
    for (n = 0; n < L_CODES;  n++) trees[DYN_LTREE + n].freq = 0;
    for (n = 0; n < D_CODES;  n++) trees[DYN_DTREE + n].freq = 0;
    for (n = 0; n < BL_CODES; n++) trees[BL_TREE + n].freq = 0;

    trees[DYN_LTREE + END_BLOCK].freq = 1;              /* (T9) */
    opt_len = 0L; static_len = 0L;                      /* (T13) */
    last_lit = 0; last_dist = 0; last_flags = 0;        /* (T13) */
    flags = 0; flag_bit = 1;
}

#define SMALLEST 1
/* Index within the heap array of least frequent node in the Huffman tree */


/* ===========================================================================
 * Remove the smallest element from the heap and recreate the heap with
 * one less element. Updates heap and heap_len.
 */
#define pqremove(tree, top) \
{\
    top = heap[SMALLEST]; \
    heap[SMALLEST] = heap[heap_len]; /* (T13) */ \
    heap_len--; \
    pqdownheap(tree, SMALLEST); \
}

/* ===========================================================================
 * Compares to subtrees, using the tree depth as tie breaker when
 * the subtrees have equal frequency. This minimizes the worst case length.
 */
#define smaller(tree, n, m) /* (T9) */ \
   (trees[(tree) + (n)].freq < trees[(tree) + (m)].freq || \
   (trees[(tree) + (n)].freq == trees[(tree) + (m)].freq && depth[n] <= depth[m]))

/* ===========================================================================
 * Restore the heap property by moving down the tree starting at node k,
 * exchanging a node with the smallest of its two sons if necessary, stopping
 * when the heap property is re-established (each father smaller than its
 * two sons).
 * TREE is the tree to restore.
 * K is the node to move down.
 */
static void
pqdownheap (int tree, int k)    /* (T9) */
{
    int v = heap[k];
    int j = k << 1;  /* left son of k */
    while (j <= heap_len) {
        /* Set j to the smallest of the two sons: */
        if (j < heap_len && smaller(tree, heap[j+1], heap[j])) j++;

        /* Exit if v is smaller than both sons */
        if (smaller(tree, v, heap[j])) break;

        /* Exchange v with the smallest son */
        heap[k] = heap[j];  k = j;

        /* And continue down the tree, setting j to the left son of k */
        j <<= 1;
    }
    heap[k] = v;
}

/* ===========================================================================
 * Compute the optimal bit lengths for a tree and update the total bit length
 * for the current block.
 * IN assertion: the fields freq and dad are set, heap[heap_max] and
 *    above are the tree nodes sorted by increasing frequency.
 * OUT assertions: the field len is set to the optimal bit length, the
 *     array bl_count contains the frequencies for each bit length.
 *     The length opt_len is updated; static_len is also updated if stree is
 *     not null (T9: not NO_TREE).
 * DESC is the tree descriptor.
 */
static void
gen_bitlen (int desc)    /* (T9) */
{
    int tree            = descs[desc].dyn_tree;      /* (T9) */
    int near *extra     = descs[desc].extra_bits;
    int base            = descs[desc].extra_base;
    int max_code        = descs[desc].max_code;
    int max_length      = descs[desc].max_length;
    int stree           = descs[desc].static_tree;
    int h;              /* heap index */
    int n, m;           /* iterate over the tree elements */
    int bits;           /* bit length */
    int xbits;          /* extra bits */
    ush f;              /* frequency */
    int overflow = 0;   /* number of elements with bit length too large */

    for (bits = 0; bits <= MAX_BITS; bits++) bl_count[bits] = 0;

    /* In a first pass, compute the optimal bit lengths (which may
     * overflow in the case of the bit length tree).
     */
    trees[tree + heap[heap_max]].len = 0; /* root of the heap (T9) */

    for (h = heap_max+1; h < HEAP_SIZE; h++) {
        n = heap[h];
        bits = trees[tree + trees[tree + n].dad].len + 1;       /* (T9) */
        if (bits > max_length) { bits = max_length; overflow++; } /* (T13) */
        trees[tree + n].len = (ush)bits;                        /* (T9) */
        /* We overwrite tree[n].Dad which is no longer needed */
        /* (T11) Not here: len and dad are separate fields. */

        if (n > max_code) continue; /* not a leaf node */

        bl_count[bits]++;
        xbits = 0;
        if (n >= base) xbits = extra[n-base];
        f = trees[tree + n].freq;                               /* (T9) */
        opt_len += (ulg)f * (bits + xbits);
        if (stree != NO_TREE)                                   /* (T9) */
            static_len += (ulg)f * (trees[stree + n].len + xbits);
    }
    if (overflow == 0) return;

    /* This happens for example on obj2 and pic of the Calgary corpus */

    /* Find the first bit length which could increase: */
    do {
        bits = max_length-1;
        while (bl_count[bits] == 0) bits--;
        bl_count[bits]--;      /* move one leaf down the tree */
        bl_count[bits+1] += 2; /* move one overflow item as its brother */
        bl_count[max_length]--;
        /* The brother of the overflow item also moves one step up,
         * but this does not affect bl_count[max_length]
         */
        overflow -= 2;
    } while (overflow > 0);

    /* Now recompute all bit lengths, scanning in increasing frequency.
     * h is still equal to HEAP_SIZE. (It is simpler to reconstruct all
     * lengths instead of fixing only the wrong ones. This idea is taken
     * from 'ar' written by Haruhiko Okumura.)
     */
    for (bits = max_length; bits != 0; bits--) {
        n = bl_count[bits];
        while (n != 0) {
            m = heap[--h];
            if (m > max_code) continue;
            if (trees[tree + m].len != (unsigned) bits) {       /* (T9) */
                opt_len += ((long)bits-(long)trees[tree + m].len)
                           *(long)trees[tree + m].freq;
                trees[tree + m].len = (ush)bits;
            }
            n--;
        }
    }
}

/* ===========================================================================
 * Generate the codes for a given tree and bit counts (which need not be
 * optimal).
 * IN assertion: the array bl_count contains the bit length statistics for
 * the given tree and the field len is set for all tree elements.
 * OUT assertion: the field code is set for all tree elements of non
 *     zero code length.
 * TREE is the tree to decorate.
 * MAX_CODE is the largest code with non zero frequency.
 */
static void
gen_codes (int tree, int max_code)    /* (T9) */
{
    ush next_code[MAX_BITS+1]; /* next code value for each bit length */
    ush code = 0;              /* running code value */
    int bits;                  /* bit index */
    int n;                     /* code index */

    /* The distribution counts are first used to generate the code values
     * without bit reversal.
     */
    for (bits = 1; bits <= MAX_BITS; bits++) {
        next_code[bits] = code = (code + bl_count[bits-1]) << 1;
    }

    for (n = 0;  n <= max_code; n++) {
        int len = trees[tree + n].len;                          /* (T9) */
        if (len == 0) continue;
        /* Now reverse the bits */
        trees[tree + n].code = bi_reverse(next_code[len], len); /* (T9, T13) */
        next_code[len]++;
    }
}

/* ===========================================================================
 * Construct one Huffman tree and assigns the code bit strings and lengths.
 * Update the total bit length for the current block.
 * IN assertion: the field freq is set for all tree elements.
 * OUT assertions: the fields len and code are set to the optimal bit length
 *     and corresponding code. The length opt_len is updated; static_len is
 *     also updated if stree is not null (T9: not NO_TREE). The field max_code
 *     is set.
 * DESC is the tree descriptor.
 */
static void
build_tree (int desc)    /* (T9) */
{
    int tree             = descs[desc].dyn_tree;    /* (T9) */
    int stree            = descs[desc].static_tree;
    int elems            = descs[desc].elems;
    int n, m;          /* iterate over heap elements */
    int max_code = -1; /* largest code with non zero frequency */
    int node = elems;  /* next internal node of the tree */

    /* Construct the initial heap, with least frequent element in
     * heap[SMALLEST]. The sons of heap[n] are heap[2*n] and heap[2*n+1].
     * heap[0] is not used.
     */
    heap_len = 0; heap_max = HEAP_SIZE;    /* (T13) */

    for (n = 0; n < elems; n++) {
        if (trees[tree + n].freq != 0) {    /* (T9) */
            heap_len++;                     /* (T13) */
            heap[heap_len] = max_code = n;
            depth[n] = 0;
        } else {
            trees[tree + n].len = 0;        /* (T9) */
        }
    }

    /* The pkzip format requires that at least one distance code exists,
     * and that at least one bit should be sent even if there is only one
     * possible code. So to avoid special checks later on we force at least
     * two codes of non zero frequency.
     */
    while (heap_len < 2) {
        int new;                            /* (T13) */
        heap_len++;
        if (max_code < 2) {
            new = heap[heap_len] = ++max_code;
        } else {
            new = heap[heap_len] = 0;
        }
        trees[tree + new].freq = 1;         /* (T9) */
        depth[new] = 0;
        opt_len--; if (stree != NO_TREE) static_len -= trees[stree + new].len; /* (T9) */
        /* new is 0 or 1 so it does not have extra bits */
    }
    descs[desc].max_code = max_code;        /* (T9) */

    /* The elements heap[heap_len/2+1 .. heap_len] are leaves of the tree,
     * establish sub-heaps of increasing lengths:
     */
    for (n = heap_len/2; n >= 1; n--) pqdownheap(tree, n);

    /* Construct the Huffman tree by repeatedly combining the least two
     * frequent nodes.
     */
    do {
        pqremove(tree, n);   /* n = node of least frequency */
        m = heap[SMALLEST];  /* m = node of next least frequency */

        /* keep the nodes sorted by frequency (T13) */
        heap_max--; heap[heap_max] = n;
        heap_max--; heap[heap_max] = m;

        /* Create a new node father of n and m (T9) */
        trees[tree + node].freq = trees[tree + n].freq + trees[tree + m].freq;
        depth[node] = (uch) (MAX(depth[n], depth[m]) + 1);
        trees[tree + n].dad = trees[tree + m].dad = (ush)node;    /* (T9) */
        /* and insert the new node in the heap */
        heap[SMALLEST] = node++;
        pqdownheap(tree, SMALLEST);

    } while (heap_len >= 2);

    heap_max--; heap[heap_max] = heap[SMALLEST];    /* (T13) */

    /* At this point, the fields freq and dad are set. We can now
     * generate the bit lengths.
     */
    gen_bitlen (desc);

    /* The field len is now set, we can generate the bit codes */
    gen_codes (tree, max_code);
}

/* ===========================================================================
 * Scan a literal or distance tree to determine the frequencies of the codes
 * in the bit length tree. Updates opt_len to take into account the repeat
 * counts. (The contribution of the bit length codes will be added later
 * during the construction of bl_tree.)
 * TREE is the tree to be scanned.
 * MAX_CODE is its largest code of non zero frequency.
 */
static void
scan_tree (int tree, int max_code)    /* (T9) */
{
    int n;                     /* iterates over all tree elements */
    int prevlen = -1;          /* last emitted length */
    int curlen;                /* length of current code */
    int nextlen = trees[tree + 0].len; /* length of next code (T9) */
    int count = 0;             /* repeat count of the current code */
    int max_count = 7;         /* max repeat count */
    int min_count = 4;         /* min repeat count */

    if (nextlen == 0) { max_count = 138; min_count = 3; }      /* (T13) */
    trees[tree + max_code+1].len = (ush)0xffff; /* guard (T9) */

    for (n = 0; n <= max_code; n++) {
        curlen = nextlen; nextlen = trees[tree + n+1].len;      /* (T9) */
        if (++count < max_count && curlen == nextlen) {
            continue;
        } else if (count < min_count) {
            trees[BL_TREE + curlen].freq += count;              /* (T9) */
        } else if (curlen != 0) {
            if (curlen != prevlen) trees[BL_TREE + curlen].freq++; /* (T9) */
            trees[BL_TREE + REP_3_6].freq++;                    /* (T9) */
        } else if (count <= 10) {
            trees[BL_TREE + REPZ_3_10].freq++;                  /* (T9) */
        } else {
            trees[BL_TREE + REPZ_11_138].freq++;                /* (T9) */
        }
        count = 0; prevlen = curlen;
        if (nextlen == 0) {
            max_count = 138; min_count = 3;     /* (T13) */
        } else if (curlen == nextlen) {
            max_count = 6; min_count = 3;       /* (T13) */
        } else {
            max_count = 7; min_count = 4;       /* (T13) */
        }
    }
}

/* ===========================================================================
 * Send a literal or distance tree in compressed form, using the codes in
 * bl_tree.
 * TREE is the tree to be scanned.
 * MAX_CODE is its largest code of non zero frequency.
 */
static void
send_tree (int tree, int max_code)    /* (T9) */
{
    int n;                     /* iterates over all tree elements */
    int prevlen = -1;          /* last emitted length */
    int curlen;                /* length of current code */
    int nextlen = trees[tree + 0].len; /* length of next code (T9) */
    int count = 0;             /* repeat count of the current code */
    int max_count = 7;         /* max repeat count */
    int min_count = 4;         /* min repeat count */

    /* tree[max_code+1].Len = -1; */  /* guard already set */
    if (nextlen == 0) { max_count = 138; min_count = 3; }      /* (T13) */

    for (n = 0; n <= max_code; n++) {
        curlen = nextlen; nextlen = trees[tree + n+1].len;      /* (T9) */
        if (++count < max_count && curlen == nextlen) {
            continue;
        } else if (count < min_count) {
            do { send_code(curlen, BL_TREE); } while (--count != 0); /* (T9) */

        } else if (curlen != 0) {
            if (curlen != prevlen) {
                send_code(curlen, BL_TREE); count--;    /* (T9) */
            }
            send_code(REP_3_6, BL_TREE); send_bits(count-3, 2);   /* (T9) */

        } else if (count <= 10) {
            send_code(REPZ_3_10, BL_TREE); send_bits(count-3, 3); /* (T9) */

        } else {
            send_code(REPZ_11_138, BL_TREE); send_bits(count-11, 7); /* (T9) */
        }
        count = 0; prevlen = curlen;
        if (nextlen == 0) {
            max_count = 138; min_count = 3;     /* (T13) */
        } else if (curlen == nextlen) {
            max_count = 6; min_count = 3;       /* (T13) */
        } else {
            max_count = 7; min_count = 4;       /* (T13) */
        }
    }
}

/* ===========================================================================
 * Construct the Huffman tree for the bit lengths and return the index in
 * bl_order of the last bit length code to send.
 */
static int
build_bl_tree ()
{
    int max_blindex;  /* index of last bit length code of non zero freq */

    /* Determine the bit length frequencies for literal and distance trees */
    scan_tree (DYN_LTREE, descs[L_DESC].max_code);    /* (T9) */
    scan_tree (DYN_DTREE, descs[D_DESC].max_code);

    /* Build the bit length tree: */
    build_tree (BL_DESC);    /* (T9) */
    /* opt_len now includes the length of the tree representations, except
     * the lengths of the bit lengths codes and the 5+5+4 bits for the counts.
     */

    /* Determine the number of bit length codes to send. The pkzip format
     * requires that at least 4 bit length codes be sent. (appnote.txt says
     * 3 but the actual value used is 4.)
     */
    for (max_blindex = BL_CODES-1; max_blindex >= 3; max_blindex--) {
        if (trees[BL_TREE + bl_order[max_blindex]].len != 0) break; /* (T9) */
    }
    /* Update opt_len to include the bit length tree and counts */
    opt_len += 3*(max_blindex+1) + 5+5+4;

    return max_blindex;
}

/* ===========================================================================
 * Send the header for a block using dynamic Huffman trees: the counts, the
 * lengths of the bit length codes, the literal tree and the distance tree.
 * IN assertion: lcodes >= 257, dcodes >= 1, blcodes >= 4.
 * LCODES, DCODES and BLCODES are the number of codes for each tree.
 */
static void
send_all_trees (int lcodes, int dcodes, int blcodes)
{
    int rank;                    /* index in bl_order */

    send_bits(lcodes-257, 5); /* not +255 as stated in appnote.txt */
    send_bits(dcodes-1,   5);
    send_bits(blcodes-4,  4); /* not -3 as stated in appnote.txt */
    for (rank = 0; rank < blcodes; rank++) {
        send_bits(trees[BL_TREE + bl_order[rank]].len, 3);  /* (T9) */
    }

    send_tree (DYN_LTREE, lcodes-1); /* send the literal tree (T9) */

    send_tree (DYN_DTREE, dcodes-1); /* send the distance tree (T9) */
}

/* ===========================================================================
 * Determine the best encoding for the current block: dynamic trees, static
 * trees or store, and output the encoded block to the zip file. This function
 * returns the total compressed length for the file so far.
 * BUF is the input block, or NULL if too old.
 * (T9: BUF is an index into window, or -1 for NULL.)
 * STORED_LEN is BUF's length.
 * PAD means pad output to byte boundary.
 * EOF means this is the last block for a file.
 */
off_t
flush_block (long buf, ulg stored_len, int pad, int eof)    /* (T9) */
{
    ulg opt_lenb, static_lenb; /* opt_len and static_len in bytes */
    int max_blindex;  /* index of last bit length code of non zero freq */

    flag_buf[last_flags] = flags; /* Save the flags for the last 8 items */

    /* (T1) set_file_type omitted */

    /* Construct the literal and distance trees */
    build_tree (L_DESC);    /* (T9) */

    build_tree (D_DESC);    /* (T9) */
    /* At this point, opt_len and static_len are the total bit lengths of
     * the compressed block data, excluding the tree representations.
     */

    /* Build the bit length tree for the above two trees, and get the index
     * in bl_order of the last bit length code to send.
     */
    max_blindex = build_bl_tree();

    /* Determine the best encoding. Compute first the block length in bytes */
    opt_lenb = (opt_len+3+7)>>3;
    static_lenb = (static_len+3+7)>>3;
    /* (T1) input_len omitted */

    if (static_lenb <= opt_lenb) opt_lenb = static_lenb;

    /* If compression failed and this is the first and last block,
     * and if we can seek through the zip file (to rewrite the local header),
     * the whole file is transformed into a stored file:
     */
    if (stored_len <= opt_lenb && eof && compressed_len == 0L && seekable()) {
        /* Since LIT_BUFSIZE <= 2*WSIZE, the input data must be there: */
        if (buf == -1)          /* (T9) */
          gzip_error ();        /* (T14) */

        copy_block(buf, (unsigned)stored_len, 0); /* without header */
        compressed_len = stored_len << 3;
        /* (T1) *file_method = STORED omitted */

    } else if (stored_len+4 <= opt_lenb && buf != -1) {    /* (T9) */
                       /* 4: two words for the lengths */
        /* The test buf != NULL is only necessary if LIT_BUFSIZE > WSIZE.
         * Otherwise we can't have processed more than WSIZE input bytes since
         * the last block flush, because compression would have been
         * successful. If LIT_BUFSIZE <= WSIZE, it is never too late to
         * transform a block into a stored block.
         */
        send_bits((STORED_BLOCK<<1)+eof, 3);  /* send block type */
        compressed_len = (compressed_len + 3 + 7) & ~7L;
        compressed_len += (stored_len + 4) << 3;

        copy_block(buf, (unsigned)stored_len, 1); /* with header */

    } else if (static_lenb == opt_lenb) {
        send_bits((STATIC_TREES<<1)+eof, 3);
        compress_block (STATIC_LTREE, STATIC_DTREE);    /* (T9) */
        compressed_len += 3 + static_len;
    } else {
        send_bits((DYN_TREES<<1)+eof, 3);
        send_all_trees(descs[L_DESC].max_code+1, descs[D_DESC].max_code+1,
                       max_blindex+1);                  /* (T9) */
        compress_block (DYN_LTREE, DYN_DTREE);          /* (T9) */
        compressed_len += 3 + opt_len;
    }
    init_block();

    if (eof) {
        bi_windup();
        compressed_len += 7;  /* align on byte boundary */
    } else if (pad && (compressed_len % 8) != 0) {
        send_bits((STORED_BLOCK<<1)+eof, 3);  /* send block type */
        compressed_len = (compressed_len + 3 + 7) & ~7L;
        copy_block(buf, 0, 1); /* with header */
    }

    return compressed_len >> 3;
}

/* ===========================================================================
 * Save the match info and tally the frequency counts. Return true if
 * the current block must be flushed.
 * DIST is the distance of matched string.
 * LC is match length - MIN_MATCH or unmatched char (if DIST==0).
 */
int
ct_tally (int dist, int lc)
{
    l_buf[last_lit] = (uch)lc; last_lit++;      /* (T13) */
    if (dist == 0) {
        /* lc is the unmatched char */
        trees[DYN_LTREE + lc].freq++;           /* (T9) */
    } else {
        /* Here, lc is the match length - MIN_MATCH */
        dist--;             /* dist = match distance - 1 */

        trees[DYN_LTREE + length_code[lc]+LITERALS+1].freq++;  /* (T9) */
        trees[DYN_DTREE + d_code(dist)].freq++;

        d_buf[last_dist] = (ush)dist; last_dist++;     /* (T13) */
        flags |= flag_bit;
    }
    flag_bit <<= 1;

    /* Output the flags if they fill a byte: */
    if ((last_lit & 7) == 0) {
        flag_buf[last_flags] = flags; last_flags++;     /* (T13) */
        flags = 0; flag_bit = 1;                        /* (T13) */
    }
    /* Try to guess if it is profitable to stop the current block here */
    if (level > 2 && (last_lit & 0xfff) == 0) {
        /* Compute an upper bound for the compressed length */
        ulg out_length = (ulg)last_lit*8L;
        ulg in_length = (ulg)strstart-block_start;
        int dcode;
        for (dcode = 0; dcode < D_CODES; dcode++) {
            out_length += (ulg)trees[DYN_DTREE + dcode].freq    /* (T9) */
                          *(5L+extra_dbits[dcode]);
        }
        out_length >>= 3;
        if (last_dist < last_lit/2 && out_length < in_length/2) return 1;
    }
    return (last_lit == LIT_BUFSIZE-1 || last_dist == DIST_BUFSIZE);
    /* We avoid equality with LIT_BUFSIZE because of wraparound at 64K
     * on 16 bit machines and because stored blocks are restricted to
     * 64K-1 bytes.
     */
}

/* ===========================================================================
 * Send the block data compressed using the given Huffman trees
 * LTREE is the literal tree, DTREE the distance tree.
 */
static void
compress_block (int ltree, int dtree)    /* (T9) */
{
    unsigned dist;      /* distance of matched string */
    int lc;             /* match length or unmatched char (if dist == 0) */
    unsigned lx = 0;    /* running index in l_buf */
    unsigned dx = 0;    /* running index in d_buf */
    unsigned fx = 0;    /* running index in flag_buf */
    uch flag = 0;       /* current flags */
    unsigned code;      /* the code to send */
    int extra;          /* number of extra bits to send */

    if (last_lit != 0) do {
        if ((lx & 7) == 0) flag = flag_buf[fx++];
        lc = l_buf[lx++];
        if ((flag & 1) == 0) {
            send_code(lc, ltree); /* send a literal byte */
        } else {
            /* Here, lc is the match length - MIN_MATCH */
            code = length_code[lc];
            send_code(code+LITERALS+1, ltree); /* send the length code */
            extra = extra_lbits[code];
            if (extra != 0) {
                lc -= base_length[code];
                send_bits(lc, extra);        /* send the extra length bits */
            }
            dist = d_buf[dx++];
            /* Here, dist is the match distance - 1 */
            code = d_code(dist);

            send_code(code, dtree);       /* send the distance code */
            extra = extra_dbits[code];
            if (extra != 0) {
                dist -= base_dist[code];
                send_bits(dist, extra);   /* send the extra distance bits */
            }
        } /* literal or match pair ? */
        flag >>= 1;
    } while (lx < last_lit);

    send_code(END_BLOCK, ltree);
}

/* (T1) set_file_type omitted */
