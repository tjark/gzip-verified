/* deflate.c -- compress data using the deflation algorithm

   Copyright (C) 1999, 2006, 2009-2026 Free Software Foundation, Inc.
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
   with Isabelle/AutoCorres2: Gzip 1.15's deflate.c for compression levels
   1 to 9, changed as described in gzip.h, (T1) to (T18); the code marks
   each change with its number.  */

#include "tailor.h"
#include "gzip.h"

#define HASH_BITS  15

#define HASH_SIZE (unsigned)(1<<HASH_BITS)
#define HASH_MASK (HASH_SIZE-1)
#define WMASK     (WSIZE-1)

#define NIL 0

#define TOO_FAR 4096

#ifndef RSYNC_WIN
#  define RSYNC_WIN 4096
#endif

#define RSYNC_SUM_MATCH(sum) ((sum) % RSYNC_WIN == 0)

typedef ush Pos;
typedef unsigned IPos;

static ulg window_size = (ulg)2*WSIZE;

long block_start;

static unsigned ins_h;

#define H_SHIFT  ((HASH_BITS+MIN_MATCH-1)/MIN_MATCH)

unsigned int near prev_length;

unsigned near strstart;
unsigned near match_start;
static int eofile;
static unsigned lookahead;

unsigned max_chain_length;

static unsigned int max_lazy_match;
#define max_insert_length  max_lazy_match

unsigned good_match;

static ulg rsync_sum;
static ulg rsync_chunk_end;

typedef struct config {
   ush good_length;
   ush max_lazy;
   ush nice_length;
   ush max_chain;
} config;

static int nice_match;

static config configuration_table[10] = {
/*      good lazy nice chain */
/* 0 */ {0,    0,  0,    0},  /* store only */
/* 1 */ {4,    4,  8,    4},  /* maximum speed, no lazy matches */
/* 2 */ {4,    5, 16,    8},
/* 3 */ {4,    6, 32,   32},

/* 4 */ {4,    4, 16,   16},  /* lazy matches */
/* 5 */ {8,   16, 32,   32},
/* 6 */ {8,   16, 128, 128},
/* 7 */ {8,   32, 128, 256},
/* 8 */ {32, 128, 258, 1024},
/* 9 */ {32, 258, 258, 4096}}; /* maximum compression */

static void fill_window (void);
static off_t deflate_fast (void);

#define UPDATE_HASH(h,c) (h = (((h)<<H_SHIFT) ^ (c)) & HASH_MASK)

/* A statement instead of a comma expression (T1) */
#define INSERT_STRING(s, match_head) \
   { UPDATE_HASH(ins_h, window[(s) + MIN_MATCH-1]); \
     prev[(s) & WMASK] = match_head = HEAD(ins_h); \
     HEAD(ins_h) = (s); }

static void lm_init (int pack_level)
{
  register unsigned j;

  if (pack_level < 1 || pack_level > 9) gzip_error ();

  for (j = 0; j < HASH_SIZE; j++) HEAD(j) = 0;   /* memzero (T6) */

  rsync_chunk_end = 0xFFFFFFFFUL;
  rsync_sum = 0;

  max_lazy_match   = configuration_table[pack_level].max_lazy;
  good_match       = configuration_table[pack_level].good_length;
  nice_match       = configuration_table[pack_level].nice_length;
  max_chain_length = configuration_table[pack_level].max_chain;

  strstart = 0;
  block_start = 0L;

#define READ_BUF_SIZE (sizeof (int) <= 2 ? (unsigned) WSIZE : 2 * WSIZE)
  lookahead = read_buf (0, READ_BUF_SIZE);

  if (lookahead == 0 || lookahead == (unsigned)EOF) {
    eofile = 1; lookahead = 0;
    return;
  }
  eofile = 0;
  while (lookahead < MIN_LOOKAHEAD && !eofile) fill_window();

  ins_h = 0;
  for (j=0; j<MIN_MATCH-1; j++) UPDATE_HASH(ins_h, window[j]);
}

/* No side effects in the right operand of && (T1) */
#define MATCH_STEP \
  if (window[++scan] != window[++match]) break;

/* longest_match has a variant for UNALIGNED_OK.  Gzip selects it with #ifdef
   inside the function; here each variant is a function of its own (T17). */

#if defined UNALIGNED_OK || defined GZ_BOTH_MATCHERS
/* *(ush*)(window + i) (T13) */
#define USH_AT(i) ((ush) (window[i] | (window[(i) + 1] << 8)))

/* No side effects in the right operand of && (T1) */
#define MATCH_STEP2 \
  scan += 2; match += 2; if (USH_AT(scan) != USH_AT(match)) break;

static int longest_match_unaligned (IPos cur_match)
{
  unsigned chain_length = max_chain_length;
  register unsigned scan = strstart;
  register unsigned match;
  register int len;
  int best_len = prev_length;
  IPos limit = strstart > (IPos)MAX_DIST ? strstart - (IPos)MAX_DIST : NIL;

  register unsigned strend = strstart + MAX_MATCH - 1;
  register ush scan_start = USH_AT(scan);
  register ush scan_end   = USH_AT(scan + best_len-1);

  if (prev_length >= good_match) {
    chain_length >>= 2;
  }

  do {
    match = cur_match;

    if (USH_AT(match + best_len-1) == scan_end &&
        USH_AT(match)              == scan_start) {

      scan++; match++;

      do {
        MATCH_STEP2 MATCH_STEP2 MATCH_STEP2 MATCH_STEP2
      } while (scan < strend);

      if (window[scan] == window[match]) scan++;

      len = (MAX_MATCH - 1) - (int)(strend - scan);
      scan = strend - (MAX_MATCH-1);

      if (len > best_len) {
        match_start = cur_match;
        best_len = len;
        if (len >= nice_match) break;
        scan_end = USH_AT(scan + best_len-1);
      }
    }
    cur_match = prev[cur_match & WMASK];
    if (cur_match <= limit) break;
  } while (--chain_length != 0);

  return best_len;
}
#endif

#if !defined UNALIGNED_OK || defined GZ_BOTH_MATCHERS
static int longest_match_aligned (IPos cur_match)
{
  unsigned chain_length = max_chain_length;
  register unsigned scan = strstart;
  register unsigned match;
  register int len;
  int best_len = prev_length;
  IPos limit = strstart > (IPos)MAX_DIST ? strstart - (IPos)MAX_DIST : NIL;

  register unsigned strend = strstart + MAX_MATCH;
  register uch scan_end1  = window[scan + best_len-1];
  register uch scan_end   = window[scan + best_len];

  if (prev_length >= good_match) {
    chain_length >>= 2;
  }

  do {
    match = cur_match;

    if (window[match + best_len]   == scan_end  &&
        window[match + best_len-1] == scan_end1 &&
        window[match]              == window[scan] &&
        window[match + 1]          == window[scan + 1]) {

      scan += 2; match += 2;

      do {
        MATCH_STEP MATCH_STEP MATCH_STEP MATCH_STEP
        MATCH_STEP MATCH_STEP MATCH_STEP MATCH_STEP
      } while (scan < strend);

      len = MAX_MATCH - (int)(strend - scan);
      scan = strend - MAX_MATCH;

      if (len > best_len) {
        match_start = cur_match;
        best_len = len;
        if (len >= nice_match) break;
        scan_end1  = window[scan + best_len-1];
        scan_end   = window[scan + best_len];
      }
    }
    cur_match = prev[cur_match & WMASK];
    if (cur_match <= limit) break;
  } while (--chain_length != 0);

  return best_len;
}
#endif

#ifdef GZ_BOTH_MATCHERS
/* For the verification (gzip_all.c), both variants are compiled, and
   longest_match calls the one that unaligned_ok selects (T17). */
static int unaligned_ok;

void set_unaligned_ok (int u)
{
  unaligned_ok = u;
}

static int longest_match (IPos cur_match)
{
  if (unaligned_ok) return longest_match_unaligned (cur_match);
  return longest_match_aligned (cur_match);
}
#elif defined UNALIGNED_OK
#  define longest_match longest_match_unaligned
#else
#  define longest_match longest_match_aligned
#endif

static void fill_window (void)
{
  register unsigned n, m;
  unsigned more = (unsigned)(window_size - (ulg)lookahead - (ulg)strstart);

  if ((unsigned) EOF <= more) {
    more = (unsigned) EOF - 1;
  } else if (strstart >= WSIZE+MAX_DIST) {
    for (n = 0; n < WSIZE; n++) window[n] = window[n + WSIZE];   /* memcpy (T6) */
    match_start -= WSIZE;
    strstart    -= WSIZE;
    if (rsync_chunk_end != 0xFFFFFFFFUL)
      rsync_chunk_end -= WSIZE;

    block_start -= (long) WSIZE;

    for (n = 0; n < HASH_SIZE; n++) {
      m = HEAD(n);
      HEAD(n) = (Pos)(m >= WSIZE ? m-WSIZE : NIL);
    }
    for (n = 0; n < WSIZE; n++) {
      m = prev[n];
      prev[n] = (Pos)(m >= WSIZE ? m-WSIZE : NIL);
    }
    more += WSIZE;
  }
  if (!eofile) {
    n = read_buf(strstart+lookahead, more);
    if (n == 0 || n == (unsigned)EOF) {
      eofile = 1;
      for (m = 0; m < MIN_MATCH - 1; m++)            /* memzero (T6) */
        window[strstart + lookahead + m] = 0;
    } else {
      lookahead += n;
    }
  }
}

static void rsync_roll (unsigned int start, unsigned int num)
{
  unsigned i;

  if (start < RSYNC_WIN) {
    for (i = start; i < RSYNC_WIN; i++) {
      if (i == start + num)
        return;
      rsync_sum += (ulg)window[i];
    }
    num -= (RSYNC_WIN - start);
    start = RSYNC_WIN;
  }

  for (i = start; i < start+num; i++) {
    rsync_sum += (ulg)window[i];
    rsync_sum -= (ulg)window[i - RSYNC_WIN];
    if (rsync_chunk_end == 0xFFFFFFFFUL && RSYNC_SUM_MATCH(rsync_sum))
      rsync_chunk_end = i;
  }
}

#define RSYNC_ROLL(s, n) \
   do { if (rsync) rsync_roll((s), (n)); } while(0)

#define FLUSH_BLOCK(eof) \
   flush_block(block_start >= 0L ? block_start : -1, \
               (long)strstart - block_start, flush-1, (eof))

static off_t deflate_fast (void)
{
  IPos hash_head;
  int flush = 0;
  unsigned match_length = 0;

  prev_length = MIN_MATCH-1;
  while (lookahead != 0) {
    INSERT_STRING(strstart, hash_head);

    if (hash_head != NIL && strstart - hash_head <= MAX_DIST
        && strstart <= window_size - MIN_LOOKAHEAD) {
      match_length = longest_match (hash_head);
      if (match_length > lookahead) match_length = lookahead;
    }
    if (match_length >= MIN_MATCH) {
      flush = ct_tally(strstart-match_start, match_length - MIN_MATCH);

      lookahead -= match_length;

      RSYNC_ROLL(strstart, match_length);
      if (match_length <= max_insert_length) {
        match_length--;
        do {
          strstart++;
          INSERT_STRING(strstart, hash_head);
        } while (--match_length != 0);
        strstart++;
      } else {
        strstart += match_length;
        match_length = 0;
        ins_h = window[strstart];
        UPDATE_HASH(ins_h, window[strstart+1]);
      }
    } else {
      flush = ct_tally (0, window[strstart]);
      RSYNC_ROLL(strstart, 1);
      lookahead--;
      strstart++;
    }
    if (rsync && strstart > rsync_chunk_end) {
      rsync_chunk_end = 0xFFFFFFFFUL;
      flush = 2;
    }
    if (flush) { FLUSH_BLOCK(0); block_start = strstart; }

    while (lookahead < MIN_LOOKAHEAD && !eofile) fill_window();
  }
  return FLUSH_BLOCK(1);
}

off_t gzip_deflate (int pack_level)
{
  IPos hash_head;
  IPos prev_match;
  int flush = 0;
  int match_available = 0;
  register unsigned match_length = MIN_MATCH-1;

  lm_init (pack_level);
  if (pack_level <= 3)
    return deflate_fast();

  while (lookahead != 0) {
    INSERT_STRING(strstart, hash_head);

    prev_length = match_length; prev_match = match_start;
    match_length = MIN_MATCH-1;

    if (hash_head != NIL && prev_length < max_lazy_match &&
        strstart - hash_head <= MAX_DIST &&
        strstart <= window_size - MIN_LOOKAHEAD) {
      match_length = longest_match (hash_head);
      if (match_length > lookahead) match_length = lookahead;

      if (match_length == MIN_MATCH && strstart-match_start > TOO_FAR){
        match_length--;
      }
    }
    if (prev_length >= MIN_MATCH && match_length <= prev_length) {

      flush = ct_tally(strstart-1-prev_match, prev_length - MIN_MATCH);

      lookahead -= prev_length-1;
      prev_length -= 2;
      RSYNC_ROLL(strstart, prev_length+1);
      do {
        strstart++;
        INSERT_STRING(strstart, hash_head);
        prev_length--;           /* global: not in the condition (T1) */
      } while (prev_length != 0);
      match_available = 0;
      match_length = MIN_MATCH-1;
      strstart++;

      if (rsync && strstart > rsync_chunk_end) {
        rsync_chunk_end = 0xFFFFFFFFUL;
        flush = 2;
      }
      if (flush) { FLUSH_BLOCK(0); block_start = strstart; }
    } else if (match_available) {
      flush = ct_tally (0, window[strstart-1]);
      if (rsync && strstart > rsync_chunk_end) {
        rsync_chunk_end = 0xFFFFFFFFUL;
        flush = 2;
      }
      if (flush) { FLUSH_BLOCK(0); block_start = strstart; }
      RSYNC_ROLL(strstart, 1);
      strstart++;
      lookahead--;
    } else {
      if (rsync && strstart > rsync_chunk_end) {
        rsync_chunk_end = 0xFFFFFFFFUL;
        flush = 2;
        FLUSH_BLOCK(0); block_start = strstart;
      }

      match_available = 1;
      RSYNC_ROLL(strstart, 1);
      strstart++;
      lookahead--;
    }

    while (lookahead < MIN_LOOKAHEAD && !eofile) fill_window();
  }
  if (match_available) ct_tally (0, window[strstart-1]);

  return FLUSH_BLOCK(1);
}
