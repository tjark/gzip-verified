/* util.c -- utility functions for gzip support

   Copyright (C) 1997-1999, 2001-2002, 2006, 2009-2026 Free Software
   Foundation, Inc.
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
   with Isabelle/AutoCorres2: the CRC and the buffer handling of Gzip
   1.15's util.c, with in-memory input and output, changed as described in
   gzip.h, (T1) to (T16); the code marks each change with its number.  */

/* (T3) #include <config.h> omitted */

#include "tailor.h"
#include "gzip.h"

/* (T3) the gnulib and system headers and EPIPE omitted; crc32_update is
   declared in gnulib/crc.h, which gzip.h includes */

/* (T5) In-memory replacement of the file I/O of util.c and zip.c, here
   instead of write_buffer: the input is src[0..src_len), of which
   src[0..src_pos) has been read; src_eof is set when the code reads past
   its end (T6); the output is appended to dst[0..dst_cap), of which
   dst[0..gz_dst_len) has been written; gz_dst_overflow is set when the
   output does not fit.  */

const uch *src;
ulg src_len;
ulg src_pos;
int src_eof;
uch *dst;
ulg dst_cap;
ulg gz_dst_len;
int gz_dst_overflow;

/* (T5) Append the byte c to dst, or set gz_dst_overflow if dst is full.
   Replaces write_buffer and write_buf.  */
static void
write_dst (uch c)
{
    if (gz_dst_len < dst_cap) {
        dst[gz_dst_len] = c;
        gz_dst_len++;
    } else {
        gz_dst_overflow = 1;
    }
}

/* Shift register contents.  */
/* (T10) the CRC is computed by crc32_update of gnulib's crc.c */
static ulg crc = 0L;

/* (T1) copy omitted (zcat of non-gzip input with --force) */

/* ===========================================================================
 * Run a set of bytes through the crc shift register.  If s is a NULL
 * pointer, then initialize the crc shift register contents instead.
 * Return the current crc in either case.
 * S points to N bytes to pump through.
 */
ulg
updcrc (uch const *s, unsigned n)
{
    crc = (s == NULL ? 0 : crc32_update (crc, (const char *) s, n));
    return crc;
}

/* Return a current CRC value.  */
ulg
getcrc ()
{
  return crc;
}

/* (T5) clear_bufs omitted: zip and unzip initialise the buffers */

/* (T14) static_assert ((int) (unsigned) EOF == EOF) omitted */

/* ===========================================================================
 * Fill the input buffer. This is called only when the buffer is empty.
 * EOF_OK is set if EOF acceptable as a result.
 */
int
fill_inbuf (int eof_ok)
{
    /* Read as much as possible */
    /* (T5) from src instead of read_buffer (ifd, ...) */
    insize = 0;
    while (insize < INBUFSIZ && src_pos < src_len) {
        inbuf[insize] = src[src_pos];
        insize++;
        src_pos++;
    }

    if (insize == 0) {
        if (eof_ok) return EOF;
        flush_window();
        /* (T6) instead of errno = 0 and read_error () ("unexpected end of
           file"), which exits: record the end and supply a zero byte */
        src_eof = 1;
        inbuf[0] = 0;
        insize = 1;
    }
    /* (T1) bytes_in += (off_t)insize; omitted */
    inptr = 1;
    return inbuf[0];
}

/* (T5) read_buffer and write_buffer omitted */

/* ===========================================================================
 * Write the output buffer outbuf[0..outcnt-1] and update bytes_out.
 * (used for the compressed data only)
 * (T1: bytes_out is not updated)
 */
void flush_outbuf()
{
    unsigned i;

    if (outcnt == 0) return;

    /* (T5) instead of write_buf (ofd, outbuf, outcnt) */
    for (i = 0; i < outcnt; i++)
        write_dst (outbuf[i]);
    outcnt = 0;
}

/* ===========================================================================
 * Write the output window window[0..outcnt-1] and update crc and bytes_out.
 * (Used for the decompressed data only.)
 */
void flush_window()
{
    unsigned i;

    if (outcnt == 0) return;
    if (src_eof) {         /* (T6) gzip has exited on reading past the end */
        outcnt = 0;
        return;
    }
    updcrc(window, outcnt);

    /* (T5) instead of write_buf (ofd, window, outcnt), which also
       updates bytes_out */
    for (i = 0; i < outcnt; i++)
        write_dst (window[i]);
    bytes_out += (off_t)outcnt;
    outcnt = 0;
}

/* (T5) write_buf omitted */

/* (T5) strlwr and gzip_base_name omitted: the caller of zip supplies the
   file name */

/* (T7) add_envopt omitted (option parsing) */

/* ========================================================================
 * Error handlers.
 */
void
gzip_error (void) /* (T5) loops instead of exiting; (T14) no message */
{
    for (;;)
      ;
}

/* (T1, T5) xalloc_die, warning, read_error, write_err and write_error
   omitted: no files, no messages (see T12, T5, T6 for the errors) */

/* (T1) display_ratio, quotef and quotef_n omitted (messages and
   statistics) */
