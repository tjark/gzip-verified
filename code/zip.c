/* zip.c -- compress files to the gzip or pkzip format

   Copyright (C) 1997-1999, 2006-2007, 2009-2026 Free Software Foundation, Inc.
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
   with Isabelle/AutoCorres2: zip and file_read (here read_buf) of Gzip
   1.15's zip.c, changed as described in gzip.h, (T1) to (T16); the code
   marks each change with its number.  */

/* (T3) #include <config.h> omitted */

#include "tailor.h"
#include "gzip.h"

/* (T1) header_bytes omitted */

/* Speed options for the general purpose bit flag.  */
enum { SLOW = 2, FAST = 4 };

/* ===========================================================================
 * Deflate in to out.
 * IN assertions: the input and output buffers are cleared.
 *   The variables time_stamp and save_orig_name are initialized.
 * 'in' and 'out' are input and output file descriptors.
 * (T5: 'in' is the input buffer in[0..n), 'out' the output buffer
 *   out[0..cap); NAME is the file name to store (NULL for none, as
 *   without save_orig_name) and STAMP the time stamp.
 *   T8: WORK supplies the large buffers.)
 */
int
zip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work,
     const uch *name, ulg stamp)
{
    uch  flags = 0;         /* general purpose bit flags */
    /* (T1) attr omitted (only for set_file_type) */
    ush  deflate_flags = 0; /* pkzip -es, -en or -ex equivalent */

    /* (T8) */
    inbuf = work->inbuf;
    outbuf = work->outbuf;
    d_buf = work->d_buf;
    window = work->window;
    prev = work->prev;

    /* (T5) instead of ifd = in; ofd = out; */
    src = in;
    src_len = n;
    src_pos = 0;
    dst = out;
    dst_cap = cap;
    gz_dst_len = 0;
    gz_dst_overflow = 0;
    outcnt = 0;
    bytes_in = 0; /* (T5) done by clear_bufs (util.c) in Gzip */

    /* Write the header to the gzip file. See algorithm.doc for the format */

    /* (T1) method = DEFLATED; omitted */
    put_byte(0x1f);          /* magic header (T14: GZIP_MAGIC[0]) */
    put_byte(0x8b);          /* (T14: GZIP_MAGIC[1]) */
    put_byte(DEFLATED);      /* compression method */

    if (name != NULL) {      /* (T5) save_orig_name */
        flags |= ORIG_NAME;
    }
    put_byte(flags);         /* general flags */
    /* (T5) the caller computes stamp from time_stamp */
    put_long (stamp);

    /* Write deflated file to zip file */
    updcrc (NULL, 0);

    bi_init();                /* (T5) */
    ct_init();                /* (T1) */
    if (level == 1)
      deflate_flags |= FAST;
    else if (level == 9)
      deflate_flags |= SLOW;

    put_byte((uch)deflate_flags); /* extra flags */
    put_byte(OS_CODE);            /* OS identifier */

    if (name != NULL) {      /* (T5) save_orig_name */
        /* (T5) the caller computes NAME with gzip_base_name (ifname) */
        const uch *p = name; /* Don't save the directory part. */
        do {
            put_byte (*p);
        } while (*p++);
    }
    /* (T1) header_bytes omitted */

    gzip_deflate (level);

    /* (T5) file size check omitted */

    /* Write the crc and uncompressed size */
    put_long (getcrc ());
    put_long((ulg)bytes_in);
    /* (T1) header_bytes omitted */

    flush_outbuf();
    return OK;
}


/* ===========================================================================
 * Read a new buffer from the current input file, perform end-of-line
 * translation, and update the crc and input file size.
 * IN assertion: size >= 2 (for end-of-line translation)
 * (T5: file_read in Gzip, called through the function pointer read_buf;
 *   reads at most size bytes from src into window[w..], T9)
 */
int
read_buf (unsigned w, unsigned size)   /* (T5, T9) file_read in Gzip */
{
    unsigned len = 0;

    /* (T1) Assert omitted */

    /* (T5) instead of read_buffer (ifd, buf, size) and read_error */
    while (len < size && src_pos < src_len) {
        window[w + len] = src[src_pos];
        len++;
        src_pos++;
    }
    if (len == 0) return (int)len;

    updcrc (window + w, len); /* (T9) */
    bytes_in += (off_t)len;
    return (int)len;
}
