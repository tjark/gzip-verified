/* unzip.c -- decompress files in gzip or pkzip format.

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
   with Isabelle/AutoCorres2: unzip of Gzip 1.15's unzip.c for the gzip
   format, changed as described in gzip.h, (T1) to (T16); the code marks
   each change with its number.  */

/*
 * The code in this file is derived from the file funzip.c written
 * and put in the public domain by Mark Adler.
 */

/*
   This version can extract files in gzip or pkzip format.
   For the latter, only the first entry is extracted, and it has to be
   either deflated or stored.
   (T1: here only the gzip format.)
 */

/* (T3) #include <config.h> omitted */
#include "tailor.h"
#include "gzip.h"

/* PKZIP header definitions */
#define SPNSIG 0x08074b50L      /* spanned zip file segment marker */
#define ONESIG 0x30304b50L      /* was spanned but re-marked as one segment */
#define Z64SIG 0x06064b50L      /* zip64 end record */
#define ENDSIG 0x06054b50L      /* end record */
#define DATSIG 0x08074b50L      /* data descriptor (yes, same as span sig) */
#define LOCSIG 0x04034b50L      /* local header */
#define LOCFLG 6                /* offset of bit flag */
#define  CRPFLG 1               /*  bit for encrypted entry */
#define  EXTFLG 8               /*  bit for extended local header */
#define LOCHOW 8                /* offset of compression method */
/* #define LOCTIM 10               UNUSED file mod time */
#define LOCCRC 14               /* offset of crc */
#define LOCSIZ 18               /* offset of compressed size */
#define LOCLEN 22               /* offset of uncompressed length */
#define LOCFIL 26               /* offset of file name field length */
#define LOCEXT 28               /* offset of extra field length */
#define LOCHDR 30               /* size of local header, including sig */
#define EXTHDR 24               /* Max size of data descriptor, incl. sig.  */

/* (T1) L8, unzip_crc, pkzip, ext_header, bad_zipfile and check_zipfile
   omitted; orig_crc and orig_len are locals of unzip_member.  */

/* ===========================================================================
 * Unzip in to out.  This routine works on both gzip and pkzip files.
 * (T1: here unzip_member, for one member of the gzip format: inflate, and
 * check the trailer.  The member loop of gzip.c's treat_stdin is unzip
 * below.)
 *
 * IN assertions: the buffer inbuf contains already the beginning of
 *   the compressed data, from offsets inptr to insize-1 included.
 *   The magic header has already been checked. The output buffer is cleared.
 *
 * Returns OK (0); the error code of gzip_inflate (1, 2: invalid data;
 * 3: out of table memory), where gzip exits; 4 if the input ends too
 * early (gzip: "unexpected end of file", T6); or ERROR (1) for a crc
 * or length error (T5).
 */
static int
unzip_member (void)
{
    off_t orig_bytes_out = bytes_out;
    int n;                  /* Number of bytes in buf.  */
    uch buf[EXTHDR];        /* extended local header */
    int err = OK;
    ulg orig_crc;           /* (T1) CRC from the trailer; static in gzip */
    ulg orig_len;           /* (T1) length from the trailer; static in gzip */

    /* (T5) ifd = in; ofd = out; omitted */

    updcrc(NULL, 0);           /* initialize crc */

    /* Decompress */
    {                          /* (T1) method is DEFLATED */

        int res = gzip_inflate ();

        if (src_eof)           /* (T6) */
            return 4;
        /* (T5) gzip exits here if res != 0: xalloc_die for 3, gzip_error
           ("invalid compressed data--format violated") otherwise.  */
        if (res != 0)
            return res;

    }
    /* (T1) STORED entries of pkzip files omitted */

    /* Uncompressed data CRC and length.  */
    ulg crc = getcrc ();
    off_t len = bytes_out - orig_bytes_out;

    /* (T1) the branch if (ext_header) (zip data descriptor) omitted */
      {                                 /* (T1) its else branch */
        /* Check crc and length in the gzip trailer or zip local header.  */
          {                             /* (T1) if (!pkzip) */
            /* crc32 (see algorithm.doc)
               Uncompressed input size modulo 2^32.  */
            for (n = 0; n < 8; n++)
              buf[n] = (uch) get_byte (); /* May cause an error if EOF.  */
            if (src_eof)                /* (T6) */
              return 4;
            orig_crc = LG (buf, 0);     /* (T10) */
            orig_len = LG (buf, 4);     /* (T10) */
            len &= 0xffffffff;          /* compare modulo 2^32 */
          }
        n = 0;

        /* Validate decompression */
        if (orig_crc != crc)
          {
            /* (T1) gzip: "invalid compressed data--crc error" */
            err = ERROR;
          }
        if ((off_t) orig_len != len)
          {
            /* (T1) gzip: "invalid compressed data--length error" */
            err = ERROR;
          }
    }

    /* (T1) check for more entries in a pkzip file omitted */

    /* (T5) gzip sets exit_code and, unless testing, exits (abort_gzip) if
       err != OK.  */
    return err;
}

/* (T1) The member loop of gzip.c's treat_stdin, for gzip -dc
 * (decompress and to_stdout):
 *
 * Decompress the gzip file in[0..n) into out[0..cap) (T5): read the
 * header of the first member (get_method), and decompress member after
 * member until the input ends or only trailing garbage or zero bytes
 * follow.  Returns OK (0); -1 if a header is not supported (gzip: "not in
 * gzip format" and others); the error code of unzip_member; or 4 if the
 * input ends too early (gzip: "unexpected end of file", T6).
 */
int
unzip (const uch *in, ulg n, uch *out, ulg cap, struct gz_work *work)
{
    /* (T8) */
    inbuf = work->inbuf;
    window = work->window;
    huft_pool = work->huft_pool;
    hdr = work->hdr;

    /* (T5) */
    src = in;
    src_len = n;
    src_pos = 0;
    src_eof = 0;
    dst = out;
    dst_cap = cap;
    gz_dst_len = 0;
    gz_dst_overflow = 0;

    /* clear_bufs(): clear input and output buffers (T5, T13) */
    outcnt = 0;
    insize = 0;
    inptr = 0;
    bytes_in = 0;
    bytes_out = 0;

    {
        int method = get_method (true);  /* (T1) local; gzip: get_method (ifd, true) */
        if (src_eof)                  /* gzip exits on reading past the end (T6) */
            return 4;
        if (method < 0)
            return -1;                /* (T5) gzip: do_exit(exit_code) */
    }

    /* Actually do the compression/decompression. Loop over zipped members.
     */
    for (;;) {
        int res = unzip_member ();    /* (T1) work (STDIN_FILENO, STDOUT_FILENO) */
        if (res != OK)
            return res;

        if (input_eof ())
          break;

        {
            int method = get_method (false);  /* (T1) */
            if (src_eof)                  /* (T6) */
                return 4;
            if (method == -1)
                return -1;
            /* (T5) gzip returns here; its exit status is 2 for trailing
               garbage (WARN) and 0 for trailing zero bytes.  */
            if (method < 0)               /* trailing garbage or zero bytes */
                break;
        }
    }
    return OK;
}
