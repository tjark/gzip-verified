/* gzip (GNU zip) -- compress files with zip algorithm and 'compress' interface

   Copyright (C) 1999, 2001-2002, 2006-2007, 2009-2026 Free Software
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
   with Isabelle/AutoCorres2: the global variables of Gzip 1.15's gzip.c
   that the code uses, and get_method for the gzip format, changed as
   described in gzip.h, (T1) to (T16); the code marks each change with its
   number.  */

/*
 * The unzip code was written and put in the public domain by Mark Adler.
 * Portions of the lzw code are derived from the public domain 'compress'
 * written by Spencer Thomas, Joe Orost, James Woods, Jim McKie, Steve Davies,
 * Ken Turkowski, Dave Mack and Peter Jannesen.
 *
 * See the license_msg below and the file COPYING for the software license.
 * See the file algorithm.doc for the compression algorithms and file formats.
 */

/* (T1) license_msg and the description of the program's files omitted */

/* (T3) #include <config.h> omitted */

#include "tailor.h"

#include "gzip.h"
/* (T3) lzw.h (BITS is in gzip.h), revision.h, version.h and the gnulib
   and system headers omitted; (T1) definitions for omitted code omitted */

                /* global buffers */

/* With IBM_Z_DFLTCC, DEFLATE COMPRESSION works faster with
   page-aligned input and output buffers, and requires page-aligned
   windows; the alignment requirement is 4096.  On other platforms
   alignment doesn't hurt, and alignment up to 4096 is portable so
   let's do that.  */
#if defined HAVE_C_ALIGNASOF || defined alignas
# define BUFFER_ALIGNED alignas (4096)
#else
/* (T14) Gzip defines BUFFER_ALIGNED as an empty comment, which the C parser
   would read as an annotation (a comment that starts with two asterisks) */
# define BUFFER_ALIGNED
#endif
DECLARE(uch BUFFER_ALIGNED, inbuf,  INBUFSIZ +INBUF_EXTRA);
DECLARE(uch BUFFER_ALIGNED, outbuf, OUTBUFSIZ+OUTBUF_EXTRA);
DECLARE(ush, d_buf,  DIST_BUFSIZE);
DECLARE(uch BUFFER_ALIGNED, window, 2L*WSIZE);
#ifndef MAXSEG_64K
    DECLARE(ush, tab_prefix, 1L<<BITS);
#else
    DECLARE(ush, tab_prefix0, 1L<<(BITS-1));
    DECLARE(ush, tab_prefix1, 1L<<(BITS-1));
#endif
/* (T8) DECLARE of DYN_ALLOC: pointers to the caller's buffers, which zip
   and unzip set; huft_pool[HUFT_POOL] has its pointer in inflate.c (T12) */

                /* local variables */

/* (T1) option and file variables omitted */
#ifndef DEBUG
static
#endif
       int verbose = 0;      /* be verbose (-v) */
       int level = 6;        /* compression level */
       int exit_code = OK;   /* program exit code */

/* (T7) gzip's option parsing in main: case '1' .. '9': level = optc - '0' */
void set_level (int n)
{
  level = n;
}

off_t bytes_in;             /* number of input bytes */
off_t bytes_out;            /* number of output bytes */
unsigned insize;           /* valid bytes in inbuf */
unsigned inptr;            /* index of next byte to be processed in inbuf */
unsigned outcnt;           /* bytes in output buffer */
int rsync = 0;             /* make rsyncable chunks */

/* (T7) gzip's option parsing in main: case RSYNCABLE_OPTION: rsync = 1 */
void set_rsync (int r)
{
  rsync = r;
}

/* (T10) magic[0..9], lenbuf[0..1] = hdr[10..11] of get_method and c =
   hdr[12] of discard_input_bytes */
uch *hdr;

/* (T3, T13) get_byte() of gzip.h as a function */
uch get_byte (void)
{
  uch c;
  if (inptr < insize) {
    c = inbuf[inptr];
    inptr++;
  } else {
    c = (uch) fill_inbuf (0);
  }
  return c;
}

/* (T3, T13) try_byte() of gzip.h as a function */
int try_byte (void)
{
  int c;
  if (inptr < insize) {
    c = inbuf[inptr];
    inptr++;
  } else {
    c = fill_inbuf (1);
  }
  return c;
}

/* (T1) help, license, version, progerror and main omitted */

/* Return nonzero when at end of file on input.  */
int                                     /* (T3) static in gzip */
input_eof ()
{
  /* (T1) if (!decompress || last_member) return 1; omitted: always
     decompressing, and last_member is 0 for the gzip format */

  if (inptr == insize)
    {
      if (insize != INBUFSIZ || fill_inbuf (1) == EOF)
        return 1;

      /* Unget the char that fill_inbuf got.  */
      inptr = 0;
    }

  return 0;
}

/* (T1) get_input_size_and_time omitted; the member loop of treat_stdin
   is unzip in unzip.c; treat_file, create_outfile, get_suffix,
   open_input_file and make_ofname omitted */

/* Discard NBYTES input bytes from the input, or up through the next
   zero byte if NBYTES == (size_t) -1.  If FLAGS say that the header
   CRC should be computed, update the CRC accordingly.  */
static void
discard_input_bytes (size_t nbytes, unsigned int flags)
{
  while (nbytes != 0)
    {
      uch c = get_byte ();
      hdr[12] = c;             /* (T10) */
      if (flags & HEADER_CRC)
        updcrc (hdr + 12, 1);  /* (T10) &c in gzip */
      if (nbytes != (size_t) -1)
        nbytes--;
      else if (! c)
        break;
    }
}

/* ========================================================================
 * Check the magic number of the input file and update ofname if an
 * original name was given and to_stdout is not set.
 * Return the compression method, -1 for error, -2 for warning.
 * Set inptr to the offset of the next byte to be processed.
 * Updates time_stamp if there is one and neither -m nor -n is used.
 * This function may be called repeatedly for an input file consisting
 * of several contiguous gzip'ed members.
 * 'in' is the input file descriptor; 'first' is true for first call on 'in'.
 * IN assertions: there is at least one remaining compressed member.
 *   If the member is a zip file, it must be the only one.
 *
 * (T1) Here for the gzip format, without --force and --list, and as for
 * gzip -dc: ofname and time_stamp are not updated.  There is no 'in';
 * FIRST is nonzero for the first member, and replaces part_nb == 1.
 * After the first member, -2 is returned for trailing garbage and -3 for
 * trailing zero bytes.  -1 is returned where gzip -d would decompress a
 * zip file (first member only) or a pack, compress or lzh file.
 */
int                                     /* (T3) static in gzip */
get_method (bool first)                 /* (T1) no in */
{
    uch flags;     /* compression flags */
    /* (T10) magic[10] is hdr[0..9]; (T1) imagic0 omitted (no --force) */
    int imagic1;   /* like magic[1], but can represent EOF */
    ulg stamp;     /* timestamp */
    int method;    /* (T1) a global in gzip */

    /* (T1) the branch for --force and --stdout omitted */
    hdr[0] = get_byte ();          /* (T10) */
    if (hdr[0]) {                  /* (T10) */
        hdr[1] = get_byte ();
        imagic1 = 0; /* avoid lint warning */
    } else {
        imagic1 = try_byte ();
        hdr[1] = imagic1;
    }
    method = -1;                 /* unknown yet */
    /* (T1) part_nb, header_bytes and last_member omitted */

    if ((hdr[0] == 0x1f && hdr[1] == 0x8b)      /* GZIP_MAGIC (T4, T13) */
        || (hdr[0] == 0x1f && hdr[1] == 0x9e)) { /* OLD_GZIP_MAGIC */

        method = get_byte();
        if (method != DEFLATED) {
            /* (T1) gzip: "unknown method %d -- not supported" */
            exit_code = ERROR;
            return -1;
        }
        /* (T1) work = unzip; omitted */
        flags  = (uch)get_byte();

        if ((flags & ENCRYPTED) != 0) {
            /* (T1) gzip: "is encrypted -- not supported" */
            exit_code = ERROR;
            return -1;
        }
        if ((flags & RESERVED) != 0) {
            /* (T1) gzip: "has flags 0x%x -- not supported" */
            exit_code = ERROR;
            return -1;        /* (T1) no --force: if (force <= 1) */
        }
        stamp  = (ulg)get_byte();
        stamp |= ((ulg)get_byte()) << 8;
        stamp |= ((ulg)get_byte()) << 16;
        stamp |= ((ulg)get_byte()) << 24;
        /* (T1) time_stamp omitted */

        hdr[8] = get_byte ();  /* Ignore extra flags.  */ /* (T10) */
        hdr[9] = get_byte ();  /* Ignore OS type.  */

        if (flags & HEADER_CRC)
          {
            hdr[2] = DEFLATED;     /* (T10) */
            hdr[3] = flags;
            hdr[4] = stamp & 0xff;
            hdr[5] = (stamp >> 8) & 0xff;
            hdr[6] = (stamp >> 16) & 0xff;
            hdr[7] = stamp >> 24;
            updcrc (NULL, 0);
            updcrc (hdr, 10);
          }

        if ((flags & EXTRA_FIELD) != 0) {
            /* (T10, T13) lenbuf[0..1] is hdr[10..11] */
            unsigned int len;
            hdr[10] = get_byte ();
            len = hdr[10];
            hdr[11] = get_byte ();
            len |= hdr[11] << 8;
            /* (T1) verbose omitted */
            if (flags & HEADER_CRC)
              updcrc (hdr + 10, 2);
            discard_input_bytes (len, flags);
        }

        /* FIXME: It is not clear whether this code is doing the right thing.
           Should it get the original file name if it was truncated?
           Should it check save_orig_name?  */
        if ((flags & ORIG_NAME) != 0) {
            /* Discard the old name (T1: always, as for gzip -dc) */
            discard_input_bytes (-1, flags);
        } /* ORIG_NAME */

        /* Discard file comment if any */
        if ((flags & COMMENT) != 0) {
            discard_input_bytes (-1, flags);
        }

        if (flags & HEADER_CRC)
          {
            unsigned int crc16 = updcrc (hdr, 0) & 0xffff;   /* (T10) */
            unsigned int header16 = get_byte ();
            header16 |= ((unsigned int) get_byte ()) << 8;
            if (header16 != crc16)
              {
                /* (T1) gzip: "header checksum 0x%04x != computed
                   checksum 0x%04x" */
                exit_code = ERROR;
                return -1;    /* (T1) no --force: if (force <= 1) */
              }
          }

        /* (T1) header_bytes omitted */

    } else if (hdr[0] == 0x1f
               && (hdr[1] == 0x1e || hdr[1] == 0x9d || hdr[1] == 0xa0)) {
        /* (T1, T4, T13) PACK_MAGIC, LZW_MAGIC, LZH_MAGIC: gzip -d decompresses
           such a member with unpack, unlzw or unlzh, which are omitted;
           PKZIP_MAGIC (check_zipfile) and --force omitted */
        return -1;
    }
    if (method >= 0) return method;

    if (first) {                   /* (T1) part_nb == 1 */
        /* (T1) gzip: "not in gzip format" */
        exit_code = ERROR;
        return -1;
    } else {
        if (hdr[0] == 0)               /* (T10) */
          {
            int inbyte;
            for (inbyte = imagic1;  inbyte == 0;  inbyte = try_byte ())
              continue;
            if (inbyte == EOF)
              {
                if (verbose)
                  WARN ((stderr, "\n%s: %s: decompression OK, trailing zero bytes ignored\n",
                         program_name, quotef (ifname)));
                return -3;
              }
          }

        WARN((stderr, "\n%s: %s: decompression OK, trailing garbage ignored\n",
              program_name, quotef (ifname)));
        return -2;
    }
}

/* (T1) do_list, shorten_name, check_ofname and the rest of gzip.c omitted */
