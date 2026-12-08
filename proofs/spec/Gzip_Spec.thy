theory Gzip_Spec
  imports Deflate_Spec
begin

section \<open>Abstract specification of the gzip file format (RFC 1952)\<close>

text \<open>
  A gzip file is a sequence of members. A member consists of a header, a DEFLATE stream
  (RFC 1951, see \<^const>\<open>inflate_blocks\<close>) and a trailer with the CRC-32 and the length
  (modulo \<open>2 ^ 32\<close>) of the uncompressed data. All multi-byte numbers are stored least
  significant byte first.
\<close>

subsection \<open>CRC-32\<close>

text \<open>
  The CRC of RFC 1952, section 8: the bits of each byte are processed least significant first,
  with the reflected polynomial \<open>0xEDB88320\<close>; the register is complemented before and after.
\<close>

definition crc32_shift :: "32 word \<Rightarrow> 32 word" where
  "crc32_shift c = (if bit c 0 then xor 0xEDB88320 (drop_bit 1 c) else drop_bit 1 c)"

definition crc32_byte :: "32 word \<Rightarrow> byte \<Rightarrow> 32 word" where
  "crc32_byte c b = (crc32_shift ^^ 8) (xor c (ucast b))"

text \<open>\<open>rfc_crc32_update c bs\<close> continues the CRC \<open>c\<close> of earlier data with the bytes \<open>bs\<close>
  (\<open>update_crc\<close> of RFC 1952).\<close>

definition rfc_crc32_update :: "32 word \<Rightarrow> byte list \<Rightarrow> 32 word" where
  "rfc_crc32_update c bs = not (foldl crc32_byte (not c) bs)"

definition crc32 :: "byte list \<Rightarrow> 32 word" where
  "crc32 bs = rfc_crc32_update 0 bs"

text \<open>The check value of CRC-32: the CRC of the ASCII string \<open>123456789\<close>.\<close>

lemma "crc32 (map of_char ''123456789'') = 0xCBF43926"
  by eval

lemma rfc_crc32_update_append:
  "rfc_crc32_update c (xs @ ys) = rfc_crc32_update (rfc_crc32_update c xs) ys"
  by (simp add: rfc_crc32_update_def)

lemma rfc_crc32_update_Nil [simp]: "rfc_crc32_update c [] = c"
  by (simp add: rfc_crc32_update_def)

subsection \<open>Numbers\<close>

definition le32 :: "32 word \<Rightarrow> byte list" where
  "le32 w = map (\<lambda>k. ucast (drop_bit (8 * k) w) :: byte) [0..<4]"

lemma length_le32 [simp]: "length (le32 w) = 4"
  by (simp add: le32_def)

text \<open>The number stored in the bytes \<open>bs\<close>, least significant byte first.\<close>

definition le_nat :: "byte list \<Rightarrow> nat" where
  "le_nat bs = foldr (\<lambda>b n. unat b + 256 * n) bs 0"

subsection \<open>The header\<close>

text \<open>The flags in the fourth byte. The bits 5 to 7 are reserved and must be zero.\<close>

definition FTEXT :: nat where "FTEXT = 0"
definition FHCRC :: nat where "FHCRC = 1"
definition FEXTRA :: nat where "FEXTRA = 2"
definition FNAME :: nat where "FNAME = 3"
definition FCOMMENT :: nat where "FCOMMENT = 4"

text \<open>The position after the zero byte that ends the string at position \<open>p\<close>.\<close>

definition zstr_end :: "byte list \<Rightarrow> nat \<Rightarrow> nat option" where
  "zstr_end cs p = (if 0 \<in> set (drop p cs) then Some (p + length (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs)) + 1)
     else None)"

text \<open>
  \<open>gz_header cs p\<close> is the position after the header that starts at position \<open>p\<close> of \<open>cs\<close>, if
  there is a valid header of a member with compression method 8 (DEFLATE): the magic bytes \<open>1f 8b\<close> (or \<open>1f 9e\<close>,
  see below), the method,
  the flags, the modification time (4 bytes), the extra flags, the operating system, and the
  optional fields: the extra field with its length (2 bytes), the original file name and the
  comment (both ended by a zero byte), and the low 16 bits of the CRC-32 of the header before them.
\<close>

definition gz_fields :: "byte list \<Rightarrow> nat \<Rightarrow> byte \<Rightarrow> nat option" where
  "gz_fields cs p f = do {
     q \<leftarrow> (if bit f FEXTRA then
             if p + 12 \<le> length cs then Some (p + 12 + le_nat (take 2 (drop (p + 10) cs))) else None
           else Some (p + 10));
     q \<leftarrow> (if bit f FNAME then zstr_end cs q else Some q);
     q \<leftarrow> (if bit f FCOMMENT then zstr_end cs q else Some q);
     q \<leftarrow> (if bit f FHCRC then
             if q + 2 \<le> length cs \<and>
                le_nat (take 2 (drop q cs)) = unat (crc32 (take (q - p) (drop p cs))) mod 2 ^ 16
             then Some (q + 2) else None
           else Some q);
     if q \<le> length cs then Some q else None
   }"

text \<open>
  Deviation from RFC 1952: like Gzip, the specification also accepts the old magic bytes
  \<open>1f 9e\<close> of early versions of Gzip, which RFC 1952 does not allow (it requires \<open>1f 8b\<close>).
\<close>

definition gz_header :: "byte list \<Rightarrow> nat \<Rightarrow> nat option" where
  "gz_header cs p = (if p + 10 \<le> length cs \<and> cs ! p = 0x1F \<and> (cs ! (p + 1) = 0x8B \<or> cs ! (p + 1) = 0x9E) \<and>
     cs ! (p + 2) = 8 \<and> and (cs ! (p + 3)) 0xE0 = 0
     then gz_fields cs p (cs ! (p + 3)) else None)"

subsection \<open>Members\<close>

text \<open>
  \<open>gunzip_at cs p\<close> decodes the member that starts at position \<open>p\<close> of \<open>cs\<close>: it returns the
  uncompressed data and the position after the member. The DEFLATE stream starts after the
  header and ends in the byte with its last bit; the trailer follows. \<open>gunzip cs\<close> decodes the
  member at the start of \<open>cs\<close>, so the position after it is its length.
\<close>

definition gunzip_at :: "byte list \<Rightarrow> nat \<Rightarrow> (byte list \<times> nat) option" where
  "gunzip_at cs p = do {
     h \<leftarrow> gz_header cs p;
     (ts, i) \<leftarrow> inflate_blocks (bytes_bits cs) (8 * h);
     out \<leftarrow> lz_decode ts [];
     if (i + 7) div 8 + 8 \<le> length cs \<and> take 4 (drop ((i + 7) div 8) cs) = le32 (crc32 out) \<and>
        take 4 (drop ((i + 7) div 8 + 4) cs) = le32 (word_of_nat (length out))
     then Some (out, (i + 7) div 8 + 8) else None
   }"

definition gunzip :: "byte list \<Rightarrow> (byte list \<times> nat) option" where
  "gunzip cs = gunzip_at cs 0"

subsection \<open>Files of several members\<close>

text \<open>
  A gzip file is a sequence of members, and its decompressed data is the concatenation of the
  members' data (RFC 1952, section 2.2). \<open>gunzip_all cs\<close> decodes a file as \<open>gzip -dc\<close> does,
  which deviates from RFC 1952 as follows (besides the old magic bytes, see
  \<^const>\<open>gz_header\<close>). After a member, Gzip ignores what does not start like a member:
  zero bytes and other trailing garbage. A single nonzero byte after a member is an error (Gzip
  expects the second magic byte), and so is a later member with the magic bytes of a pack,
  compress or LZH file (\<open>1f 1e\<close>, \<open>1f 9d\<close>, \<open>1f a0\<close>), which Gzip decompresses with other
  decoders.
\<close>

definition gz_magic :: "byte \<Rightarrow> byte \<Rightarrow> bool" where
  "gz_magic a b \<longleftrightarrow> a = 0x1F \<and> (b = 0x8B \<or> b = 0x9E)"

definition other_magic :: "byte \<Rightarrow> byte \<Rightarrow> bool" where
  "other_magic a b \<longleftrightarrow> a = 0x1F \<and> (b = 0x1E \<or> b = 0x9D \<or> b = 0xA0)"

text \<open>The data of the members from position \<open>p\<close> on, after the first member.\<close>

partial_function (option) gunzip_rest :: "byte list \<Rightarrow> nat \<Rightarrow> byte list option" where
  "gunzip_rest cs p =
    (if length cs \<le> p then Some []
     else if length cs = p + 1 then (if cs ! p = 0 then Some [] else None)
     else if gz_magic (cs ! p) (cs ! (p + 1)) then do {
       (out, e) \<leftarrow> gunzip_at cs p;
       out' \<leftarrow> gunzip_rest cs e;
       Some (out @ out')
     }
     else if other_magic (cs ! p) (cs ! (p + 1)) then None
     else Some [])"

definition gunzip_all :: "byte list \<Rightarrow> byte list option" where
  "gunzip_all cs = do {
     (out, e) \<leftarrow> gunzip cs;
     out' \<leftarrow> gunzip_rest cs e;
     Some (out @ out')
   }"

declare gunzip_rest.simps [code]

text \<open>
  The members that Gzip's compressor writes: no extra field, no comment, no header CRC, the
  original name \<open>nm\<close> if any (without zero bytes), the modification time \<open>mt\<close>, the extra flags
  \<open>xfl\<close>, the operating system 3 (Unix), the DEFLATE stream \<open>ds\<close>, and the trailer for data with
  CRC \<open>c\<close> and length \<open>n\<close>.
\<close>

definition gz_member :: "byte list option \<Rightarrow> 32 word \<Rightarrow> byte \<Rightarrow> byte list \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> byte list" where
  "gz_member nm mt xfl ds c n = [0x1F, 0x8B, 8, if nm = None then 0 else 8] @ le32 mt @ [xfl, 3] @
     (case nm of None \<Rightarrow> [] | Some s \<Rightarrow> s @ [0]) @ ds @ le32 c @ le32 (word_of_nat n)"

end
