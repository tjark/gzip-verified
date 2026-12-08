theory Gzip_Encode
  imports Gzip_Spec Deflate_Blocks
begin

section \<open>The members written by Gzip's compressor are valid\<close>

text \<open>The bits of the blocks depend only on the bit position modulo 8.\<close>

lemma enc_stored_shift8: "enc_stored (i + 8 * k) xs = enc_stored i xs"
proof -
  have "(i + 8 * k + 7) div 8 * 8 - (i + 8 * k) = (i + 7) div 8 * 8 - i"
  proof -
    have "(i + 8 * k + 7) div 8 = (i + 7) div 8 + k"
      by simp
    moreover have "i \<le> (i + 7) div 8 * 8"
      by linarith
    ultimately show ?thesis
      by (simp add: algebra_simps)
  qed
  then show ?thesis
    by (simp add: enc_stored_def)
qed

lemma blk_bits_shift8: "blk_bits (i + 8 * k) f b = blk_bits i f b"
proof -
  have "blk_body (j + 8 * k) b = blk_body j b" for j
    by (cases b) (simp_all add: enc_stored_shift8)
  then show ?thesis
    unfolding blk_bits_def by (metis add.assoc add.commute)
qed

lemma blocks_bits_shift8: "blocks_bits (i + 8 * k) bl = blocks_bits i bl"
proof (induction i bl rule: blocks_bits.induct)
  case (1 i)
  then show ?case by simp
next
  case (2 i b)
  then show ?case by (simp add: blk_bits_shift8)
next
  case (3 i b c bs)
  have e: "i + 8 * k + length (blk_bits i 0 b) = (i + length (blk_bits i 0 b)) + 8 * k"
    by simp
  show ?case
    by (simp only: blocks_bits.simps(3) blk_bits_shift8 e "3.IH")
qed

lemma bytes_bits_append: "bytes_bits (xs @ ys) = bytes_bits xs @ bytes_bits ys"
  by (simp add: bytes_bits_def)

lemma length_bytes_bits [simp]: "length (bytes_bits xs) = 8 * length xs"
  by (induction xs) (simp_all add: bytes_bits_def byte_bits_def)

lemma drop_bytes_bits: "drop (8 * n) (bytes_bits xs) = bytes_bits (drop n xs)"
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by (simp add: bytes_bits_def)
next
  case (Cons x xs)
  show ?case
  proof (cases n)
    case 0
    then show ?thesis by simp
  next
    case (Suc m)
    have "length (byte_bits x) = 8"
      using length_bytes_bits[of "[x]"] by (simp add: bytes_bits_def)
    then show ?thesis
      using Cons.IH[of m] Suc by (simp add: bytes_bits_def)
  qed
qed

lemma flag_bits:
  "\<not> bit (0 :: byte) n" "bit (8 :: byte) FNAME" "\<not> bit (8 :: byte) FEXTRA" "\<not> bit (8 :: byte) FCOMMENT"
  "\<not> bit (8 :: byte) FHCRC" "and (0 :: byte) 0xE0 = 0" "and (8 :: byte) 0xE0 = 0"
  by (simp_all add: FNAME_def FEXTRA_def FCOMMENT_def FHCRC_def)

definition name_bytes :: "byte list option \<Rightarrow> byte list" where
  "name_bytes nm = (case nm of None \<Rightarrow> [] | Some s \<Rightarrow> s @ [0])"

lemma gz_header_member:
  assumes nm: "\<forall>s. nm = Some s \<longrightarrow> 0 \<notin> set s"
  shows "gz_header ([0x1F, 0x8B, 8, if nm = None then 0 else 8] @ le32 mt @ [xfl, 3] @ name_bytes nm @ rest) 0 =
    Some (10 + length (name_bytes nm))"
proof -
  define f :: byte where "f = (if nm = None then 0 else 8)"
  define cs where "cs = [0x1F, 0x8B, 8, f] @ le32 mt @ [xfl, 3] @ name_bytes nm @ rest"
  have l10: "10 \<le> length cs" and c: "cs ! 0 = 0x1F" "cs ! 1 = 0x8B" "cs ! 2 = 8" "cs ! 3 = f"
    by (simp_all add: cs_def)
  have d10: "drop 10 cs = name_bytes nm @ rest"
    by (simp add: cs_def)
  have fr: "and f 0xE0 = 0" "\<not> bit f FEXTRA" "\<not> bit f FCOMMENT" "\<not> bit f FHCRC"
    using flag_bits by (simp_all add: f_def)
  have nmp: "(if bit f FNAME then zstr_end cs 10 else Some 10) = Some (10 + length (name_bytes nm))"
  proof (cases nm)
    case None
    then show ?thesis
      using flag_bits by (simp add: f_def name_bytes_def)
  next
    case (Some s)
    have s0: "\<forall>b\<in>set s. b \<noteq> 0"
      using nm Some by blast
    have tw: "takeWhile (\<lambda>b. b \<noteq> 0) (s @ 0 # rest) = s"
      using s0 by (simp add: takeWhile_append2)
    have "zstr_end cs 10 = Some (10 + length s + 1)"
      unfolding zstr_end_def d10 using tw by (simp add: Some name_bytes_def)
    then show ?thesis
      using flag_bits by (simp add: f_def Some name_bytes_def)
  qed
  have le: "10 + length (name_bytes nm) \<le> length cs"
    by (simp add: cs_def)
  show ?thesis
    unfolding f_def[symmetric] cs_def[symmetric] gz_header_def gz_fields_def
    using l10 c fr nmp le by (simp add: numeral_2_eq_2 numeral_3_eq_3)
qed

theorem gunzip_member:
  fixes mt :: "32 word" and xfl :: byte
  assumes bl: "bl \<noteq> []" "\<forall>b\<in>set bl. blk_ok b" and ds: "bytes_bits ds = blocks_bits 0 bl @ pad" "length pad < 8"
    and lz: "lz_decode (concat (map blk_toks bl)) [] = Some inp"
    and nm: "\<forall>s. nm = Some s \<longrightarrow> 0 \<notin> set s"
  defines "gz \<equiv> gz_member nm mt xfl ds (crc32 inp) (length inp)"
  shows "gunzip gz = Some (inp, length gz)"
proof -
  define h where "h = 10 + length (name_bytes nm)"
  define T where "T = le32 (crc32 inp) @ le32 (word_of_nat (length inp))"
  define H where "H = [0x1F, 0x8B, 8, if nm = None then 0 else 8] @ le32 mt @ [xfl, 3] @ name_bytes nm"
  have gz: "gz = H @ ds @ T"
    unfolding gz_def gz_member_def H_def T_def name_bytes_def by simp
  have lH: "length H = h"
    unfolding H_def h_def by simp
  have hd: "gz_header gz 0 = Some h"
    unfolding gz H_def h_def using gz_header_member[OF nm, of mt xfl "ds @ T"] by simp
  define L where "L = length (blocks_bits 0 bl)"
  have dr: "drop (8 * h) (bytes_bits gz) = blocks_bits (8 * h) bl @ pad @ bytes_bits T"
  proof -
    have "drop (8 * h) (bytes_bits gz) = bytes_bits (ds @ T)"
      unfolding drop_bytes_bits gz using lH by simp
    then show ?thesis
      using ds(1) blocks_bits_shift8[of 0 h bl] by (simp add: bytes_bits_append)
  qed
  have hl: "8 * h \<le> length (bytes_bits gz)"
    unfolding gz using lH by (simp add: bytes_bits_append)
  have ib: "inflate_blocks (bytes_bits gz) (8 * h) = Some (concat (map blk_toks bl), 8 * h + L)"
    using inflate_blocks_enc[OF bl dr hl] blocks_bits_shift8[of 0 h bl] unfolding L_def by simp
  have e: "(8 * h + L + 7) div 8 = h + length ds"
  proof -
    have "8 * length ds = L + length pad"
      using arg_cong[OF ds(1), of length] unfolding L_def by simp
    then show ?thesis
      using ds(2) by linarith
  qed
  have tr: "drop (h + length ds) gz = T"
    unfolding gz using lH by simp
  have lgz: "length gz = h + length ds + 8"
    unfolding gz T_def using lH by simp
  have tr4: "drop (h + length ds + 4) gz = le32 (word_of_nat (length inp))"
    using arg_cong[OF tr, of "drop 4"] by (simp add: T_def ac_simps)
  show ?thesis
    unfolding gunzip_def gunzip_at_def using hd ib lz e tr tr4 lgz by (simp add: T_def)
qed

end
