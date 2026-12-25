theory Deflate_Size
  imports Deflate_Blocks
begin

section \<open>The size of a DEFLATE stream\<close>

text \<open>
  An upper bound on the number of bits of a sequence of blocks, in terms of the number of blocks and
  the number of bytes that they decode to. It is not tight: it only uses that a Huffman code has at
  most 15 bits, and that every token stands for at least one byte.
\<close>

subsection \<open>Tokens\<close>

lemma length_concat_le: "\<forall>x\<in>set xs. length (f x) \<le> c \<Longrightarrow> length (concat (map f xs)) \<le> c * length xs"
  by (induction xs) auto

lemma length_code_bits [simp]: "length (code_bits ls s) = ls ! s"
  by (simp add: code_bits_def)

lemma len_extra_le: "c < 29 \<Longrightarrow> len_extra ! c \<le> 5"
proof -
  have "\<forall>x\<in>set len_extra. x \<le> 5"
    by (simp add: len_extra_def)
  moreover have "length len_extra = 29"
    by (simp add: len_extra_def)
  ultimately show "c < 29 \<Longrightarrow> len_extra ! c \<le> 5"
    by simp
qed

lemma dist_extra_le: "c < 30 \<Longrightarrow> dist_extra ! c \<le> 13"
proof -
  have "\<forall>x\<in>set dist_extra. x \<le> 13"
    by (simp add: dist_extra_def)
  moreover have "length dist_extra = 30"
    by (simp add: dist_extra_def)
  ultimately show "c < 30 \<Longrightarrow> dist_extra ! c \<le> 13"
    by simp
qed

text \<open>A token takes at most 48 bits: two codes of at most 15 bits, 5 extra bits for the length and 13 for the distance.\<close>

lemma enc_token_le:
  assumes lt: "\<forall>x\<in>set lt. x \<le> 15" "256 < length lt" and dt: "\<forall>x\<in>set dt. x \<le> 15"
    and t: "valid_token t" "codes_cover lt dt t"
  shows "length (enc_token lt dt t) \<le> 48"
proof (cases t)
  case (Lit b)
  have "unat b < length lt"
    using unat_byte_less[of b] lt(2) by simp
  then have "lt ! unat b \<le> 15"
    using lt(1) by simp
  then show ?thesis
    by (simp add: Lit enc_token_def)
next
  case (Copy l d)
  have v: "3 \<le> l" "l \<le> 258" "1 \<le> d" "d \<le> 32768"
    using t(1) by (simp_all add: Copy valid_token_def)
  have c: "257 + len_code l < length lt" "dist_code d < length dt"
    using t(2) by (simp_all add: Copy codes_cover_def)
  have "lt ! (257 + len_code l) \<le> 15" "dt ! dist_code d \<le> 15"
    using c lt(1) dt by simp_all
  moreover have "len_extra ! len_code l \<le> 5" "dist_extra ! dist_code d \<le> 13"
    using len_code_props(1)[OF v(1,2)] dist_code_props(1)[OF v(3,4)] by (simp_all add: len_extra_le dist_extra_le)
  ultimately show ?thesis
    by (simp add: Copy enc_token_def)
qed

text \<open>The tokens of a block and its end-of-block code.\<close>

lemma enc_codes_le:
  assumes lt: "\<forall>x\<in>set lt. x \<le> 15" "256 < length lt" and dt: "\<forall>x\<in>set dt. x \<le> 15"
    and ts: "\<forall>t\<in>set ts. valid_token t \<and> codes_cover lt dt t"
  shows "length (enc_codes lt dt ts) \<le> 48 * length ts + 15"
proof -
  have "\<forall>t\<in>set ts. length (enc_token lt dt t) \<le> 48"
    using enc_token_le[OF lt dt] ts by blast
  then have "length (concat (map (enc_token lt dt) ts)) \<le> 48 * length ts"
    by (rule length_concat_le)
  moreover have "lt ! 256 \<le> 15"
    using lt by simp
  ultimately show ?thesis
    by (simp add: enc_codes_def)
qed

lemma huft_ok_le: "huft_ok ls \<Longrightarrow> \<forall>x\<in>set ls. x \<le> 15"
  unfolding huft_ok_def Let_def using fold_max_ge[of _ ls 0] by (meson order_trans)

subsection \<open>Blocks\<close>

text \<open>Every code length item stands for at least one code length.\<close>

lemma length_expand_ge: "length its \<le> length (expand l its)"
  by (induction l its rule: expand.induct) auto

text \<open>The header of a dynamic block: 14 bits for the three counts, at most 19 code lengths of 3 bits,
  and at most \<open>286 + 30\<close> items of at most 7 code bits and 7 extra bits.\<close>

lemma dyn_bits_le:
  assumes "valid_dyn ncl bt lt dt its ts"
  shows "length (dyn_bits ncl bt lt dt its) \<le> 4495"
proof -
  have v: "ncl \<le> 19" "length bt = 19" "\<forall>x\<in>set bt. x < 8" "length lt \<le> 286" "length dt \<le> 30"
      "\<forall>it\<in>set its. valid_item bt it" "expand 0 its = lt @ dt"
    using assms unfolding valid_dyn_def by blast+
  have "length (cl_bits bt ncl) \<le> 3 * length [0..<ncl]"
    unfolding cl_bits_def by (rule length_concat_le) simp
  then have c: "length (cl_bits bt ncl) \<le> 57"
    using v(1) by simp
  have "length (item_bits bt it) \<le> 14" if "it \<in> set its" for it
  proof -
    have "fst it < 19"
      using v(6) that by (simp add: valid_item_def)
    then have "bt ! fst it < 8"
      using v(2,3) by simp
    moreover have "item_extra (fst it) \<le> 7"
      by simp
    ultimately show ?thesis
      by (simp add: item_bits_def)
  qed
  then have "length (concat (map (item_bits bt) its)) \<le> 14 * length its"
    by (intro length_concat_le) blast
  moreover have "length its \<le> 316"
    using length_expand_ge[of its 0] v(4,5,7) by simp
  ultimately show ?thesis
    using c by (simp add: dyn_bits_def)
qed

text \<open>A block takes at most 4513 bits plus 48 bits for each token.\<close>

lemma blk_bits_le:
  assumes "blk_ok b"
  shows "length (blk_bits i fin b) \<le> 4513 + 48 * length (blk_toks b)"
proof (cases b)
  case (Stored xs)
  have "(i + 3 + 7) div 8 * 8 - (i + 3) \<le> 7"
    by simp
  then show ?thesis
    by (simp add: Stored blk_bits_def enc_stored_def)
next
  case (Fixed ts)
  have "\<forall>t\<in>set ts. valid_token t \<and> codes_cover fixed_lit_lens fixed_dist_lens t"
    using assms fixed_cover by (simp add: Fixed)
  moreover have "\<forall>x\<in>set fixed_lit_lens. x \<le> 15" "\<forall>x\<in>set fixed_dist_lens. x \<le> 15"
    by (simp_all add: fixed_lit_lens_def fixed_dist_lens_def)
  ultimately have "length (enc_codes fixed_lit_lens fixed_dist_lens ts) \<le> 48 * length ts + 15"
    by (intro enc_codes_le) (simp_all add: length_fixed)
  then show ?thesis
    by (simp add: Fixed blk_bits_def)
next
  case (Dyn ncl bt lt dt its ts)
  have v: "valid_dyn ncl bt lt dt its ts"
    using assms by (simp add: Dyn)
  then have "257 \<le> length lt" "huft_ok lt" "huft_ok dt" "\<forall>t\<in>set ts. valid_token t \<and> codes_cover lt dt t"
    unfolding valid_dyn_def by blast+
  then have "length (enc_codes lt dt ts) \<le> 48 * length ts + 15"
    by (intro enc_codes_le huft_ok_le) simp_all
  then show ?thesis
    using dyn_bits_le[OF v] by (simp add: Dyn blk_bits_def)
qed

lemma blocks_bits_le:
  assumes "\<forall>b\<in>set bl. blk_ok b"
  shows "length (blocks_bits i bl) \<le> 4513 * length bl + 48 * length (concat (map blk_toks bl))"
  using assms
proof (induction i bl rule: blocks_bits.induct)
  case (2 i b)
  then show ?case
    using blk_bits_le[of b i 1] by simp
next
  case (3 i b c bs)
  have "length (blocks_bits (i + length (blk_bits i 0 b)) (c # bs)) \<le>
      4513 * length (c # bs) + 48 * length (concat (map blk_toks (c # bs)))"
    using 3 by simp
  moreover have "length (blk_bits i 0 b) \<le> 4513 + 48 * length (blk_toks b)"
    using 3(2) by (simp add: blk_bits_le)
  ultimately show ?case
    by simp
qed simp

subsection \<open>Streams\<close>

text \<open>Every token stands for at least one byte.\<close>

lemma length_lz_copy [simp]: "length (lz_copy n d out) = length out + n"
  by (induction n d out rule: lz_copy.induct) simp_all

lemma lz_decode_length:
  "lz_decode ts os = Some out \<Longrightarrow> \<forall>t\<in>set ts. valid_token t \<Longrightarrow> length os + length ts \<le> length out"
  by (induction ts os rule: lz_decode.induct) (auto simp: valid_token_def split: if_splits)

lemma blk_toks_valid: "blk_ok b \<Longrightarrow> \<forall>t\<in>set (blk_toks b). valid_token t"
  by (cases b) (auto simp: valid_token_def valid_dyn_def)

text \<open>The number of bytes of a DEFLATE stream of \<open>k\<close> blocks that decodes to \<open>n\<close> bytes is at most
  \<open>deflate_bound k n\<close>: each block takes at most 4513 bits and each byte at most 48 bits, and the last
  byte of the stream may have up to 7 unused bits.\<close>

definition deflate_bound :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "deflate_bound k n = (4513 * k + 48 * n + 7) div 8"

lemma deflate_bound_mono: "k \<le> k' \<Longrightarrow> n \<le> n' \<Longrightarrow> deflate_bound k n \<le> deflate_bound k' n'"
  unfolding deflate_bound_def by (intro div_le_mono add_mono mult_le_mono2 order_refl)

theorem deflate_size:
  assumes bl: "\<forall>b\<in>set bl. blk_ok b" and ds: "bytes_bits ds = blocks_bits 0 bl @ pad" "length pad < 8"
    and lz: "lz_decode (concat (map blk_toks bl)) [] = Some inp"
  shows "length ds \<le> deflate_bound (length bl) (length inp)"
proof -
  have "\<forall>t\<in>set (concat (map blk_toks bl)). valid_token t"
    using bl blk_toks_valid by auto
  then have "length (concat (map blk_toks bl)) \<le> length inp"
    using lz_decode_length[OF lz] by simp
  then have "length (blocks_bits 0 bl) \<le> 4513 * length bl + 48 * length inp"
    using blocks_bits_le[OF bl, of 0] by simp
  moreover have "8 * length ds = length (blocks_bits 0 bl) + length pad"
    using arg_cong[OF ds(1), of length] by simp
  ultimately show ?thesis
    using ds(2) unfolding deflate_bound_def by simp
qed

end
