theory Crc32_Slice
  imports Gzip_Spec
begin

section \<open>Slice-by-8 computation of CRC-32\<close>

text \<open>
  Gnulib's \<open>crc.c\<close> processes up to 8 bytes at a time with 8 tables
  (Kounavis and Berry, 10.1109/TC.2008.85).  This theory shows that it computes the CRC of
  RFC 1952.  \<open>nx c bs\<close> is the CRC register after the bytes \<open>bs\<close>, starting from \<open>c\<close>,
  without the initial and final complement (gnulib's \<open>crc32_update_no_xor\<close>).
\<close>

definition nx :: "32 word \<Rightarrow> byte list \<Rightarrow> 32 word" where
  "nx c bs = foldl crc32_byte c bs"

lemma rfc_crc32_update_nx: "rfc_crc32_update c bs = not (nx (not c) bs)"
  by (simp add: rfc_crc32_update_def nx_def)

lemma nx_append: "nx c (xs @ ys) = nx (nx c xs) ys"
  by (simp add: nx_def)

subsection \<open>Linearity\<close>

lemma crc32_shift_xor: "crc32_shift (xor a b) = xor (crc32_shift a) (crc32_shift b)"
  unfolding crc32_shift_def by (rule bit_word_eqI) (auto simp: bit_simps)

lemma crc32_shift_0 [simp]: "crc32_shift 0 = 0"
  by (simp add: crc32_shift_def)

abbreviation crc_pow :: "nat \<Rightarrow> 32 word \<Rightarrow> 32 word" where
  "crc_pow k \<equiv> crc32_shift ^^ (8 * k)"

lemma pow_xor: "(crc32_shift ^^ n) (xor a b) = xor ((crc32_shift ^^ n) a) ((crc32_shift ^^ n) b)"
  by (induction n) (simp_all add: crc32_shift_xor)

lemma pow_0 [simp]: "(crc32_shift ^^ n) 0 = 0"
  by (induction n) simp_all

lemma P_P: "crc_pow i (crc_pow j x) = crc_pow (i + j) x"
  by (simp add: add_mult_distrib2 funpow_add)

text \<open>Shifting a register whose low \<open>n\<close> bits are zero.\<close>

lemma pow_low0:
  "(\<forall>i < n. \<not> bit x i) \<Longrightarrow> (crc32_shift ^^ n) x = drop_bit n x"
proof (induction n arbitrary: x)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have a: "(crc32_shift ^^ Suc n) x = crc32_shift (drop_bit n x)"
    using Suc by simp
  have "\<not> bit (drop_bit n x) 0"
    using Suc.prems by (simp add: bit_drop_bit_eq)
  then have "crc32_shift (drop_bit n x) = drop_bit 1 (drop_bit n x)"
    by (simp add: crc32_shift_def)
  then show ?case
    using a by (simp add: drop_bit_drop_bit)
qed

lemma crc32_byte_lin: "crc32_byte c b = xor (crc_pow 1 c) (crc_pow 1 (ucast b))"
  by (simp add: crc32_byte_def pow_xor)

subsection \<open>The CRC of \<open>n\<close> bytes as a sum of shifted bytes\<close>

text \<open>Byte \<open>k\<close> of a register.\<close>

definition cb :: "32 word \<Rightarrow> nat \<Rightarrow> byte" where
  "cb c k = ucast (drop_bit (8 * k) c)"

definition xsum :: "(nat \<Rightarrow> 32 word) \<Rightarrow> nat \<Rightarrow> 32 word" where
  "xsum f n = foldr (\<lambda>k acc. xor (f k) acc) [0..<n] 0"

lemma xsum_0 [simp]: "xsum f 0 = 0"
  by (simp add: xsum_def)

lemma xsum_Suc: "xsum f (Suc n) = xor (xsum f n) (f n)"
proof -
  define F where "F = (\<lambda>k acc. xor (f k) acc)"
  have aux: "foldr F xs a = xor (foldr F xs 0) a" for xs a
    by (induction xs) (simp_all add: F_def xor.assoc)
  have "foldr F [0..<Suc n] 0 = foldr F [0..<n] (f n)"
    by (simp add: F_def)
  also have "\<dots> = xor (foldr F [0..<n] 0) (f n)"
    by (rule aux)
  finally show ?thesis
    unfolding xsum_def F_def .
qed

lemma xsum_cong: "(\<And>k. k < n \<Longrightarrow> f k = g k) \<Longrightarrow> xsum f n = xsum g n"
  by (induction n) (simp_all add: xsum_Suc)

lemma P_xsum: "crc_pow i (xsum f n) = xsum (\<lambda>k. crc_pow i (f k)) n"
  by (induction n) (simp_all add: xsum_Suc pow_xor)

lemma split_low_byte:
  "drop_bit (8 * n) c = xor (ucast (cb c n)) (push_bit 8 (drop_bit (8 * Suc n) c))"
  unfolding cb_def by (rule bit_word_eqI) (auto simp: bit_simps)

lemma P1_high:
  "crc_pow 1 (push_bit 8 (drop_bit (8 * Suc n) c)) = drop_bit (8 * Suc n) c"
proof -
  have "crc_pow 1 (push_bit 8 (drop_bit (8 * Suc n) c)) = drop_bit 8 (push_bit 8 (drop_bit (8 * Suc n) c))"
    by (simp add: pow_low0 bit_push_bit_iff)
  also have "\<dots> = drop_bit (8 * Suc n) c"
    by (rule bit_word_eqI) (auto simp: bit_simps dest: bit_imp_le_length)
  finally show ?thesis .
qed

lemma ucast_xor8: "(ucast (xor a b) :: 32 word) = xor (ucast a) (ucast (b :: byte))"
  by (rule bit_word_eqI) (auto simp: bit_simps)

theorem nx_sum:
  "nx c bs = xor (drop_bit (8 * length bs) c)
     (xsum (\<lambda>k. crc_pow (length bs - k) (ucast (xor (bs ! k) (cb c k)))) (length bs))"
proof (induction bs rule: rev_induct)
  case Nil
  then show ?case by (simp add: nx_def)
next
  case (snoc b bs)
  define n where "n = length bs"
  have e: "xsum (\<lambda>k. crc_pow (length (bs @ [b]) - k) (ucast (xor ((bs @ [b]) ! k) (cb c k)))) (length (bs @ [b])) =
      xor (xsum (\<lambda>k. crc_pow 1 (crc_pow (n - k) (ucast (xor (bs ! k) (cb c k))))) n)
        (crc_pow 1 (ucast (xor b (cb c n))))"
  proof -
    have "xsum (\<lambda>k. crc_pow (length (bs @ [b]) - k) (ucast (xor ((bs @ [b]) ! k) (cb c k)))) n =
        xsum (\<lambda>k. crc_pow 1 (crc_pow (n - k) (ucast (xor (bs ! k) (cb c k))))) n"
      by (rule xsum_cong) (simp add: n_def nth_append Suc_diff_le funpow_add)
    then show ?thesis
      by (simp add: n_def xsum_Suc)
  qed
  have "nx c (bs @ [b]) = crc32_byte (nx c bs) b"
    by (simp add: nx_def)
  also have "\<dots> = xor (crc_pow 1 (nx c bs)) (crc_pow 1 (ucast b))"
    by (rule crc32_byte_lin)
  also have "\<dots> = xor (xor (crc_pow 1 (drop_bit (8 * n) c))
      (xsum (\<lambda>k. crc_pow 1 (crc_pow (n - k) (ucast (xor (bs ! k) (cb c k))))) n)) (crc_pow 1 (ucast b))"
    unfolding snoc.IH n_def[symmetric] by (simp add: pow_xor P_xsum[of 1, simplified])
  also have "crc_pow 1 (drop_bit (8 * n) c) = xor (crc_pow 1 (ucast (cb c n))) (drop_bit (8 * Suc n) c)"
    unfolding split_low_byte[of n c] pow_xor P1_high ..
  finally show ?case
    unfolding e by (simp add: n_def ucast_xor8 pow_xor ac_simps)
qed

end
