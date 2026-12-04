theory Crc32_Update
  imports Gzip.Crc32_Table
begin

section \<open>gnulib's slice-by-8 CRC-32 computes the CRC of RFC 1952\<close>

subsection \<open>Differences between the architectures\<close>

text \<open>
  C's \<open>unsigned long\<close> (\<open>ulg\<close> in Gzip) and \<open>size_t\<close> are as wide as a pointer on all target
  architectures of AutoCorres2: 32 bits on \<open>ARM\<close> and \<open>ARM_HYP\<close>, 64 bits on \<open>ARM64\<close>,
  \<open>RISCV64\<close> and \<open>X64\<close>.
\<close>

type_synonym ulg = "addr_bitsize word"

text \<open>
  Converting between \<open>ulg\<close> and \<open>unsigned\<close> (32 bits). Where \<open>ulg\<close> has 32 bits, AutoCorres2
  omits the casts.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) u32_of_ulg where "u32_of_ulg b \<equiv> b"
abbreviation (input) ulg_of_u32 where "ulg_of_u32 x \<equiv> x"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) u32_of_ulg :: "ulg \<Rightarrow> 32 word" where "u32_of_ulg b \<equiv> UCAST(addr_bitsize \<rightarrow> 32) b"
abbreviation (input) ulg_of_u32 :: "32 word \<Rightarrow> ulg" where "ulg_of_u32 x \<equiv> UCAST(32 \<rightarrow> addr_bitsize) x"
end

lemma unat_ulg_of_u32: "unat (ulg_of_u32 x :: ulg) = unat (x :: 32 word)"
  using unat_lt2p[of x] by (simp add: unat_ucast)

text \<open>
  gnulib's CRC takes the buffer as \<open>const char *\<close> and reads it as \<open>unsigned char\<close>;
  \<open>updcrc\<close> passes an \<open>uch *\<close> (\<open>unsigned char *\<close>). Where \<open>char\<close> is signed (\<open>ARM64\<close>),
  AutoCorres2 coerces the pointers (\<open>ubuf\<close>, \<open>sbuf\<close>); elsewhere the types agree.
\<close>

named_theorems ubuf_simps \<open>moving pointer arithmetic out of \<open>ubuf\<close>\<close>

if_architecture_context (ARM64)
begin
abbreviation (input) ubuf :: "c_char ptr \<Rightarrow> 8 word ptr" where "ubuf p \<equiv> PTR_COERCE(c_char \<rightarrow> 8 word) p"
abbreviation (input) sbuf :: "8 word ptr \<Rightarrow> c_char ptr" where "sbuf p \<equiv> PTR_COERCE(8 word \<rightarrow> c_char) p"

lemma ubuf_add [ubuf_simps]: "ubuf (p +\<^sub>p k) = ubuf p +\<^sub>p k"
  by (cases p) (simp add: CTypesDefs.ptr_add_def)
end

if_architecture_context (ARM, ARM_HYP, RISCV64, X64)
begin
abbreviation (input) ubuf where "ubuf p \<equiv> p"
abbreviation (input) sbuf where "sbuf p \<equiv> p"
end

text \<open>The mask \<open>~(size_t) 7\<close> of \<open>crc32_update_no_xor\<close>.\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) not7 :: "'a::numeral" where "not7 \<equiv> 0xFFFFFFF8"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) not7 :: "'a::numeral" where "not7 \<equiv> 0xFFFFFFFFFFFFFFF8"
end

subsection \<open>Bytes in memory\<close>

text \<open>The bytes \<open>p[0..n)\<close> of the lifted heap.\<close>

definition heap_bytes :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> nat \<Rightarrow> 8 word list" where
  "heap_bytes s p n = map (\<lambda>i. heap_w8 s (p +\<^sub>p int i)) [0..<n]"

lemma heap_bytes_length [simp]: "length (heap_bytes s p n) = n"
  by (simp add: heap_bytes_def)

lemma heap_bytes_nth [simp]: "k < n \<Longrightarrow> heap_bytes s p n ! k = heap_w8 s (p +\<^sub>p int k)"
  by (simp add: heap_bytes_def)

lemma ptr_add_add8: "(p :: 8 word ptr) +\<^sub>p a +\<^sub>p b = p +\<^sub>p (a + b)"
  by (simp add: CTypesDefs.ptr_add_def distrib_right)

lemma heap_bytes_add: "heap_bytes s p (m + k) = heap_bytes s p m @ heap_bytes s (p +\<^sub>p int m) k"
  by (rule nth_equalityI) (auto simp: nth_append ptr_add_add8 add.commute)

subsection \<open>\<open>load_le\<close>\<close>

text \<open>The bytes \<open>bs\<close> as a 64-bit number, least significant byte first.\<close>

definition lew :: "byte list \<Rightarrow> 64 word" where
  "lew bs = foldr (\<lambda>b v. ucast b || push_bit 8 v) bs 0"

lemma lew_Nil [simp]: "lew [] = 0"
  by (simp add: lew_def)

lemma lew_Cons: "lew (b # bs) = ucast b || push_bit 8 (lew bs)"
  by (simp add: lew_def)

lemma bit_lew:
  "length bs \<le> 8 \<Longrightarrow> bit (lew bs) m \<longleftrightarrow> m < 8 * length bs \<and> bit (bs ! (m div 8)) (m mod 8)"
proof (induction bs arbitrary: m)
  case Nil
  then show ?case by simp
next
  case (Cons b bs)
  have e: "bit (lew (b # bs)) m \<longleftrightarrow> (m < 8 \<and> bit b m) \<or> (8 \<le> m \<and> m < 64 \<and> bit (lew bs) (m - 8))"
    unfolding lew_Cons by (auto simp: bit_simps dest: bit_imp_le_length)
  show ?case
  proof (cases "m < 8")
    case True
    then show ?thesis
      unfolding e by simp
  next
    case False
    then have d: "m div 8 = Suc ((m - 8) div 8)" "m mod 8 = (m - 8) mod 8"
      by (simp_all add: div_if mod_if)
    have l: "length bs \<le> 7"
      using Cons.prems by simp
    have IH: "bit (lew bs) (m - 8) \<longleftrightarrow> m - 8 < 8 * length bs \<and> bit (bs ! ((m - 8) div 8)) ((m - 8) mod 8)"
      using Cons.IH l by simp
    show ?thesis
      unfolding e d using False IH l by auto
  qed
qed

lemma load_le'_correct:
  fixes p :: "c_char ptr" and n :: "addr_bitsize word"
  assumes n8: "unat n \<le> 8" and v: "\<forall>k < unat n. IS_VALID(8 word) s (ubuf p +\<^sub>p int k)"
  shows "load_le' p n s = Some (lew (heap_bytes s (ubuf p) (unat n)))"
proof -
  define bs where "bs = heap_bytes s (ubuf p) (unat n)"
  define I where "I = (\<lambda>(i :: addr_bitsize word, v :: 64 word) (_ :: lifted_globals).
    unat i \<le> unat n \<and> v = lew (drop (unat i) bs))"
  have "owhile (\<lambda>(i, v) s. 0 < i)
     (\<lambda>(i, v). do {
         oguard (\<lambda>t. IS_VALID(8 word) t (ubuf p +\<^sub>p uint (i - 1)));
         ogets (\<lambda>s. (i - 1, (v << 8) || UCAST(8 \<rightarrow> 64) (heap_w8 s (ubuf p +\<^sub>p uint (i - 1)))))
       }) (n, 0) s = Some (0, lew bs)"
  proof (rule owhile_rule[where I = I and M = "measure (\<lambda>(i, v). unat i)"], goal_cases)
    case 1
    then show ?case unfolding I_def bs_def by simp
  next
    case 2
    then show ?case by simp
  next
    case (3 r r')
    obtain i w where r: "r = (i, w)"
      by (cases r)
    have i0: "0 < unat i"
      using 3(2) unfolding r by (simp add: word_less_nat_alt)
    have "unat (i - 1) = unat i - 1"
      using i0 by (simp add: unat_sub word_le_nat_alt word_less_nat_alt)
    moreover have "fst r' = i - 1"
      using 3(3) r by (auto simp: obind_def oguard_def ogets_def split: if_splits)
    ultimately show ?case
      using i0 r by (cases r') simp
  next
    case (4 r r')
    obtain i w where r: "r = (i, w)"
      by (cases r)
    have i0: "0 < unat i" and il: "unat i \<le> unat n" and w: "w = lew (drop (unat i) bs)"
      using 4(1,2) unfolding I_def r by (simp_all add: word_less_nat_alt)
    have ui: "unat (i - 1) = unat i - 1"
      using i0 by (simp add: unat_sub word_le_nat_alt word_less_nat_alt)
    have u1: "uint (i - 1) = int (unat i - 1)"
      unfolding uint_nat[of "i - 1"] ui ..
    have "IS_VALID(8 word) s (ubuf p +\<^sub>p int (unat i - 1))"
      by (rule v[rule_format]) (use i0 il in simp)
    then have "IS_VALID(8 word) s (ubuf p +\<^sub>p uint (i - 1))"
      unfolding u1 .
    then have r': "r' = (i - 1, (w << 8) || UCAST(8 \<rightarrow> 64) (heap_w8 s (ubuf p +\<^sub>p uint (i - 1))))"
      using 4(3) r by (simp add: obind_def oguard_def ogets_def)
    have dr: "drop (unat i - 1) bs = bs ! (unat i - 1) # drop (unat i) bs"
    proof -
      have k: "unat i - 1 < length bs" "Suc (unat i - 1) = unat i"
        using i0 il by (simp_all add: bs_def)
      show ?thesis
        using Cons_nth_drop_Suc[OF k(1)] k(2) by simp
    qed
    have hb: "heap_w8 s (ubuf p +\<^sub>p uint (i - 1)) = bs ! (unat i - 1)"
      unfolding u1 using i0 il by (simp add: bs_def)
    have L: "lew (drop (unat (i - 1)) bs) = (w << 8) || UCAST(8 \<rightarrow> 64) (heap_w8 s (ubuf p +\<^sub>p uint (i - 1)))"
    proof -
      have "(x :: 64 word) << 8 = push_bit 8 x" for x
        by (rule word_eqI) (auto simp: nth_shiftl word_size bit_simps)
      then show ?thesis
        unfolding ui dr lew_Cons hb w by (simp add: or.commute)
    qed
    have "unat (i - 1) \<le> unat n"
      using ui il by simp
    then show ?case
      unfolding I_def r' using L by simp
  next
    case (5 r)
    obtain i w where r: "r = (i, w)"
      by (cases r)
    have i0: "0 < unat i" and il: "unat i \<le> unat n"
      using 5(1,2) unfolding I_def r by (simp_all add: word_less_nat_alt)
    have ui: "unat (i - 1) = unat i - 1"
      using i0 by (simp add: unat_sub word_le_nat_alt word_less_nat_alt)
    have u1: "uint (i - 1) = int (unat i - 1)"
      unfolding uint_nat[of "i - 1"] ui ..
    have "IS_VALID(8 word) s (ubuf p +\<^sub>p int (unat i - 1))"
      by (rule v[rule_format]) (use i0 il in simp)
    then have "IS_VALID(8 word) s (ubuf p +\<^sub>p uint (i - 1))"
      unfolding u1 .
    then show ?case
      using 5(3) r by (simp add: obind_def oguard_def ogets_def)
  next
    case (6 r)
    then show ?case
      by (auto simp: I_def word_less_nat_alt unat_eq_zero split: prod.splits)
  qed
  then show ?thesis
    unfolding load_le'_def bs_def by (simp add: obind_def oreturn_def K_def)
qed

subsection \<open>The bytes of the shifted buffer\<close>

lemma mask_consts': "(0xFF :: 'a::len word) = mask 8"
  by (simp add: mask_eq_exp_minus_1)

lemma byte_of_l:
  assumes "length bs \<le> 8" "k < length bs"
  shows "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> (8 * k)) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! k xor cb c k)"
proof (rule bit_word_eqI)
  fix n :: nat
  assume "n < LENGTH(64)"
  show "bit (((lew bs xor UCAST(32 \<rightarrow> 64) c) >> (8 * k)) && 0xFF) n =
      bit (UCAST(8 \<rightarrow> 64) (bs ! k xor cb c k)) n"
  proof (cases "n < 8")
    case True
    have d: "(8 * k + n) div 8 = k" "(8 * k + n) mod 8 = n"
      using True by simp_all
    have "bit (0xFF :: 64 word) n"
      using True by (simp add: mask_consts' bit_mask_iff)
    then show ?thesis
      using True assms d by (auto simp: bit_simps bit_lew cb_def shiftr_def add.commute)
  next
    case False
    have "\<not> bit (0xFF :: 64 word) n"
      using False by (simp add: mask_consts' bit_mask_iff)
    then show ?thesis
      using False by (auto simp: bit_simps dest: bit_imp_le_length)
  qed
qed

lemma tab8:
  "i < 8 \<Longrightarrow> crc32_sliceby8_table.[i].[unat (UCAST(8 \<rightarrow> 64) b)] = (crc32_shift ^^ (8 * Suc i)) (UCAST(8 \<rightarrow> 32) b)"
proof -
  assume i: "i < 8"
  have u: "unat (UCAST(8 \<rightarrow> 64) b) = unat b"
    by (rule unat_ucast_upcast) (simp add: is_up)
  have "unat b < 256"
    using unat_lt2p[of b] by simp
  then show ?thesis
    unfolding u using table_entry[OF i] by (simp add: ucast_nat_def)
qed


subsection \<open>Slice by 8\<close>

lemma xor_ones32: "x xor (0xFFFFFFFF :: 32 word) = NOT x"
proof -
  have m: "(0xFFFFFFFF :: 32 word) = mask 32"
    by (simp add: mask_eq_exp_minus_1)
  show ?thesis
    unfolding m by (rule bit_word_eqI) (auto simp: bit_simps)
qed

lemma slice8_math:
  fixes c :: "32 word"
  assumes l8: "length bs = 8"
  defines "y \<equiv> \<lambda>k. UCAST(8 \<rightarrow> 32) (bs ! k xor cb c k)"
  shows "(((((((crc32_shift ^^ 8) (y 7) xor (crc32_shift ^^ 16) (y 6)) xor (crc32_shift ^^ 24) (y 5))
      xor (crc32_shift ^^ 32) (y 4)) xor (crc32_shift ^^ 40) (y 3)) xor (crc32_shift ^^ 48) (y 2))
      xor (crc32_shift ^^ 56) (y 1)) xor (crc32_shift ^^ 64) (y 0) = nx c bs"
proof -
  have z: "drop_bit 64 c = 0"
    by (rule bit_word_eqI) (simp add: bit_simps)
  show ?thesis
    unfolding nx_sum l8 z y_def by (simp add: eval_nat_numeral xsum_Suc ac_simps)
qed

lemma slice8'_correct:
  fixes p :: "c_char ptr" and c :: "32 word"
  assumes v: "\<forall>k < 8. IS_VALID(8 word) s (ubuf p +\<^sub>p int k)"
  shows "crc32_update_no_xor_slice_by_8' c p s = Some (nx c (heap_bytes s (ubuf p) 8))"
proof -
  define bs where "bs = heap_bytes s (ubuf p) 8"
  have l8: "length bs = 8"
    by (simp add: bs_def)
  have ld: "load_le' p 8 s = Some (lew bs)"
    using load_le'_correct[of 8 s p] v unfolding bs_def by simp
  note B = byte_of_l[of bs, OF eq_imp_le[OF l8], simplified l8]
  have b: "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 56) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 7 xor cb c 7)"
    "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 48) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 6 xor cb c 6)"
    "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 40) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 5 xor cb c 5)"
    "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 32) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 4 xor cb c 4)"
    "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 24) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 3 xor cb c 3)"
    "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 16) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 2 xor cb c 2)"
    "((lew bs xor UCAST(32 \<rightarrow> 64) c) >> 8) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 1 xor cb c 1)"
    "(lew bs xor UCAST(32 \<rightarrow> 64) c) && 0xFF = UCAST(8 \<rightarrow> 64) (bs ! 0 xor cb c 0)"
    using B[of 7 c] B[of 6 c] B[of 5 c] B[of 4 c] B[of 3 c] B[of 2 c] B[of 1 c] B[of 0 c] by simp_all
  have lt: "UCAST(8 \<rightarrow> 64) x < 0x100" for x
  proof -
    have "unat (UCAST(8 \<rightarrow> 64) x) < 256"
      using unat_lt2p[of x] by (simp add: unat_ucast_upcast is_up)
    then show ?thesis
      by (simp add: word_less_nat_alt)
  qed
  have T0: "crc32_sliceby8_table.[0].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 8) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 0 = 8" "(0::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 0 x] by metis
  qed
  have T1: "crc32_sliceby8_table.[1].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 16) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 1 = 16" "(1::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 1 x] by metis
  qed
  have T2: "crc32_sliceby8_table.[2].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 24) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 2 = 24" "(2::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 2 x] by metis
  qed
  have T3: "crc32_sliceby8_table.[3].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 32) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 3 = 32" "(3::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 3 x] by metis
  qed
  have T4: "crc32_sliceby8_table.[4].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 40) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 4 = 40" "(4::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 4 x] by metis
  qed
  have T5: "crc32_sliceby8_table.[5].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 48) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 5 = 48" "(5::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 5 x] by metis
  qed
  have T6: "crc32_sliceby8_table.[6].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 56) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 6 = 56" "(6::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 6 x] by metis
  qed
  have T7: "crc32_sliceby8_table.[7].[unat (UCAST(8 \<rightarrow> 64) x)] = (crc32_shift ^^ 64) (UCAST(8 \<rightarrow> 32) x)" for x
  proof -
    have "(8::nat) * Suc 7 = 64" "(7::nat) < 8"
      by simp_all
    then show ?thesis
      using tab8[of 7 x] by metis
  qed
  note T = T0 T1 T2 T3 T4 T5 T6 T7
  show ?thesis
    unfolding crc32_update_no_xor_slice_by_8'_def bs_def[symmetric]
    by (simp only: obind_def ld option.case b lt simp_thms oguard_def if_True oreturn_def K_def comp_def
        T slice8_math[OF l8])
qed


subsection \<open>Sums with a lower bound on the index\<close>

lemma xsum_zero: "(\<And>k. k < n \<Longrightarrow> f k = 0) \<Longrightarrow> xsum f n = 0"
  by (induction n) (simp_all add: xsum_Suc)

lemma xsum_thresh:
  "m < n \<Longrightarrow> xsum (\<lambda>k. if m \<le> k then f k else 0) n = xsum (\<lambda>k. if Suc m \<le> k then f k else 0) n xor f m"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "m < n")
    case True
    then show ?thesis
      using Suc by (simp add: xsum_Suc ac_simps)
  next
    case False
    then have mn: "m = n"
      using Suc by simp
    have "xsum (\<lambda>k. if m \<le> k then f k else 0) n = 0" "xsum (\<lambda>k. if Suc m \<le> k then f k else 0) n = 0"
      using mn by (simp_all add: xsum_zero)
    then show ?thesis
      using mn by (simp add: xsum_Suc)
  qed
qed

lemma owhile_case_rule:
  assumes "I r s" "wf M"
    and "\<And>r r'. I r s \<Longrightarrow> C r s \<Longrightarrow> B r s = Some r' \<Longrightarrow> (r', r) \<in> M"
    and "\<And>r r'. I r s \<Longrightarrow> C r s \<Longrightarrow> B r s = Some r' \<Longrightarrow> I r' s"
    and "\<And>r. I r s \<Longrightarrow> C r s \<Longrightarrow> B r s \<noteq> None"
    and "\<And>r. I r s \<Longrightarrow> \<not> C r s \<Longrightarrow> G r s = Some v"
  shows "(case owhile C B r s of None \<Rightarrow> None | Some x \<Rightarrow> G x s) = Some v"
  by (rule owhile_rule[where I = I and M = M and Q = "\<lambda>x. (case x of None \<Rightarrow> None | Some x \<Rightarrow> G x s) = Some v"])
    (use assms in auto)

subsection \<open>Slice by \<open>n < 8\<close>\<close>

lemma shift_amt:
  fixes n i :: "addr_bitsize word"
  assumes "unat n < 8" "i < n"
  shows "unat (n * 8 - i * 8 - 8) = 8 * (unat n - unat i - 1)" "n * 8 - i * 8 - 8 < 0x40"
proof -
  have u: "unat n < 8" "unat i < unat n"
    using assms by (simp_all add: word_less_nat_alt)
  have m: "unat (n * 8) = 8 * unat n" "unat (i * 8) = 8 * unat i"
    using u by (simp_all add: unat_mult_lem[THEN iffD1])
  have "unat (i * 8) \<le> unat (n * 8)"
    using m u by simp
  then have s1: "unat (n * 8 - i * 8) = 8 * unat n - 8 * unat i"
    using m by (simp add: unat_sub word_le_nat_alt)
  have "8 \<le> unat (n * 8 - i * 8)"
    using s1 u by simp
  then have "unat (n * 8 - i * 8 - 8) = unat (n * 8 - i * 8) - 8"
    by (simp add: unat_sub word_le_nat_alt)
  then show "unat (n * 8 - i * 8 - 8) = 8 * (unat n - unat i - 1)"
    using s1 by simp
  then show "n * 8 - i * 8 - 8 < 0x40"
    using u by (simp add: word_less_nat_alt)
qed

lemma drop_bit_32: "32 \<le> m \<Longrightarrow> drop_bit m (c :: 32 word) = 0"
  by (rule bit_word_eqI) (simp add: bit_simps)

lemma slicen'_correct:
  fixes p :: "c_char ptr" and c :: "32 word" and n :: "addr_bitsize word"
  assumes n8: "unat n < 8" and v: "\<forall>k < unat n. IS_VALID(8 word) s (ubuf p +\<^sub>p int k)"
  shows "crc32_update_no_xor_slice_by_n' c p n s = Some (nx c (heap_bytes s (ubuf p) (unat n)))"
proof -
  define bs where "bs = heap_bytes s (ubuf p) (unat n)"
  define N where "N = unat n"
  define y where "y k = UCAST(8 \<rightarrow> 32) (bs ! k xor cb c k)" for k
  have lb: "length bs = N"
    by (simp add: bs_def N_def)
  have ld: "load_le' p n s = Some (lew bs)"
    using load_le'_correct[of n s p] v n8 unfolding bs_def by simp
  have un8: "unat (n * 8) = 8 * N"
    using n8 by (simp add: N_def unat_mult_lem[THEN iffD1])
  have crc0: "ocondition (\<lambda>s. 4 \<le> n) (oreturn 0)
      (\<lambda>s. case oguard (\<lambda>_. n * 8 < 0x20) s of None \<Rightarrow> None | Some x \<Rightarrow> oreturn (c >> unat (n * 8)) s) s =
      Some (drop_bit (8 * N) c)"
  proof (cases "4 \<le> n")
    case True
    then have "4 \<le> N"
      by (simp add: N_def word_le_nat_alt)
    then show ?thesis
      using True by (simp add: ocondition_def oreturn_def K_def drop_bit_32)
  next
    case False
    then have "N < 4"
      by (simp add: N_def word_le_nat_alt not_le word_less_nat_alt)
    then have "n * 8 < 0x20"
      using un8 by (simp add: word_less_nat_alt)
    then show ?thesis
      using False un8 by (simp add: ocondition_def oreturn_def K_def oguard_def shiftr_def)
  qed
  define I where "I = (\<lambda>(cr :: 32 word, i :: addr_bitsize word) (_ :: lifted_globals).
    unat i \<le> N \<and> cr = drop_bit (8 * N) c xor
      xsum (\<lambda>k. if N - unat i \<le> k then (crc32_shift ^^ (8 * (N - k))) (y k) else 0) N)"
  have step: "(\<lambda>(cr, i) s. case oguard (\<lambda>_. (lew bs xor UCAST(32 \<rightarrow> 64) c >> unat (n * 8 - i * 8 - 8)) && 0xFF < 0x100 \<and>
      i < 8 \<and> n * 8 - i * 8 - 8 < 0x40) s of None \<Rightarrow> None
     | Some x \<Rightarrow> oreturn (cr xor crc32_sliceby8_table.[unat i].[unat ((lew bs xor UCAST(32 \<rightarrow> 64) c >>
        unat (n * 8 - i * 8 - 8)) && 0xFF)], i + 1) s) (cr, i) s =
      Some (cr xor (crc32_shift ^^ (8 * (N - (N - unat i - 1)))) (y (N - unat i - 1)), i + 1)"
    if "i < n" for cr i
  proof -
    note A = shift_amt[OF n8 that]
    have k: "N - unat i - 1 < N" "unat i < 8"
      using that n8 by (simp_all add: N_def word_less_nat_alt)
    have b: "(lew bs xor UCAST(32 \<rightarrow> 64) c >> unat (n * 8 - i * 8 - 8)) && 0xFF =
        UCAST(8 \<rightarrow> 64) (bs ! (N - unat i - 1) xor cb c (N - unat i - 1))"
      using byte_of_l[of bs "N - unat i - 1" c] A(1) k lb n8 by (simp add: N_def)
    have i8: "i < 8"
      using that n8 by (simp add: word_less_nat_alt)
    have lt: "UCAST(8 \<rightarrow> 64) x < 0x100" for x
    proof -
      have "unat (UCAST(8 \<rightarrow> 64) x) < 256"
        using unat_lt2p[of x] by (simp add: unat_ucast_upcast is_up)
      then show ?thesis
        by (simp add: word_less_nat_alt)
    qed
    have e: "Suc (unat i) = N - (N - unat i - 1)"
      using that by (simp add: N_def word_less_nat_alt)
    show ?thesis
      using A(2) i8 lt tab8[OF k(2), unfolded e] by (simp add: b oguard_def oreturn_def K_def y_def)
  qed
  show ?thesis
    unfolding crc32_update_no_xor_slice_by_n'_def bs_def[symmetric]
    apply (simp only: obind_def ld option.case crc0)
    apply (rule owhile_case_rule[where I = I and M = "measure (\<lambda>(cr, i). N - unat i)"])
    subgoal unfolding I_def by (simp add: xsum_zero)
    subgoal by simp
    subgoal for r r'
    proof -
      assume "I r s" and c: "(case r of (crc, i) \<Rightarrow> \<lambda>s. i < n) s" and B: "(case r of (cr, i) \<Rightarrow> \<lambda>s. case oguard (\<lambda>_. (lew bs xor UCAST(32 \<rightarrow> 64) c >> unat (n * 8 - i * 8 - 8)) && 0xFF < 0x100 \<and>
        i < 8 \<and> n * 8 - i * 8 - 8 < 0x40) s of None \<Rightarrow> None
     | Some x \<Rightarrow> oreturn (cr xor crc32_sliceby8_table.[unat i].[unat ((lew bs xor UCAST(32 \<rightarrow> 64) c >>
        unat (n * 8 - i * 8 - 8)) && 0xFF)], i + 1) s) s = Some r'"
      obtain cr i where r: "r = (cr, i)"
        by (cases r)
      have il: "i < n"
        using c r by simp
      have r': "snd r' = i + 1"
        using B step[OF il, of cr] r by simp
      have u1: "unat (i + 1) = unat i + 1"
        using il n8 by (simp add: unat_add_lem[THEN iffD1] word_less_nat_alt)
      have "unat i < N"
        using il by (simp add: N_def word_less_nat_alt)
      then show ?thesis
        using r r' u1 by (cases r') simp
    qed
    subgoal for r r'
    proof -
      assume "I r s" "(case r of (crc, i) \<Rightarrow> \<lambda>s. i < n) s" and B: "(case r of (cr, i) \<Rightarrow> \<lambda>s. case oguard (\<lambda>_. (lew bs xor UCAST(32 \<rightarrow> 64) c >> unat (n * 8 - i * 8 - 8)) && 0xFF < 0x100 \<and>
        i < 8 \<and> n * 8 - i * 8 - 8 < 0x40) s of None \<Rightarrow> None
     | Some x \<Rightarrow> oreturn (cr xor crc32_sliceby8_table.[unat i].[unat ((lew bs xor UCAST(32 \<rightarrow> 64) c >>
        unat (n * 8 - i * 8 - 8)) && 0xFF)], i + 1) s) s = Some r'"
      then obtain cr i where r: "r = (cr, i)" and il: "i < n" and ui: "unat i \<le> N"
        and cr: "cr = drop_bit (8 * N) c xor xsum (\<lambda>k. if N - unat i \<le> k then (crc32_shift ^^ (8 * (N - k))) (y k) else 0) N"
        unfolding I_def by (auto split: prod.splits)
      have r': "r' = (cr xor (crc32_shift ^^ (8 * (N - (N - unat i - 1)))) (y (N - unat i - 1)), i + 1)"
        using B step[OF il, of cr] r by simp
      have u1: "unat (i + 1) = unat i + 1"
        using il n8 by (simp add: unat_add_lem[THEN iffD1] word_less_nat_alt)
      have lt: "unat i < N"
        using il by (simp add: N_def word_less_nat_alt)
      have th: "xsum (\<lambda>k. if N - (unat i + 1) \<le> k then (crc32_shift ^^ (8 * (N - k))) (y k) else 0) N =
          xsum (\<lambda>k. if Suc (N - (unat i + 1)) \<le> k then (crc32_shift ^^ (8 * (N - k))) (y k) else 0) N xor
          (crc32_shift ^^ (8 * (N - (N - (unat i + 1))))) (y (N - (unat i + 1)))"
        using lt by (intro xsum_thresh) simp
      have sx: "Suc (N - (unat i + 1)) = N - unat i"
        using lt by simp
      show ?thesis
        unfolding I_def r' using lt cr th sx u1 by (simp add: xor.assoc)
    qed
    subgoal for r
      using step[of "snd r" "fst r"] by (auto simp: I_def split: prod.splits)
    subgoal for r
    proof -
      assume "I r s" "\<not> (case r of (crc, i) \<Rightarrow> \<lambda>s. i < n) s"
      then obtain cr i where r: "r = (cr, i)" and ui: "unat i \<le> N" and ni: "\<not> i < n"
        and cr: "cr = drop_bit (8 * N) c xor xsum (\<lambda>k. if N - unat i \<le> k then (crc32_shift ^^ (8 * (N - k))) (y k) else 0) N"
        unfolding I_def by (auto split: prod.splits)
      have "unat i = N"
        using ui ni by (simp add: N_def word_less_nat_alt)
      then have "cr = nx c bs"
        using cr unfolding nx_sum lb by (simp add: y_def)
      then show ?thesis
        using r by (simp add: oreturn_def K_def)
    qed
    done
qed


subsection \<open>The whole buffer\<close>

lemma heap_bytes_sub:
  "m + k \<le> N \<Longrightarrow> heap_bytes s (p +\<^sub>p int m) k = take k (drop m (heap_bytes s p N))"
  by (rule nth_equalityI) (simp_all add: ptr_add_add8 add.commute)

lemma heap_bytes_sub':
  fixes m :: "addr_bitsize word"
  shows "unat m + k \<le> N \<Longrightarrow> heap_bytes s (p +\<^sub>p uint m) k = take k (drop (unat m) (heap_bytes s p N))"
  by (rule nth_equalityI) (simp_all add: ptr_add_add8 add.commute)

lemma and_f8:
  fixes len :: "addr_bitsize word"
  shows "unat (len && not7) = unat len div 8 * 8"
proof -
  have m: "(not7 :: addr_bitsize word) = NOT (mask 3)"
    by eval
  have "len && not7 = push_bit 3 (drop_bit 3 len)"
    unfolding m by (rule bit_word_eqI) (auto simp: bit_simps)
  moreover have "unat len div 8 * 8 < 2 ^ LENGTH(addr_bitsize)"
    using unat_lt2p[of len] by (simp add: order_le_less_trans)
  ultimately show ?thesis
    by (simp add: unsigned_push_bit_eq unsigned_drop_bit_eq push_bit_eq_mult drop_bit_eq_div
        take_bit_nat_eq_self_iff) (simp add: unat_div unat_mult_lem[THEN iffD1])
qed

lemma no_xor'_correct:
  fixes p :: "c_char ptr" and c :: "32 word" and len :: "addr_bitsize word"
  assumes v: "\<forall>k < unat len. IS_VALID(8 word) s (ubuf p +\<^sub>p int k)"
  shows "crc32_update_no_xor' c p len s = Some (nx c (heap_bytes s (ubuf p) (unat len)))"
proof -
  define bs where "bs = heap_bytes s (ubuf p) (unat len)"
  define A where "A = len && not7"
  have uA: "unat A = unat len div 8 * 8"
    unfolding A_def by (rule and_f8)
  have Al: "unat A \<le> unat len" "unat len - unat A < 8"
    using uA by simp_all
  define I where "I = (\<lambda>(cr :: 32 word, m :: addr_bitsize word) (_ :: lifted_globals).
    unat m \<le> unat A \<and> unat m mod 8 = 0 \<and> cr = nx c (take (unat m) bs))"
  have vm: "\<forall>k < j. IS_VALID(8 word) s (ubuf (p +\<^sub>p uint m) +\<^sub>p int k)"
    if "unat m + j \<le> unat len" for m :: "addr_bitsize word" and j
  proof (intro allI impI)
    fix k
    assume kj: "k < j"
    have "IS_VALID(8 word) s (ubuf p +\<^sub>p int (unat m + k))"
      by (rule v[rule_format]) (use that kj in simp)
    moreover have "ubuf (p +\<^sub>p uint m) +\<^sub>p int k = ubuf p +\<^sub>p int (unat m + k)"
      by (simp add: ptr_add_add8 ubuf_simps)
    ultimately show "IS_VALID(8 word) s (ubuf (p +\<^sub>p uint m) +\<^sub>p int k)"
      by simp
  qed
  have hm: "heap_bytes s (ubuf (p +\<^sub>p uint m)) j = take j (drop (unat m) bs)"
    if "unat m + j \<le> unat len" for m :: "addr_bitsize word" and j
    using heap_bytes_sub'[where p = "ubuf p", OF that] by (simp add: bs_def ubuf_simps)
  have step: "unat m + 8 \<le> unat A \<and> unat m + 8 \<le> unat len \<and> unat (m + 8) = unat m + 8 \<and>
      crc32_update_no_xor_slice_by_8' cr (p +\<^sub>p uint m) s = Some (nx c (take (unat m + 8) bs))"
    if "I (cr, m) s" "m < A" for cr m
  proof -
    have i: "unat m \<le> unat A" "unat m mod 8 = 0" "cr = nx c (take (unat m) bs)"
      using that(1) unfolding I_def by simp_all
    have "unat m < unat A"
      using that(2) by (simp add: word_less_nat_alt)
    then have m8: "unat m + 8 \<le> unat A"
      using i(2) uA by (auto simp: mod_eq_0_iff_dvd dvd_def)
    then have ml: "unat m + 8 \<le> unat len"
      using Al by simp
    have u8: "unat (m + 8) = unat m + 8"
      using ml unat_lt2p[of len] by (simp add: unat_add_lem[THEN iffD1])
    have "nx cr (take 8 (drop (unat m) bs)) = nx c (take (unat m + 8) bs)"
      unfolding i(3) nx_append[symmetric] by (simp add: take_add)
    then show ?thesis
      using slice8'_correct[OF vm[OF ml], of cr] hm[OF ml] ml u8 m8 by simp
  qed
  show ?thesis
    unfolding crc32_update_no_xor'_def bs_def[symmetric] A_def[symmetric]
    apply (simp only: obind_def)
    apply (rule owhile_case_rule[where I = I and M = "measure (\<lambda>(cr, m). unat A - unat m)"])
    subgoal unfolding I_def by (simp add: nx_def)
    subgoal by simp
    subgoal for r r'
      using step[of "fst r" "snd r"] by (cases r) (auto simp: oreturn_def K_def)
    subgoal for r r'
      using step[of "fst r" "snd r"] by (cases r) (auto simp: oreturn_def K_def I_def take_add)
    subgoal for r
      using step[of "fst r" "snd r"] by (cases r) auto
    subgoal for r
    proof -
      assume "I r s" "\<not> (case r of (crc, n) \<Rightarrow> \<lambda>s. n < A) s"
      then obtain cr m where r: "r = (cr, m)" and mA: "unat m = unat A"
        and cr: "cr = nx c (take (unat m) bs)"
        unfolding I_def by (cases r) (auto simp: word_less_nat_alt)
      show ?thesis
      proof (cases "m < len")
        case True
        have ul: "unat (len - m) = unat len - unat m"
          using True by (simp add: unat_sub word_le_nat_alt word_less_nat_alt)
        have n8: "unat (len - m) < 8"
          using ul mA Al by simp
        have lm: "unat m + unat (len - m) \<le> unat len"
          using ul mA Al by simp
        have "nx cr (heap_bytes s (ubuf (p +\<^sub>p uint m)) (unat (len - m))) = nx c bs"
          unfolding hm[OF lm] cr nx_append[symmetric] by (simp add: ul bs_def)
        then show ?thesis
          using slicen'_correct[OF n8 vm[OF lm], of cr] True r by (simp add: ocondition_def)
      next
        case False
        then have "unat m = unat len"
          using mA Al by (simp add: word_less_nat_alt)
        then show ?thesis
          using False r cr by (simp add: ocondition_def oreturn_def K_def bs_def)
      qed
    qed
    done
qed

lemma crc32_update'_correct:
  fixes p :: "c_char ptr" and c :: "32 word" and len :: "addr_bitsize word"
  assumes v: "\<forall>k < unat len. IS_VALID(8 word) s (ubuf p +\<^sub>p int k)"
  shows "crc32_update' c p len s = Some (rfc_crc32_update c (heap_bytes s (ubuf p) (unat len)))"
  unfolding crc32_update'_def using no_xor'_correct[OF v]
  by (simp add: obind_def oreturn_def K_def xor_ones32 rfc_crc32_update_nx)


section \<open>The CRC of \<open>util.c\<close>: \<open>updcrc\<close>\<close>

text \<open>The CRC register after \<open>crc32_update\<close> on the bytes \<open>bs\<close>, as \<open>updcrc\<close> stores it.\<close>

definition crc_step :: "ulg \<Rightarrow> 8 word list \<Rightarrow> ulg" where
  "crc_step c bs = ulg_of_u32 (rfc_crc32_update (u32_of_ulg c) bs)"

theorem updcrc'_correct:
  fixes s :: lifted_globals and p :: "8 word ptr" and n :: "32 word"
  assumes v: "p \<noteq> NULL \<Longrightarrow> \<forall>i < unat n. IS_VALID(8 word) s (p +\<^sub>p int i)"
  defines "c \<equiv> (if p = NULL then 0 else crc_step (crc_'' s) (heap_bytes s p (unat n)))"
  shows "updcrc' p n \<bullet> s \<lbrace>\<lambda>r t. r = Result c \<and> t = s\<lparr>crc_'' := c\<rparr>\<rbrace>"
proof (cases "p = NULL")
  case True
  then show ?thesis
    unfolding updcrc'_def c_def by runs_to_vcg simp_all
next
  case False
  have vs: "\<forall>i < unat (ulg_of_u32 n :: ulg). IS_VALID(8 word) s (ubuf (sbuf p) +\<^sub>p int i)"
    using v False unat_ulg_of_u32[of n] by simp
  have cu: "crc32_update' (u32_of_ulg (crc_'' s)) (sbuf p) (ulg_of_u32 n) s =
      Some (rfc_crc32_update (u32_of_ulg (crc_'' s)) (heap_bytes s p (unat n)))"
    using crc32_update'_correct[OF vs] unat_ulg_of_u32[of n] by simp
  show ?thesis
    unfolding updcrc'_def c_def if_not_P[OF False] using cu False
    by runs_to_vcg (simp_all add: crc_step_def runs_to_iff)
qed

lemma sint64_add:
  fixes w :: "64 signed word"
  assumes "0 \<le> sint w + x" "sint w + x < 2 ^ 63"
  shows "sint (w + word_of_int x) = sint w + x"
proof -
  have e1: "(word_of_int (sint w + x) :: 64 signed word) = word_of_int (sint w) + word_of_int x"
    by (rule of_int_add)
  have e2: "(word_of_int (sint w) :: 64 signed word) = w"
    by (rule word_sint.Rep_inverse)
  have "w + word_of_int x = word_of_int (sint w + x)"
    unfolding e1 e2 ..
  moreover have "sint (word_of_int (sint w + x) :: 64 signed word) = sint w + x"
    using assms by (intro sint_of_int_eq) simp_all
  ultimately show ?thesis
    by simp
qed


lemma valid8_nonnull: "IS_VALID(8 word) s p \<Longrightarrow> p \<noteq> NULL"
  using ptr_valid_c_guard[of "heap_typing s" p] c_guard_NULL_simp by auto

section \<open>The CRC of data passed to \<open>updcrc\<close> in chunks\<close>

text \<open>
  \<open>crc_of c bs\<close>: the CRC register \<open>c\<close> results from \<open>updcrc\<close> on some nonempty chunks of the
  bytes \<open>bs\<close>, starting from the initial value 0.  By \<open>crc_of_unique\<close> below, \<open>c\<close> is the
  CRC of \<open>bs\<close>, however the bytes were split into chunks.
\<close>

definition crc_of :: "addr_bitsize word \<Rightarrow> 8 word list \<Rightarrow> bool" where
  "crc_of c bs \<longleftrightarrow> (\<exists>chs. (\<forall>ch \<in> set chs. ch \<noteq> []) \<and> concat chs = bs \<and> c = foldl crc_step 0 chs)"

lemma crc_of_Nil: "crc_of 0 []"
  unfolding crc_of_def by (intro exI[of _ "[]"]) simp

lemma crc_of_Nil_iff: "crc_of c [] \<longleftrightarrow> c = 0"
proof
  assume "crc_of c []"
  then obtain chs where c: "\<forall>ch \<in> set chs. ch \<noteq> []" "concat chs = []" "c = foldl crc_step 0 chs"
    unfolding crc_of_def by blast
  then have "chs = []"
    by (cases chs) auto
  then show "c = 0"
    using c(3) by simp
next
  assume "c = 0"
  then show "crc_of c []"
    using crc_of_Nil by simp
qed

lemma crc_of_append:
  assumes "crc_of c bs"
  shows "crc_of (if ys = [] then c else crc_step c ys) (bs @ ys)"
proof -
  obtain chs where c: "\<forall>ch \<in> set chs. ch \<noteq> []" "concat chs = bs" "c = foldl crc_step 0 chs"
    using assms unfolding crc_of_def by blast
  show ?thesis
  proof (cases "ys = []")
    case True
    then show ?thesis
      using assms by simp
  next
    case False
    then show ?thesis
      unfolding crc_of_def using c by (intro exI[of _ "chs @ [ys]"]) auto
  qed
qed

lemma crc_step_append:
  shows "crc_step (crc_step c xs) ys = crc_step c (xs @ ys)"
proof -
  have "u32_of_ulg (ulg_of_u32 x :: ulg) = x" for x :: "32 word"
    by (rule word_eqI) (auto simp: bit_simps)
  then show ?thesis
    unfolding crc_step_def by (simp add: rfc_crc32_update_append)
qed

lemma foldl_crc_step:
  assumes "chs \<noteq> []"
  shows "foldl crc_step 0 chs = crc_step 0 (concat chs)"
  using assms
proof (induction chs rule: rev_induct)
  case Nil
  then show ?case
    by simp
next
  case (snoc ch chs)
  show ?case
  proof (cases "chs = []")
    case True
    then show ?thesis
      by simp
  next
    case False
    then show ?thesis
      using snoc.IH crc_step_append by simp
  qed
qed

lemma crc_of_unique:
  assumes "crc_of c1 bs" "crc_of c2 bs"
  shows "c1 = c2"
proof (cases "bs = []")
  case True
  then show ?thesis
    using assms(1,2) by (simp add: crc_of_Nil_iff)
next
  case False
  have "c = crc_step 0 bs" if cb: "crc_of c bs" for c
  proof -
    obtain chs where c: "concat chs = bs" "c = foldl crc_step 0 chs"
      using cb unfolding crc_of_def by blast
    have "chs \<noteq> []"
      using c(1) False by auto
    then show ?thesis
      using c foldl_crc_step by simp
  qed
  then have "c1 = crc_step 0 bs" "c2 = crc_step 0 bs"
    using assms(1,2) by blast+
  then show ?thesis
    by simp
qed

end
