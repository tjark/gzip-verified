theory Deflate_Huffman
  imports Deflate_Spec
begin

section \<open>Canonical Huffman codes are prefix-free\<close>

text \<open>
  If the code lengths satisfy the Kraft inequality, the canonical code of RFC 1951 is
  prefix-free, so \<open>decode_sym\<close> recovers each encoded symbol.
\<close>

subsection \<open>Bits of numbers, most significant bit first\<close>

definition msb_bits :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "msb_bits l c = map (\<lambda>i. bit c (l - Suc i)) [0..<l]"

lemma length_msb_bits [simp]: "length (msb_bits l c) = l"
  by (simp add: msb_bits_def)

lemma code_bits_msb: "code_bits ls s = msb_bits (ls ! s) (code_of ls s)"
  by (simp add: code_bits_def msb_bits_def)

lemma msb_bits_add:
  "msb_bits (l + k) c = msb_bits l (c div 2 ^ k) @ msb_bits k c"
proof (rule nth_equalityI)
  fix i assume "i < length (msb_bits (l + k) c)"
  then have i: "i < l + k" by simp
  show "msb_bits (l + k) c ! i = (msb_bits l (c div 2 ^ k) @ msb_bits k c) ! i"
  proof (cases "i < l")
    case True
    then have e: "l + k - Suc i = k + (l - Suc i)" by simp
    have "c div 2 ^ (l + k - Suc i) = c div 2 ^ k div 2 ^ (l - Suc i)"
      by (simp only: e power_add div_mult2_eq)
    with True show ?thesis
      by (simp add: msb_bits_def nth_append bit_iff_odd_drop_bit drop_bit_eq_div)
  next
    case False
    then have e: "l + k - Suc i = k - Suc (i - l)" using i by simp
    have n: "i - l < k" using False i by simp
    from False i n show ?thesis
      by (simp add: msb_bits_def nth_append e)
  qed
qed simp

lemma msb_bits_inj:
  assumes "msb_bits l a = msb_bits l b" "a < 2 ^ l" "b < 2 ^ l"
  shows "a = b"
proof (rule bit_eqI)
  fix n
  show "bit a n \<longleftrightarrow> bit b n"
  proof (cases "n < l")
    case True
    then have "msb_bits l a ! (l - Suc n) = msb_bits l b ! (l - Suc n)"
      using assms(1) by simp
    with True show ?thesis
      by (simp add: msb_bits_def Suc_diff_Suc)
  next
    case False
    with assms(2,3) show ?thesis
      by (metis bit_take_bit_iff take_bit_nat_eq_self_iff)
  qed
qed

lemma prefix_msb_bits:
  assumes "l \<le> l'" "c < 2 ^ l" "c' < 2 ^ l'"
  shows "prefix (msb_bits l c) (msb_bits l' c') \<longleftrightarrow> c' div 2 ^ (l' - l) = c"
proof -
  have split: "msb_bits l' c' = msb_bits l (c' div 2 ^ (l' - l)) @ msb_bits (l' - l) c'"
    using msb_bits_add[of l "l' - l" c'] assms(1) by simp
  have small: "c' div 2 ^ (l' - l) < 2 ^ l"
    using assms by (metis le_add_diff_inverse less_mult_imp_div_less power_add)
  show ?thesis
  proof
    assume "prefix (msb_bits l c) (msb_bits l' c')"
    then have "msb_bits l c = msb_bits l (c' div 2 ^ (l' - l))"
      unfolding split by (metis append_eq_append_conv length_msb_bits prefix_def prefix_length_le same_prefix_prefix)
    then show "c' div 2 ^ (l' - l) = c"
      using msb_bits_inj small assms(2) by metis
  qed (simp add: split)
qed

subsection \<open>Counting and the Kraft inequality\<close>

lemma next_code_sum: "next_code ls l = (\<Sum>j<l. bl_count ls j * 2 ^ (l - j))"
proof (induction l)
  case (Suc l)
  have "(\<Sum>j<Suc l. bl_count ls j * 2 ^ (Suc l - j)) =
        2 * (\<Sum>j<l. bl_count ls j * 2 ^ (l - j)) + 2 * bl_count ls l"
    by (simp add: sum_distrib_left Suc_diff_le mult.left_commute)
  with Suc show ?case
    by simp
qed simp

text \<open>The canonical codes of length \<open>l\<close> are \<open>next_code ls l + k\<close> for \<open>k < bl_count ls l\<close>.\<close>

lemma length_filter_nth_eq_count:
  "length (filter (\<lambda>i. xs ! i = x) [0..<length xs]) = count_list xs x"
proof (induction xs rule: rev_induct)
  case (snoc a xs)
  have "filter (\<lambda>i. (xs @ [a]) ! i = x) [0..<length xs] = filter (\<lambda>i. xs ! i = x) [0..<length xs]"
    by (rule filter_cong) (auto simp: nth_append)
  with snoc show ?case
    by simp
qed simp

lemma count_same_less_bl_count:
  assumes "s < length ls" "ls ! s \<noteq> 0"
  shows "length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s]) < bl_count ls (ls ! s)"
proof -
  have "length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s]) <
        length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<Suc s])"
    by simp
  also have "\<dots> \<le> length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<length ls])"
  proof -
    have "[0..<length ls] = [0..<Suc s] @ [Suc s..<length ls]"
      using assms(1) by (metis Suc_leI le0 upt_add_eq_append le_add_diff_inverse)
    then show ?thesis
      by simp
  qed
  also have "\<dots> = count_list ls (ls ! s)"
    by (rule length_filter_nth_eq_count)
  finally show ?thesis
    using assms(2) by (simp add: bl_count_def)
qed

lemma next_code_mono_step:
  "l < l' \<Longrightarrow> 2 ^ (l' - l) * (next_code ls l + bl_count ls l) \<le> next_code ls l'"
proof (induction l' rule: less_induct)
  case (less l')
  then obtain k where k: "l' = Suc k" "l \<le> k"
    by (metis Suc_le_eq less_imp_Suc_add le_add1)
  show ?case
  proof (cases "l = k")
    case True
    with k show ?thesis by simp
  next
    case False
    with k less.IH[of k] have "2 ^ (k - l) * (next_code ls l + bl_count ls l) \<le> next_code ls k"
      by simp
    with k show ?thesis
      by (simp add: Suc_diff_le)
  qed
qed

definition kraft_ok :: "nat list \<Rightarrow> bool" where
  "kraft_ok ls \<longleftrightarrow> (\<forall>l. next_code ls l + bl_count ls l \<le> 2 ^ l)"

lemma code_of_less:
  assumes "kraft_ok ls" "s < length ls" "ls ! s \<noteq> 0"
  shows "code_of ls s < 2 ^ (ls ! s)"
proof -
  have "code_of ls s < next_code ls (ls ! s) + bl_count ls (ls ! s)"
    using count_same_less_bl_count[OF assms(2,3)] by (simp add: code_of_def)
  also have "\<dots> \<le> 2 ^ (ls ! s)"
    using assms(1) by (simp add: kraft_ok_def)
  finally show ?thesis .
qed

text \<open>Distinct symbols have codes that are not prefixes of each other.\<close>

lemma code_of_inj_same_len:
  assumes "ls ! s = ls ! s'" "s < s'"
  shows "code_of ls s < code_of ls s'"
proof -
  have "[0..<s'] = [0..<s] @ s # [Suc s..<s']"
    using assms(2) upt_add_eq_append[of 0 s "s' - s"] by (simp add: upt_conv_Cons)
  then have "length (filter (\<lambda>x. ls ! x = ls ! s) [0..<s]) <
             length (filter (\<lambda>x. ls ! x = ls ! s) [0..<s'])"
    by simp
  with assms(1) show ?thesis
    by (simp add: code_of_def)
qed

lemma code_of_prefix_free:
  assumes "kraft_ok ls" "s < length ls" "s' < length ls" "ls ! s \<noteq> 0" "ls ! s' \<noteq> 0"
    and "s \<noteq> s'" "ls ! s \<le> ls ! s'"
  shows "code_of ls s' div 2 ^ (ls ! s' - ls ! s) \<noteq> code_of ls s"
proof (cases "ls ! s = ls ! s'")
  case True
  with assms(6) have "code_of ls s \<noteq> code_of ls s'"
    by (metis code_of_inj_same_len linorder_neqE_nat less_irrefl)
  with True show ?thesis
    by simp
next
  case False
  let ?l = "ls ! s" and ?l' = "ls ! s'"
  have lt: "?l < ?l'"
    using False assms(7) by simp
  have "code_of ls s < next_code ls ?l + bl_count ls ?l"
    using count_same_less_bl_count[OF assms(2,4)] by (simp add: code_of_def)
  moreover have "2 ^ (?l' - ?l) * (next_code ls ?l + bl_count ls ?l) \<le> code_of ls s'"
    using next_code_mono_step[OF lt, of ls] by (simp add: code_of_def)
  then have "next_code ls ?l + bl_count ls ?l \<le> code_of ls s' div 2 ^ (?l' - ?l)"
    by (simp add: div_greater_zero_iff le_div_geq mult.commute less_eq_div_iff_mult_less_eq)
  ultimately show ?thesis
    by simp
qed

lemma code_bits_not_prefix:
  assumes "kraft_ok ls" "s < length ls" "s' < length ls" "ls ! s \<noteq> 0" "ls ! s' \<noteq> 0"
    and "s \<noteq> s'"
  shows "\<not> prefix (code_bits ls s) (code_bits ls s')"
proof (cases "ls ! s \<le> ls ! s'")
  case True
  then show ?thesis
    unfolding code_bits_msb
    using prefix_msb_bits[OF True code_of_less[OF assms(1,2,4)] code_of_less[OF assms(1,3,5)]]
      code_of_prefix_free[OF assms True] by simp
next
  case False
  then show ?thesis
    by (metis code_bits_msb length_msb_bits prefix_length_le)
qed

theorem decode_sym_code_bits:
  assumes "kraft_ok ls" "s < length ls" "ls ! s \<noteq> 0"
    and "drop i bs = code_bits ls s @ rest"
  shows "decode_sym ls bs i = Some (s, i + ls ! s)"
proof -
  have no_other: "\<not> (ls ! s' \<noteq> 0 \<and> prefix (code_bits ls s') (drop i bs))"
    if "s' < length ls" "s' \<noteq> s" for s'
  proof
    assume s': "ls ! s' \<noteq> 0 \<and> prefix (code_bits ls s') (drop i bs)"
    then have "prefix (code_bits ls s') (code_bits ls s) \<or> prefix (code_bits ls s) (code_bits ls s')"
      using assms(4) by (metis prefix_def prefix_same_cases)
    with code_bits_not_prefix[OF assms(1) that(1) assms(2)] code_bits_not_prefix[OF assms(1,2) that(1)]
      s' assms(3) that(2) show False
      by blast
  qed
  have hit: "ls ! s \<noteq> 0 \<and> prefix (code_bits ls s) (drop i bs)"
    using assms(3,4) by simp
  have "find (\<lambda>s'. ls ! s' \<noteq> 0 \<and> prefix (code_bits ls s') (drop i bs)) [0..<length ls] = Some s"
    unfolding find_Some_iff
    using assms(2) hit no_other
    by (intro exI[of _ s]) (auto simp: nth_upt)
  then show ?thesis
    by (simp add: decode_sym_def)
qed

subsection \<open>Kraft inequality from the scaled Kraft sum\<close>

lemma kraft_count:
  "kraft m ls = (\<Sum>j\<in>set ls. if j = 0 then 0 else count_list ls j * 2 ^ (m - j))"
  unfolding kraft_def by (auto simp: sum_list_map_eq_sum_count intro!: sum.cong)

lemma sum_bl_count:
  assumes "\<forall>x\<in>set ls. x \<le> m"
  shows "kraft m ls = (\<Sum>j\<le>m. bl_count ls j * 2 ^ (m - j))"
proof -
  have "kraft m ls = (\<Sum>j\<in>set ls. bl_count ls j * 2 ^ (m - j))"
    unfolding kraft_count by (intro sum.cong) (auto simp: bl_count_def)
  also have "\<dots> = (\<Sum>j\<in>{..m}. bl_count ls j * 2 ^ (m - j))"
    using assms by (intro sum.mono_neutral_left) (auto simp: bl_count_def count_list_0_iff)
  finally show ?thesis .
qed

lemma kraft_okI:
  assumes "\<forall>x\<in>set ls. x \<le> m" "kraft m ls \<le> 2 ^ m"
  shows "kraft_ok ls"
  unfolding kraft_ok_def
proof
  fix l
  have nc: "next_code ls l + bl_count ls l = (\<Sum>j\<le>l. bl_count ls j * 2 ^ (l - j))"
    by (simp add: next_code_sum lessThan_Suc_atMost[symmetric])
  show "next_code ls l + bl_count ls l \<le> 2 ^ l"
  proof (cases "l \<le> m")
    case True
    have "2 ^ (m - l) * (\<Sum>j\<le>l. bl_count ls j * 2 ^ (l - j)) = (\<Sum>j\<le>l. bl_count ls j * 2 ^ (m - j))"
      using True by (simp add: sum_distrib_left mult.left_commute power_add[symmetric])
    also have "\<dots> \<le> (\<Sum>j\<le>m. bl_count ls j * 2 ^ (m - j))"
      using True by (intro sum_mono2) auto
    also have "\<dots> \<le> 2 ^ m"
      using sum_bl_count[OF assms(1)] assms(2) by simp
    also have "\<dots> = 2 ^ (m - l) * 2 ^ l"
      using True by (simp add: power_add[symmetric])
    finally show ?thesis
      using nc by simp
  next
    case False
    have zero: "bl_count ls j = 0" if "m < j" for j
      using assms(1) that by (auto simp: bl_count_def count_list_0_iff)
    have "(\<Sum>j\<le>l. bl_count ls j * 2 ^ (l - j)) = (\<Sum>j\<le>m. bl_count ls j * 2 ^ (l - j))"
      using False zero by (intro sum.mono_neutral_right) auto
    also have "\<dots> = 2 ^ (l - m) * (\<Sum>j\<le>m. bl_count ls j * 2 ^ (m - j))"
      using False by (simp add: sum_distrib_left mult.left_commute power_add[symmetric])
    also have "\<dots> \<le> 2 ^ (l - m) * 2 ^ m"
      using sum_bl_count[OF assms(1)] assms(2) by simp
    finally have le: "(\<Sum>j\<le>l. bl_count ls j * 2 ^ (l - j)) \<le> 2 ^ (l - m) * 2 ^ m" .
    have "2 ^ (l - m) * 2 ^ m = (2 :: nat) ^ l"
      using False by (simp flip: power_add)
    then show ?thesis
      unfolding nc using le by simp
  qed
qed

lemma fold_max_ge: "x \<in> set ls \<or> x \<le> m \<Longrightarrow> x \<le> fold max ls (m :: nat)"
proof (induction ls arbitrary: m)
  case (Cons a ls)
  from Cons.prems have "x = a \<or> x \<in> set ls \<or> x \<le> m"
    by simp
  then have "x \<in> set ls \<or> x \<le> max a m"
    by (elim disjE) (simp_all add: le_max_iff_disj)
  with Cons.IH show ?case
    by simp
qed simp

lemma huft_ok_kraft_ok: "huft_ok ls \<Longrightarrow> kraft_ok ls"
  unfolding huft_ok_def Let_def
proof (rule kraft_okI[of _ "fold max ls 0"])
  show "\<forall>x\<in>set ls. x \<le> fold max ls 0"
    using fold_max_ge by blast
qed (auto simp: less_imp_le)

end
