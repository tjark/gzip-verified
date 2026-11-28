theory Huft_Sort
  imports Huft_Code
begin

section \<open>The symbols in the order of \<open>huft_sort\<close>\<close>

text \<open>
  \<open>huft_sort\<close> lists the symbols with non-zero code length by length, and within a length by
  symbol. The \<open>m\<close>-th code of the canonical code is that of the \<open>m\<close>-th symbol in this order.
\<close>

definition filt :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "filt ls k = filter (\<lambda>s. ls ! s = k) [0..<length ls]"

definition syms :: "nat list \<Rightarrow> nat \<Rightarrow> nat list" where
  "syms ls G = concat (map (filt ls) [1..<Suc G])"

definition rank :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "rank ls s = length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s])"

definition idx :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "idx ls s = (\<Sum>j\<in>{1..<ls ! s}. count_list ls j) + rank ls s"

lemma map_const: "(\<forall>x\<in>set xs. f x = c) \<Longrightarrow> map f xs = replicate (length xs) c"
  by (induction xs) auto

lemma length_filt: "length (filt ls k) = count_list ls k"
  by (simp add: filt_def length_filter_nth_eq_count)

lemma length_concat_filt: "length (concat (map (filt ls) [a..<b])) = (\<Sum>j\<in>{a..<b}. count_list ls j)"
  by (induction b) (simp_all add: length_filt)

lemma filt_split:
  assumes "s < length ls"
  shows "filt ls (ls ! s) = filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s] @ s # filter (\<lambda>s'. ls ! s' = ls ! s) [Suc s..<length ls]"
proof -
  have "[0..<length ls] = [0..<s] @ s # [Suc s..<length ls]"
    using upt_add_eq_append[of 0 s "length ls - s"] upt_conv_Cons[of s "length ls"] assms by simp
  then show ?thesis
    by (simp add: filt_def)
qed

lemma syms_split:
  assumes "1 \<le> k" "k \<le> G"
  shows "syms ls G = concat (map (filt ls) [1..<k]) @ filt ls k @ concat (map (filt ls) [Suc k..<Suc G])"
proof -
  have "[1..<Suc G] = [1..<k] @ k # [Suc k..<Suc G]"
    using assms by (metis le_SucI upt_add_eq_append upt_conv_Cons le_imp_less_Suc le_add_diff_inverse)
  then show ?thesis
    by (simp add: syms_def)
qed

lemma take_syms:
  assumes "s < length ls" "1 \<le> ls ! s" "ls ! s \<le> G"
  shows "take (idx ls s) (syms ls G) = concat (map (filt ls) [1..<ls ! s]) @ filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s]"
    "syms ls G ! idx ls s = s"
proof -
  let ?A = "concat (map (filt ls) [1..<ls ! s])" and ?B = "filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s]"
  have e: "syms ls G = ?A @ ?B @ s # (filter (\<lambda>s'. ls ! s' = ls ! s) [Suc s..<length ls] @
      concat (map (filt ls) [Suc (ls ! s)..<Suc G]))"
    using syms_split[OF assms(2,3)] filt_split[OF assms(1)] by simp
  have l: "idx ls s = length ?A + length ?B"
    by (simp add: idx_def rank_def length_concat_filt)
  show "take (idx ls s) (syms ls G) = ?A @ ?B"
    by (simp add: e l)
  show "syms ls G ! idx ls s = s"
    by (simp add: e l nth_append)
qed

lemma set_filt: "set (filt ls k) = {s. s < length ls \<and> ls ! s = k}"
  by (auto simp: filt_def)

lemma map_nth_filt: "map ((!) ls) (filt ls k) = replicate (count_list ls k) k"
proof -
  have "\<forall>x\<in>set (map ((!) ls) (filt ls k)). x = k"
    by (simp add: set_filt)
  then show ?thesis
    using map_const[of "map ((!) ls) (filt ls k)" id k] by (simp add: length_filt map_const)
qed

lemma map_syms: "map ((!) ls) (concat (map (filt ls) [a..<b])) = concat (map (\<lambda>k. replicate (count_list ls k) k) [a..<b])"
  by (simp add: map_concat map_nth_filt comp_def)

lemma sorted_concat_replicate:
  "sorted (concat (map (\<lambda>k. replicate (c k) k) [a..<b]))"
proof (induction b)
  case (Suc b)
  show ?case
  proof (cases "a \<le> b")
    case True
    then have "[a..<Suc b] = [a..<b] @ [b]"
      by simp
    then show ?thesis
      using Suc by (auto simp: sorted_append)
  qed (simp)
qed simp

text \<open>Sum of the code sizes of the codes before symbol \<open>s\<close>.\<close>

lemma sum_take_syms:
  assumes "s < length ls" "1 \<le> ls ! s" "ls ! s \<le> G"
  shows "sum_list (map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (take (idx ls s) (syms ls G))) =
    (\<Sum>j\<in>{1..<ls ! s}. count_list ls j * 2 ^ (G - j)) + rank ls s * 2 ^ (G - ls ! s)"
proof -
  have A: "sum_list (map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (concat (map (filt ls) [a..<b]))) =
      (\<Sum>j\<in>{a..<b}. count_list ls j * 2 ^ (G - j))" for a b
  proof (induction b)
    case (Suc b)
    have "sum_list (map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (filt ls b)) = count_list ls b * 2 ^ (G - b)"
    proof -
      have "map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (filt ls b) = map (\<lambda>x. 2 ^ (G - x)) (map ((!) ls) (filt ls b))"
        by simp
      then show ?thesis
        by (simp add: map_nth_filt sum_list_replicate)
    qed
    then show ?case
      using Suc by (cases "a \<le> b") simp_all
  qed simp
  have B: "sum_list (map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s])) =
      rank ls s * 2 ^ (G - ls ! s)"
  proof -
    have "map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s]) =
        replicate (rank ls s) (2 ^ (G - ls ! s))"
      unfolding rank_def by (rule map_const) simp
    then show ?thesis
      by (simp add: sum_list_replicate)
  qed
  show ?thesis
    using take_syms(1)[OF assms] A B by simp
qed

lemma idx_less:
  assumes "s < length ls" "1 \<le> ls ! s" "ls ! s \<le> G"
  shows "idx ls s < length (syms ls G)"
proof -
  have "length (take (idx ls s) (syms ls G)) = idx ls s"
    using take_syms(1)[OF assms] by (simp add: idx_def rank_def length_concat_filt)
  moreover have "s \<in> set (filt ls (ls ! s))"
    using assms by (simp add: set_filt)
  then have "length (syms ls G) > length (concat (map (filt ls) [1..<ls ! s])) + rank ls s"
    using syms_split[OF assms(2,3), of ls] filt_split[OF assms(1)] by (simp add: rank_def)
  ultimately show ?thesis
    by (simp add: idx_def length_concat_filt)
qed

text \<open>The code sequence of \<open>huft_build\<close>: the real codes followed by \<open>y\<close> dummy codes.\<close>

definition hks :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list" where
  "hks ls G y = map ((!) ls) (syms ls G) @ replicate y G"

lemma map_nth_syms: "map ((!) ls) (syms ls G) = concat (map (\<lambda>k. replicate (count_list ls k) k) [1..<Suc G])"
  unfolding syms_def by (rule map_syms)

lemma hks_code_seq: "1 \<le> G \<Longrightarrow> code_seq (hks ls G y) G"
proof
  show "sorted (hks ls G y)"
  proof -
    have "\<forall>x\<in>set (map ((!) ls) (syms ls G)). x \<le> G"
      unfolding map_nth_syms by auto
    then show ?thesis
      unfolding hks_def using sorted_concat_replicate[of "count_list ls" 1 "Suc G"]
      by (auto simp: sorted_append map_nth_syms)
  qed
  fix k assume "1 \<le> G" "k \<in> set (hks ls G y)"
  then show "1 \<le> k \<and> k \<le> G"
    unfolding hks_def map_nth_syms by (auto split: if_splits)
qed

lemma next_code_count:
  "next_code ls k = (\<Sum>j\<in>{1..<k}. count_list ls j * 2 ^ (k - j))"
proof -
  have "next_code ls k = (\<Sum>j<k. bl_count ls j * 2 ^ (k - j))"
    by (rule next_code_sum)
  also have "\<dots> = (\<Sum>j\<in>{1..<k}. bl_count ls j * 2 ^ (k - j))"
  proof (cases k)
    case (Suc k')
    have "{..<k} = insert 0 {1..<k}"
      using Suc by auto
    then show ?thesis
      by (simp add: bl_count_def)
  qed simp
  also have "\<dots> = (\<Sum>j\<in>{1..<k}. count_list ls j * 2 ^ (k - j))"
    by (rule sum.cong) (auto simp: bl_count_def)
  finally show ?thesis .
qed

theorem hks_code:
  assumes G: "1 \<le> G" and s: "s < length ls" "1 \<le> ls ! s" "ls ! s \<le> G"
  shows "idx ls s < length (hks ls G y)" "hks ls G y ! idx ls s = ls ! s"
    "code_seq.cv (hks ls G y) G (idx ls s) = code_of ls s"
    "code_seq.cv_bits (hks ls G y) G (idx ls s) = code_bits ls s"
proof -
  interpret c: code_seq "hks ls G y" G
    by (rule hks_code_seq[OF G])
  let ?k = "ls ! s" and ?i = "idx ls s"
  have il: "?i < length (syms ls G)"
    by (rule idx_less[OF s])
  show il': "?i < length (hks ls G y)"
    using il by (simp add: hks_def)
  show K: "hks ls G y ! ?i = ?k"
    using il take_syms(2)[OF s] by (simp add: hks_def nth_append)
  have "c.cv_pos ?i = sum_list (map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (take ?i (syms ls G)))"
  proof -
    have "c.cv_pos ?i = (\<Sum>m'<?i. 2 ^ (G - hks ls G y ! m'))"
      by (simp add: c.cv_pos_def)
    also have "\<dots> = (\<Sum>m'<?i. 2 ^ (G - ls ! (syms ls G ! m')))"
      by (rule sum.cong) (use il in \<open>simp_all add: hks_def nth_append\<close>)
    also have "\<dots> = sum_list (map (\<lambda>s'. (2::nat) ^ (G - ls ! s')) (take ?i (syms ls G)))"
      using il by (simp add: sum_list_sum_nth lessThan_atLeast0 min_def)
    finally show ?thesis .
  qed
  also have "\<dots> = (\<Sum>j\<in>{1..<?k}. count_list ls j * 2 ^ (G - j)) + rank ls s * 2 ^ (G - ?k)"
    by (rule sum_take_syms[OF s])
  also have "\<dots> = (next_code ls ?k + rank ls s) * 2 ^ (G - ?k)"
  proof -
    have "(\<Sum>j\<in>{1..<?k}. count_list ls j * 2 ^ (G - j)) = (\<Sum>j\<in>{1..<?k}. count_list ls j * 2 ^ (?k - j)) * 2 ^ (G - ?k)"
      unfolding sum_distrib_right
    proof (rule sum.cong)
      fix j assume "j \<in> {1..<?k}"
      then have "(2::nat) ^ (G - j) = 2 ^ (?k - j) * 2 ^ (G - ?k)"
        using s by (simp flip: power_add)
      then show "count_list ls j * 2 ^ (G - j) = count_list ls j * 2 ^ (?k - j) * 2 ^ (G - ?k)"
        by simp
    qed simp
    then show ?thesis
      by (simp add: next_code_count algebra_simps)
  qed
  finally have "c.cv_pos ?i = (next_code ls ?k + rank ls s) * 2 ^ (G - ?k)" .
  then show cv: "c.cv ?i = code_of ls s"
    using K by (simp add: c.cv_def code_of_def rank_def)
  show "c.cv_bits ?i = code_bits ls s"
    using K cv by (simp add: c.cv_bits_def code_bits_msb)
qed

end
