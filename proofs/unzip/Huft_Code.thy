theory Huft_Code
  imports Gzip.Deflate_Huffman
begin

section \<open>The code sequence processed by \<open>huft_build\<close>\<close>

text \<open>
  \<open>huft_build\<close> enumerates the codes in canonical order: by length, and within a length by
  symbol. \<open>ks\<close> is the list of their lengths, including the dummy codes of maximal length \<open>G\<close>
  that Gzip adds to complete an incomplete code. \<open>cv m\<close> is the value of code \<open>m\<close>, \<open>cv_pos m\<close> its
  position in \<open>[0, 2 ^ G)\<close> and \<open>cv_bits m\<close> its bits (most significant first).

  Names follow \<^file>\<open>../../code/gzip_core.c\<close>: parameters are \<open>huft_build\<close>'s variables in upper case
  (\<open>G\<close>, \<open>L\<close>, \<open>N\<close>, \<open>V\<close> for \<open>g\<close>, \<open>l\<close>, \<open>n\<close>, \<open>v\<close>), and \<open>hb_k m\<close> is the value of the global
  \<open>hb_k\<close> (\<open>k\<close>: number of bits in the current code) while code \<open>m\<close> is processed. Quantities
  without a C variable are named after the one they are computed from: \<open>hb_c_sum\<close> is the
  number of codes, the sum of the counts \<open>hb_c\<close> (\<open>hb_c\<close> and \<open>hb_x\<close> are defined below); \<open>cv_pos\<close> and \<open>cv_bits\<close> are derived from the
  code value \<open>cv\<close>, which Gzip keeps bit-reversed in \<open>hb_i\<close>.
\<close>

subsection \<open>Bits in reverse order\<close>

text \<open>\<open>rv k c\<close> is the \<open>k\<close>-bit number \<open>c\<close> with its bits reversed: Gzip's tables are indexed by
  the next bits of the stream, which hold a code most significant bit first.\<close>

definition rv :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "rv k c = bits_nat (msb_bits k c)"

lemma bits_nat_append': "bits_nat (xs @ ys) = bits_nat xs + 2 ^ length xs * bits_nat ys"
  by (induction xs) (simp_all add: algebra_simps)

lemma bits_nat_less': "bits_nat xs < 2 ^ length xs"
  by (induction xs) auto

lemma rv_less: "rv k c < 2 ^ k"
  using bits_nat_less'[of "msb_bits k c"] by (simp add: rv_def)

lemma rv_split:
  assumes "w \<le> k"
  shows "rv k c = rv w (c div 2 ^ (k - w)) + 2 ^ w * rv (k - w) c"
proof -
  have "msb_bits k c = msb_bits w (c div 2 ^ (k - w)) @ msb_bits (k - w) c"
    using msb_bits_add[of w "k - w" c] assms by simp
  then show ?thesis
    by (simp add: rv_def bits_nat_append')
qed

lemma rv_mod:
  assumes "w \<le> k"
  shows "rv k c mod 2 ^ w = rv w (c div 2 ^ (k - w))"
  using rv_split[OF assms, of c] rv_less[of w "c div 2 ^ (k - w)"] by simp

lemma rv_div:
  assumes "w \<le> k"
  shows "rv k c div 2 ^ w = rv (k - w) c"
  using rv_split[OF assms, of c] rv_less[of w "c div 2 ^ (k - w)"] by simp

lemma msb_bits_mod: "msb_bits k (c mod 2 ^ k) = msb_bits k c"
  by (simp add: msb_bits_def bit_take_bit_iff flip: take_bit_eq_mod)

lemma rv_mod_arg: "rv k (c mod 2 ^ k) = rv k c"
  by (simp add: rv_def msb_bits_mod)

lemma msb_bits_shift: "msb_bits (k + d) (c * 2 ^ d) = msb_bits k c @ replicate d False"
proof -
  have "msb_bits (k + d) (c * 2 ^ d) = msb_bits k (c * 2 ^ d div 2 ^ d) @ msb_bits d (c * 2 ^ d)"
    by (rule msb_bits_add)
  moreover have "msb_bits d (c * 2 ^ d) = replicate d False"
    by (intro nth_equalityI) (auto simp: msb_bits_def bit_push_bit_iff simp flip: push_bit_eq_mult)
  ultimately show ?thesis
    by simp
qed

lemma bits_nat_replicate_False: "bits_nat (replicate d False) = 0"
  by (induction d) simp_all

text \<open>Appending zero bits (a longer code that continues a shorter one) keeps \<open>rv\<close>.\<close>

lemma rv_shift: "rv (k + d) (c * 2 ^ d) = rv k c"
  by (simp add: rv_def msb_bits_shift bits_nat_append' bits_nat_replicate_False)

subsection \<open>Positions and values\<close>

locale code_seq =
  fixes ks :: "nat list" and G :: nat
  assumes sorted_ks: "sorted ks" and ks_pos: "\<And>k. k \<in> set ks \<Longrightarrow> 1 \<le> k \<and> k \<le> G"
begin

abbreviation hb_c_sum :: nat where "hb_c_sum \<equiv> length ks"

abbreviation hb_k :: "nat \<Rightarrow> nat" where "hb_k m \<equiv> ks ! m"

definition cv_pos :: "nat \<Rightarrow> nat" where
  "cv_pos m = (\<Sum>m'<m. 2 ^ (G - hb_k m'))"

definition cv :: "nat \<Rightarrow> nat" where
  "cv m = cv_pos m div 2 ^ (G - hb_k m)"

definition cv_bits :: "nat \<Rightarrow> bool list" where
  "cv_bits m = msb_bits (hb_k m) (cv m)"

lemma hb_k_bounds: "m < hb_c_sum \<Longrightarrow> 1 \<le> hb_k m \<and> hb_k m \<le> G"
  using ks_pos nth_mem by blast

lemma hb_k_mono: "m \<le> m' \<Longrightarrow> m' < hb_c_sum \<Longrightarrow> hb_k m \<le> hb_k m'"
  using sorted_ks by (simp add: sorted_iff_nth_mono)

lemma cv_pos_0 [simp]: "cv_pos 0 = 0"
  by (simp add: cv_pos_def)

lemma cv_pos_Suc: "cv_pos (Suc m) = cv_pos m + 2 ^ (G - hb_k m)"
  by (simp add: cv_pos_def)

lemma cv_pos_mono: "m \<le> m' \<Longrightarrow> cv_pos m \<le> cv_pos m'"
  unfolding cv_pos_def by (rule sum_mono2) auto

lemma cv_pos_strict: "m < m' \<Longrightarrow> cv_pos (Suc m) \<le> cv_pos m'"
  by (rule cv_pos_mono) simp

lemma cv_pos_split:
  assumes "m \<le> m'"
  shows "cv_pos m' = cv_pos m + (\<Sum>x\<in>{m..<m'}. 2 ^ (G - hb_k x))"
  using sum.atLeastLessThan_concat[of 0 m m' "\<lambda>x. (2::nat) ^ (G - hb_k x)"] assms
  by (simp add: cv_pos_def lessThan_atLeast0)

lemma pow_dvd_cv_pos:
  assumes "m < hb_c_sum"
  shows "2 ^ (G - hb_k m) dvd cv_pos m"
  unfolding cv_pos_def
proof (rule dvd_sum)
  fix m' assume "m' \<in> {..<m}"
  then have "hb_k m' \<le> hb_k m"
    using hb_k_mono assms by simp
  then show "(2::nat) ^ (G - hb_k m) dvd 2 ^ (G - hb_k m')"
    by (simp add: le_imp_power_dvd)
qed

lemma cv_pos_cv:
  assumes "m < hb_c_sum"
  shows "cv_pos m = cv m * 2 ^ (G - hb_k m)"
  using pow_dvd_cv_pos[OF assms] by (simp add: cv_def)

text \<open>The key monotonicity: later codes are at least one step beyond earlier ones.\<close>

lemma cv_step:
  assumes "m < m'" "m' < hb_c_sum"
  shows "(cv m + 1) * 2 ^ (hb_k m' - hb_k m) \<le> cv m'"
proof -
  have m: "m < hb_c_sum" using assms by simp
  have km: "hb_k m \<le> hb_k m'" "hb_k m' \<le> G"
    using hb_k_mono[of m m'] assms hb_k_bounds[of m'] by simp_all
  have pw: "(2::nat) ^ (G - hb_k m) = 2 ^ (hb_k m' - hb_k m) * 2 ^ (G - hb_k m')"
    using km by (simp flip: power_add)
  have "cv_pos (Suc m) \<le> cv_pos m'"
    by (rule cv_pos_strict[OF assms(1)])
  then have "(cv m + 1) * 2 ^ (G - hb_k m) \<le> cv m' * 2 ^ (G - hb_k m')"
    using cv_pos_cv[OF m] cv_pos_cv[OF assms(2)] by (simp add: cv_pos_Suc algebra_simps)
  then have "((cv m + 1) * 2 ^ (hb_k m' - hb_k m)) * 2 ^ (G - hb_k m') \<le> cv m' * 2 ^ (G - hb_k m')"
    by (simp only: pw mult.assoc)
  then show ?thesis
    by (rule mult_right_le_imp_le) simp
qed

lemma cv_Suc:
  assumes "Suc m < hb_c_sum"
  shows "cv (Suc m) = (cv m + 1) * 2 ^ (hb_k (Suc m) - hb_k m)"
proof -
  have m: "m < hb_c_sum" using assms by simp
  have km: "hb_k m \<le> hb_k (Suc m)" "hb_k (Suc m) \<le> G"
    using hb_k_mono[of m "Suc m"] assms hb_k_bounds[of "Suc m"] by simp_all
  have pw: "(2::nat) ^ (G - hb_k m) = 2 ^ (hb_k (Suc m) - hb_k m) * 2 ^ (G - hb_k (Suc m))"
    using km by (simp flip: power_add)
  have "cv (Suc m) * 2 ^ (G - hb_k (Suc m)) = ((cv m + 1) * 2 ^ (hb_k (Suc m) - hb_k m)) * 2 ^ (G - hb_k (Suc m))"
    using cv_pos_cv[OF m] cv_pos_cv[OF assms] cv_pos_Suc[of m] by (simp add: pw algebra_simps)
  then show ?thesis
    by simp
qed

lemma cv_0: "0 < hb_c_sum \<Longrightarrow> cv 0 = 0"
  by (simp add: cv_def)

text \<open>Codes fit into their lengths when the code is not over-subscribed.\<close>

definition fits :: bool where
  "fits \<longleftrightarrow> cv_pos hb_c_sum \<le> 2 ^ G"

definition complete :: bool where
  "complete \<longleftrightarrow> cv_pos hb_c_sum = 2 ^ G"

lemma cv_less:
  assumes "fits" "m < hb_c_sum"
  shows "cv m < 2 ^ hb_k m"
proof -
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF assms(2)] by simp
  have "cv_pos (Suc m) \<le> 2 ^ G"
    using cv_pos_mono[of "Suc m" hb_c_sum] assms by (simp add: fits_def)
  then have "(cv m + 1) * 2 ^ (G - hb_k m) \<le> 2 ^ hb_k m * 2 ^ (G - hb_k m)"
    using cv_pos_cv[OF assms(2)] km by (simp add: cv_pos_Suc algebra_simps flip: power_add)
  then have "cv m + 1 \<le> 2 ^ hb_k m"
    by (rule mult_right_le_imp_le) simp
  then show ?thesis
    by simp
qed

lemma length_cv_bits [simp]: "length (cv_bits m) = hb_k m"
  by (simp add: cv_bits_def)

text \<open>The prefix of length \<open>w\<close> of code \<open>m\<close>.\<close>

lemma take_cv_bits:
  assumes "w \<le> hb_k m"
  shows "take w (cv_bits m) = msb_bits w (cv m div 2 ^ (hb_k m - w))"
  using msb_bits_add[of w "hb_k m - w" "cv m"] assms by (simp add: cv_bits_def)

lemma prefix_cv_bits_iff:
  assumes "fits" "m < hb_c_sum" "m' < hb_c_sum" "hb_k m \<le> hb_k m'"
  shows "prefix (cv_bits m) (cv_bits m') \<longleftrightarrow> cv m' div 2 ^ (hb_k m' - hb_k m) = cv m"
  unfolding cv_bits_def using prefix_msb_bits[OF assms(4) cv_less[OF assms(1,2)] cv_less[OF assms(1,3)]] .

theorem cv_bits_prefix_free:
  assumes "fits" "m < hb_c_sum" "m' < hb_c_sum" "m \<noteq> m'"
  shows "\<not> prefix (cv_bits m) (cv_bits m')"
proof
  assume p: "prefix (cv_bits m) (cv_bits m')"
  then have kk: "hb_k m \<le> hb_k m'"
    using prefix_length_le by fastforce
  show False
  proof (cases "m < m'")
    case True
    have "(cv m + 1) * 2 ^ (hb_k m' - hb_k m) \<le> cv m'"
      by (rule cv_step[OF True assms(3)])
    then have "(cv m + 1) * 2 ^ (hb_k m' - hb_k m) div 2 ^ (hb_k m' - hb_k m) \<le> cv m' div 2 ^ (hb_k m' - hb_k m)"
      by (rule div_le_mono)
    moreover have "cv m' div 2 ^ (hb_k m' - hb_k m) = cv m"
      using p prefix_cv_bits_iff[OF assms(1-3) kk] by simp
    ultimately show False
      by simp
  next
    case False
    then have m'm: "m' < m"
      using assms(4) by simp
    then have "hb_k m' \<le> hb_k m"
      using hb_k_mono assms(2) by simp
    then have "hb_k m = hb_k m'"
      using kk by simp
    obtain zs where zs: "cv_bits m' = cv_bits m @ zs"
      using p by (auto simp: prefix_def)
    then have "length (cv_bits m') = length (cv_bits m) + length zs"
      by simp
    then have "zs = []"
      using \<open>hb_k m = hb_k m'\<close> by simp
    then have "cv_bits m = cv_bits m'"
      using zs by simp
    then have "msb_bits (hb_k m) (cv m) = msb_bits (hb_k m) (cv m')"
      using \<open>hb_k m = hb_k m'\<close> by (simp add: cv_bits_def)
    moreover have "cv m' < 2 ^ hb_k m"
      using cv_less[OF assms(1,3)] \<open>hb_k m = hb_k m'\<close> by simp
    ultimately have "cv m = cv m'"
      using msb_bits_inj cv_less[OF assms(1,2)] by blast
    moreover have "(cv m' + 1) * 2 ^ (hb_k m - hb_k m') \<le> cv m"
      by (rule cv_step[OF m'm assms(2)])
    ultimately show False
      using \<open>hb_k m = hb_k m'\<close> by simp
  qed
qed

subsection \<open>Subtrees\<close>

text \<open>
  \<open>inQ w q m\<close>: code \<open>m\<close> lies strictly below the node \<open>q\<close> at depth \<open>w\<close>, i.e. its first \<open>w\<close>
  bits are \<open>msb_bits w q\<close> and it is longer than \<open>w\<close>.
\<close>

definition inQ :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "inQ w q m \<longleftrightarrow> m < hb_c_sum \<and> w < hb_k m \<and> cv_pos m div 2 ^ (G - w) = q"

lemma cv_pos_div:
  assumes "m < hb_c_sum" "w \<le> hb_k m"
  shows "cv_pos m div 2 ^ (G - w) = cv m div 2 ^ (hb_k m - w)"
proof -
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF assms(1)] by simp
  have "(2::nat) ^ (G - w) = 2 ^ (hb_k m - w) * 2 ^ (G - hb_k m)"
    using assms(2) km by (simp flip: power_add)
  then show ?thesis
    using cv_pos_cv[OF assms(1)] by (simp add: div_mult2_eq')
qed

lemma inQ_prefix:
  assumes "inQ w q m"
  shows "take w (cv_bits m) = msb_bits w q"
  using assms take_cv_bits[of w m] cv_pos_div[of m w] by (simp add: inQ_def)

text \<open>Codes of a subtree are consecutive.\<close>

lemma inQ_between:
  assumes "inQ w q m1" "inQ w q m3" "m1 \<le> m2" "m2 \<le> m3"
  shows "inQ w q m2"
proof -
  have m2: "m2 < hb_c_sum" and w: "w < hb_k m2"
    using assms hb_k_mono[of m1 m2] by (auto simp: inQ_def)
  have "cv_pos m1 \<le> cv_pos m2" "cv_pos m2 \<le> cv_pos m3"
    using cv_pos_mono[OF assms(3)] cv_pos_mono[OF assms(4)] by simp_all
  then have "cv_pos m1 div 2 ^ (G - w) \<le> cv_pos m2 div 2 ^ (G - w)" "cv_pos m2 div 2 ^ (G - w) \<le> cv_pos m3 div 2 ^ (G - w)"
    by (simp_all add: div_le_mono)
  then show ?thesis
    using assms m2 w by (simp add: inQ_def)
qed

lemma dvd_step_le:
  fixes a b d :: nat
  assumes "a < b" "d dvd a" "d dvd b"
  shows "a + d \<le> b"
proof -
  obtain x y where xy: "a = d * x" "b = d * y"
    using assms(2,3) by (auto elim!: dvdE)
  then have "d * x < d * y"
    using assms(1) by simp
  then have "x < y"
    by (simp add: mult_less_cancel1)
  then have "d * Suc x \<le> d * y"
    by (intro mult_le_mono2) simp
  then show ?thesis
    using xy by simp
qed

text \<open>The first code of a subtree is its leftmost leaf: all its bits below the node are 0.\<close>

lemma inQ_first:
  assumes "fits" "inQ w q m" "\<And>m'. m' < m \<Longrightarrow> \<not> inQ w q m'"
  shows "cv_pos m = q * 2 ^ (G - w)"
proof (cases m)
  case 0
  then show ?thesis
    using assms(2) by (simp add: inQ_def)
next
  case (Suc p)
  let ?X = "(2::nat) ^ (G - w)"
  have m: "m < hb_c_sum" and wk: "w < hb_k m" and pq: "cv_pos m div ?X = q"
    using assms(2) by (simp_all add: inQ_def)
  have p: "p < hb_c_sum" "p < m"
    using m Suc by simp_all
  have kp: "hb_k p \<le> hb_k m" "hb_k m \<le> G"
    using hb_k_mono[of p m] p m hb_k_bounds[OF m] by simp_all
  have lo: "q * ?X \<le> cv_pos m"
    using pq div_times_less_eq_dividend[of "cv_pos m" ?X] by (simp add: mult.commute)
  have Pm: "cv_pos m = cv_pos p + 2 ^ (G - hb_k p)"
    using cv_pos_Suc Suc by simp
  show ?thesis
  proof (cases "w \<le> hb_k p")
    case True
    have "\<not> inQ w q p"
      using assms(3) p by simp
    moreover have "w < hb_k p \<or> w = hb_k p"
      using True by auto
    ultimately have ne: "w = hb_k p \<or> cv_pos p div ?X \<noteq> q"
      using p by (auto simp: inQ_def)
    have "cv_pos p \<le> cv_pos m"
      using cv_pos_mono[of p m] p by simp
    then have le: "cv_pos p div ?X \<le> q"
      using pq div_le_mono[of "cv_pos p" "cv_pos m" ?X] by simp
    have "cv_pos p < q * ?X"
    proof (cases "w = hb_k p")
      case True
      text \<open>Code \<open>p\<close> would be a prefix of code \<open>m\<close>.\<close>
      have "cv_pos p div ?X \<noteq> q"
      proof
        assume e: "cv_pos p div ?X = q"
        have "cv p div 2 ^ (hb_k p - w) = cv m div 2 ^ (hb_k m - w)"
          using e pq cv_pos_div[OF p(1)] cv_pos_div[OF m] True wk by simp
        then have "cv m div 2 ^ (hb_k m - hb_k p) = cv p"
          using True by simp
        then have "prefix (cv_bits p) (cv_bits m)"
          using prefix_cv_bits_iff[OF assms(1) p(1) m kp(1)] by simp
        then show False
          using cv_bits_prefix_free[OF assms(1) p(1) m] p by simp
      qed
      then have "cv_pos p div ?X < q"
        using le by simp
      then show ?thesis
        by (simp add: div_less_iff_less_mult)
    next
      case False
      then have "cv_pos p div ?X < q"
        using ne le by simp
      then show ?thesis
        by (simp add: div_less_iff_less_mult)
    qed
    moreover have "2 ^ (G - hb_k p) dvd cv_pos p"
      by (rule pow_dvd_cv_pos[OF p(1)])
    moreover have "(2::nat) ^ (G - hb_k p) dvd q * ?X"
      using True by (simp add: le_imp_power_dvd diff_le_mono2)
    ultimately have "cv_pos p + 2 ^ (G - hb_k p) \<le> q * ?X"
      by (rule dvd_step_le)
    then have "cv_pos m \<le> q * ?X"
      using Pm by simp
    then show ?thesis
      using lo by simp
  next
    case False
    then have Y: "(2::nat) ^ (G - hb_k p) = 2 ^ (w - hb_k p) * ?X"
      using wk kp by (simp flip: power_add)
    have "?X dvd 2 ^ (G - hb_k p)"
      using Y by simp
    then have "?X dvd cv_pos p"
      using pow_dvd_cv_pos[OF p(1)] by (rule dvd_trans)
    then have "?X dvd cv_pos m"
      using \<open>?X dvd 2 ^ (G - hb_k p)\<close> Pm by simp
    then have "?X * (cv_pos m div ?X) = cv_pos m"
      by (rule dvd_mult_div_cancel)
    then show ?thesis
      using pq by (simp add: mult.commute)
  qed
qed

text \<open>
  A complete subtree whose shortest code has length \<open>k\<close> has at least \<open>2 ^ (k - w)\<close> codes:
  tables never need to skip a level when there are few codes.
\<close>

lemma inQ_count:
  assumes "complete" "inQ w q m" "cv_pos m = q * 2 ^ (G - w)"
  shows "2 ^ (hb_k m - w) \<le> hb_c_sum - m"
proof -
  let ?X = "(2::nat) ^ (G - w)"
  have m: "m < hb_c_sum" and wk: "w < hb_k m" and km: "hb_k m \<le> G"
    using assms(2) hb_k_bounds by (auto simp: inQ_def)
  have q: "(q + 1) * ?X \<le> 2 ^ G"
  proof -
    have "cv_pos m + 2 ^ (G - hb_k m) \<le> 2 ^ G"
      using cv_pos_strict[of m hb_c_sum] m assms(1) cv_pos_Suc[of m] by (simp add: complete_def)
    moreover have "0 < (2::nat) ^ (G - hb_k m)"
      by simp
    ultimately have "cv_pos m < 2 ^ G"
      by linarith
    then have "q * ?X < 2 ^ G"
      using assms(3) by simp
    moreover have "?X dvd 2 ^ G"
      by (simp add: le_imp_power_dvd)
    moreover have "?X dvd q * ?X"
      by simp
    ultimately show ?thesis
      using dvd_step_le[of "q * ?X" "2 ^ G" ?X] by (simp add: algebra_simps)
  qed
  text \<open>The sum of the code sizes from \<open>m\<close> on is \<open>2 ^ G - cv_pos m\<close>, at least \<open>?X\<close>.\<close>
  have "cv_pos hb_c_sum - cv_pos m = (\<Sum>m'\<in>{m..<hb_c_sum}. 2 ^ (G - hb_k m'))"
    using cv_pos_split[of m hb_c_sum] m by simp
  also have "\<dots> \<le> (\<Sum>m'\<in>{m..<hb_c_sum}. 2 ^ (G - hb_k m))"
  proof (rule sum_mono)
    fix m' assume "m' \<in> {m..<hb_c_sum}"
    then have "hb_k m \<le> hb_k m'"
      using hb_k_mono by simp
    then show "(2::nat) ^ (G - hb_k m') \<le> 2 ^ (G - hb_k m)"
      by (simp add: power_increasing diff_le_mono2)
  qed
  also have "\<dots> = (hb_c_sum - m) * 2 ^ (G - hb_k m)"
    by simp
  finally have A: "cv_pos hb_c_sum - cv_pos m \<le> (hb_c_sum - m) * 2 ^ (G - hb_k m)" .
  have "cv_pos hb_c_sum = 2 ^ G" "cv_pos m = q * ?X"
    using assms(1,3) by (simp_all add: complete_def)
  then have "?X \<le> cv_pos hb_c_sum - cv_pos m"
    using q by (simp add: algebra_simps)
  then have "?X \<le> (hb_c_sum - m) * 2 ^ (G - hb_k m)"
    using A by (rule order.trans)
  moreover have "?X = 2 ^ (hb_k m - w) * 2 ^ (G - hb_k m)"
    using wk km by (simp flip: power_add)
  ultimately show ?thesis
    by simp
qed

end

subsection \<open>The size of a new table\<close>

text \<open>
  \<open>huft_tables\<close> chooses the size \<open>j\<close> (in bits) of a new table at depth \<open>w\<close> for a code of
  length \<open>k\<close> followed by \<open>a\<close> more codes of that length: starting with \<open>j = k - w\<close>, it grows
  the table while the codes up to length \<open>w + j\<close> do not fill it, up to \<open>z\<close> bits. \<open>f\<close> is the
  number of unused entries; \<open>c\<close> counts the codes of each length.
\<close>

function fl :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "fl c w z f j = (if Suc j < z then
     (if 2 * f \<le> c (w + Suc j) then Suc j else fl c w z (2 * f - c (w + Suc j)) (Suc j))
   else Suc j)"
  by pat_completeness auto
termination by (relation "measure (\<lambda>(c, w, z, f, j). z - j)") auto

declare fl.simps [simp del]

definition tsize :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tsize c w z k a = (if a + 1 < 2 ^ (k - w) \<and> k - w < z then fl c w z (2 ^ (k - w) - (a + 1)) (k - w)
     else k - w)"

lemma fl_bounds: "j < z \<Longrightarrow> Suc j \<le> fl c w z f j \<and> fl c w z f j \<le> z"
proof (induction c w z f j rule: fl.induct)
  case (1 c w z f j)
  show ?case
    using 1 by (auto simp: fl.simps[of c w z f j])
qed

lemma tsize_bounds: "k - w \<le> tsize c w z k a \<and> tsize c w z k a \<le> max z (k - w)"
  using fl_bounds[of "k - w" z c w "2 ^ (k - w) - (a + 1)"] by (auto simp: tsize_def)

context code_seq
begin

text \<open>\<open>hb_c k\<close>: the number of codes of length \<open>k\<close>, the count \<open>hb_c[k]\<close> of Gzip (including the dummy codes).\<close>

definition hb_c :: "nat \<Rightarrow> nat" where
  "hb_c k = count_list ks k"

text \<open>\<open>hb_x k\<close>: the number of codes of length at most \<open>k\<close>, the index of the first longer code. For
  \<open>k < G\<close> this is \<open>hb_x[k]\<close> after \<open>huft_sort\<close>; \<open>hb_x[G]\<close> does not count the dummy codes.\<close>

definition hb_x :: "nat \<Rightarrow> nat" where
  "hb_x k = length (takeWhile (\<lambda>x. x \<le> k) ks)"

lemma hb_x_le: "hb_x k \<le> hb_c_sum"
  by (simp add: hb_x_def length_takeWhile_le)

lemma hb_k_le_iff:
  assumes "m < hb_c_sum"
  shows "hb_k m \<le> k \<longleftrightarrow> m < hb_x k"
proof
  assume "m < hb_x k"
  then show "hb_k m \<le> k"
  proof -
    have "takeWhile (\<lambda>x. x \<le> k) ks ! m = ks ! m"
      using \<open>m < hb_x k\<close> unfolding hb_x_def by (rule takeWhile_nth)
    moreover have "takeWhile (\<lambda>x. x \<le> k) ks ! m \<in> set (takeWhile (\<lambda>x. x \<le> k) ks)"
      using \<open>m < hb_x k\<close> unfolding hb_x_def by (rule nth_mem)
    ultimately show ?thesis
      using set_takeWhileD by fastforce
  qed
next
  assume k: "hb_k m \<le> k"
  show "m < hb_x k"
  proof (rule ccontr)
    assume "\<not> m < hb_x k"
    then have l: "hb_x k < hb_c_sum" "hb_x k \<le> m"
      using assms by simp_all
    then have "\<not> hb_k (hb_x k) \<le> k"
      using nth_length_takeWhile[of "\<lambda>x. x \<le> k" ks] unfolding hb_x_def by simp
    moreover have "hb_k (hb_x k) \<le> hb_k m"
      using hb_k_mono l assms by simp
    ultimately show False
      using k by simp
  qed
qed

lemma hb_x_mono: "k \<le> k' \<Longrightarrow> hb_x k \<le> hb_x k'"
proof (rule ccontr)
  assume a: "k \<le> k'" "\<not> hb_x k \<le> hb_x k'"
  then have "hb_x k' < hb_x k" "hb_x k' < hb_c_sum"
    using hb_x_le[of k] by simp_all
  then have "hb_k (hb_x k') \<le> k"
    using hb_k_le_iff[OF \<open>hb_x k' < hb_c_sum\<close>, of k] by simp
  then have "hb_x k' < hb_x k'"
    using hb_k_le_iff[of "hb_x k'" k'] a(1) \<open>hb_x k' < hb_c_sum\<close> by simp
  then show False
    by simp
qed

lemma hb_x_hb_c: "hb_x (Suc k) = hb_x k + hb_c (Suc k)"
proof -
  have eq: "ks ! i = Suc k \<longleftrightarrow> hb_x k \<le> i \<and> i < hb_x (Suc k)" if i: "i < hb_c_sum" for i
  proof -
    have a: "hb_k i \<le> k \<longleftrightarrow> i < hb_x k" and b: "hb_k i \<le> Suc k \<longleftrightarrow> i < hb_x (Suc k)"
      by (rule hb_k_le_iff[OF i])+
    have "hb_k i = Suc k \<longleftrightarrow> hb_k i \<le> Suc k \<and> \<not> hb_k i \<le> k"
      by auto
    then show ?thesis
      unfolding a b by auto
  qed
  have "hb_c (Suc k) = length (filter (\<lambda>i. ks ! i = Suc k) [0..<hb_c_sum])"
    by (simp add: hb_c_def length_filter_nth_eq_count)
  also have "\<dots> = card {i. i < hb_c_sum \<and> ks ! i = Suc k}"
    by (simp add: length_filter_conv_card cong: conj_cong)
  also have "{i. i < hb_c_sum \<and> ks ! i = Suc k} = {hb_x k..<hb_x (Suc k)}"
  proof (intro set_eqI iffI)
    fix i assume "i \<in> {i. i < hb_c_sum \<and> ks ! i = Suc k}"
    then have "i < hb_c_sum" "ks ! i = Suc k"
      by simp_all
    then show "i \<in> {hb_x k..<hb_x (Suc k)}"
      using eq[OF \<open>i < hb_c_sum\<close>] by simp
  next
    fix i assume i: "i \<in> {hb_x k..<hb_x (Suc k)}"
    then have "i < hb_c_sum"
      using hb_x_le[of "Suc k"] by simp
    then show "i \<in> {i. i < hb_c_sum \<and> ks ! i = Suc k}"
      using eq[OF \<open>i < hb_c_sum\<close>] i by simp
  qed
  finally show ?thesis
    using hb_x_mono[of k "Suc k"] by simp
qed

lemma cv_pos_lt_Suc:
  assumes "Suc k \<le> G"
  shows "cv_pos (hb_x (Suc k)) = cv_pos (hb_x k) + hb_c (Suc k) * 2 ^ (G - Suc k)"
proof -
  have "cv_pos (hb_x (Suc k)) = cv_pos (hb_x k) + (\<Sum>m\<in>{hb_x k..<hb_x (Suc k)}. 2 ^ (G - hb_k m))"
    using cv_pos_split hb_x_mono[of k "Suc k"] by simp
  also have "(\<Sum>m\<in>{hb_x k..<hb_x (Suc k)}. 2 ^ (G - hb_k m)) = (\<Sum>m\<in>{hb_x k..<hb_x (Suc k)}. (2::nat) ^ (G - Suc k))"
  proof (rule sum.cong)
    fix m assume "m \<in> {hb_x k..<hb_x (Suc k)}"
    then have "m < hb_c_sum" "\<not> m < hb_x k" "m < hb_x (Suc k)"
      using hb_x_le[of "Suc k"] by auto
    then have "\<not> hb_k m \<le> k" "hb_k m \<le> Suc k"
      using hb_k_le_iff by simp_all
    then have "hb_k m = Suc k"
      by simp
    then show "2 ^ (G - hb_k m) = (2::nat) ^ (G - Suc k)"
      by simp
  qed simp
  also have "\<dots> = hb_c (Suc k) * 2 ^ (G - Suc k)"
    using hb_x_hb_c[of k] by simp
  finally show ?thesis .
qed

text \<open>
  If the table at node \<open>q\<close> of depth \<open>w\<close> has \<open>f\<close> unused entries of \<open>j\<close> bits after the codes up
  to length \<open>w + j\<close>, then \<open>fl\<close> finds a size at which no code of the subtree is longer, unless
  it stops at \<open>z\<close>.
\<close>

lemma fl_fills:
  "f * 2 ^ (G - (w + j)) + cv_pos (hb_x (w + j)) = (q + 1) * 2 ^ (G - w) \<Longrightarrow> j < z \<Longrightarrow> w + z \<le> G \<Longrightarrow>
   fl hb_c w z f j = z \<or> (\<forall>m. inQ w q m \<longrightarrow> hb_k m \<le> w + fl hb_c w z f j)"
proof (induction "z - j" arbitrary: f j rule: less_induct)
  case less
  note eq = less(2) and jz = less(3) and wz = less(4)
  show ?case
  proof (cases "Suc j < z")
    case False
    then show ?thesis
      using jz by (simp add: fl.simps[of hb_c w z f j])
  next
    case True
    have G: "Suc (w + j) \<le> G"
      using True wz by simp
    have pw: "(2::nat) ^ (G - (w + j)) = 2 * 2 ^ (G - Suc (w + j))"
    proof -
      have "G - (w + j) = Suc (G - Suc (w + j))"
        using G by simp
      then show ?thesis
        by simp
    qed
    have Pn: "cv_pos (hb_x (Suc (w + j))) = cv_pos (hb_x (w + j)) + hb_c (Suc (w + j)) * 2 ^ (G - Suc (w + j))"
      by (rule cv_pos_lt_Suc[OF G])
    show ?thesis
    proof (cases "2 * f \<le> hb_c (w + Suc j)")
      case True
      text \<open>The codes up to length \<open>w + j + 1\<close> fill the table.\<close>
      have "(q + 1) * 2 ^ (G - w) \<le> cv_pos (hb_x (Suc (w + j)))"
      proof -
        have "(q + 1) * 2 ^ (G - w) = 2 * f * 2 ^ (G - Suc (w + j)) + cv_pos (hb_x (w + j))"
          using eq pw by (simp add: algebra_simps)
        also have "\<dots> \<le> hb_c (Suc (w + j)) * 2 ^ (G - Suc (w + j)) + cv_pos (hb_x (w + j))"
          using True by simp
        finally show ?thesis
          using Pn by simp
      qed
      moreover have "\<And>m. inQ w q m \<Longrightarrow> m < hb_x (Suc (w + j))"
      proof (rule ccontr)
        fix m assume m: "inQ w q m" "\<not> m < hb_x (Suc (w + j))"
        then have "cv_pos (hb_x (Suc (w + j))) \<le> cv_pos m"
          using cv_pos_mono by simp
        then have "(q + 1) * 2 ^ (G - w) \<le> cv_pos m"
          using \<open>(q + 1) * 2 ^ (G - w) \<le> cv_pos (hb_x (Suc (w + j)))\<close> by simp
        then have "q + 1 \<le> cv_pos m div 2 ^ (G - w)"
          by (simp add: less_eq_div_iff_mult_less_eq)
        then show False
          using m(1) by (simp add: inQ_def)
      qed
      ultimately have "\<forall>m. inQ w q m \<longrightarrow> hb_k m \<le> w + Suc j"
        using hb_k_le_iff by (simp add: inQ_def)
      moreover have "fl hb_c w z f j = Suc j"
        using \<open>Suc j < z\<close> True by (simp add: fl.simps[of hb_c w z f j])
      ultimately show ?thesis
        by simp
    next
      case False
      have step: "fl hb_c w z f j = fl hb_c w z (2 * f - hb_c (w + Suc j)) (Suc j)"
        using \<open>Suc j < z\<close> False by (simp add: fl.simps[of hb_c w z f j])
      have eq': "(2 * f - hb_c (w + Suc j)) * 2 ^ (G - (w + Suc j)) + cv_pos (hb_x (w + Suc j)) = (q + 1) * 2 ^ (G - w)"
      proof -
        have "(2 * f - hb_c (w + Suc j)) * 2 ^ (G - (w + Suc j)) + hb_c (w + Suc j) * 2 ^ (G - (w + Suc j)) =
            2 * f * 2 ^ (G - Suc (w + j))"
          using False by (simp add: algebra_simps flip: add_mult_distrib)
        then show ?thesis
          using eq Pn pw by (simp add: algebra_simps)
      qed
      have "z - Suc j < z - j"
        using \<open>Suc j < z\<close> by simp
      then show ?thesis
        using less(1)[OF _ eq' \<open>Suc j < z\<close> wz] step by simp
    qed
  qed
qed

text \<open>The size chosen for the table of the first code \<open>m\<close> of the subtree at node \<open>q\<close>.\<close>

lemma tsize_fills:
  assumes "fits" "inQ w q m" "cv_pos m = q * 2 ^ (G - w)" "a + 1 = hb_x (hb_k m) - m" "w + z \<le> G"
    and "hb_k m \<le> w + z"
  shows "tsize hb_c w z (hb_k m) a = z \<or> (\<forall>m'. inQ w q m' \<longrightarrow> hb_k m' \<le> w + tsize hb_c w z (hb_k m) a)"
proof -
  let ?j = "hb_k m - w" and ?X = "(2::nat) ^ (G - w)"
  have m: "m < hb_c_sum" and wk: "w < hb_k m" and km: "hb_k m \<le> G"
    using assms(2) hb_k_bounds by (auto simp: inQ_def)
  have pw: "?X = 2 ^ ?j * 2 ^ (G - hb_k m)"
    using wk km by (simp flip: power_add)
  have "cv_pos (hb_x (hb_k m)) = cv_pos m + (a + 1) * 2 ^ (G - hb_k m)"
  proof -
    have "m < hb_x (hb_k m)"
      using hb_k_le_iff[OF m, of "hb_k m"] by simp
    then have "cv_pos (hb_x (hb_k m)) = cv_pos m + (\<Sum>m'\<in>{m..<hb_x (hb_k m)}. 2 ^ (G - hb_k m'))"
      using cv_pos_split[of m "hb_x (hb_k m)"] by simp
    also have "(\<Sum>m'\<in>{m..<hb_x (hb_k m)}. 2 ^ (G - hb_k m')) = (\<Sum>m'\<in>{m..<hb_x (hb_k m)}. (2::nat) ^ (G - hb_k m))"
    proof (rule sum.cong)
      fix m' assume m': "m' \<in> {m..<hb_x (hb_k m)}"
      then have "m' < hb_c_sum"
        using hb_x_le[of "hb_k m"] by simp
      have "m' < hb_x (hb_k m)" "m \<le> m'"
        using m' by simp_all
      then have "hb_k m' \<le> hb_k m" "hb_k m \<le> hb_k m'"
        using hb_k_le_iff[OF \<open>m' < hb_c_sum\<close>, of "hb_k m"] hb_k_mono[of m m'] \<open>m' < hb_c_sum\<close> by simp_all
      then show "2 ^ (G - hb_k m') = (2::nat) ^ (G - hb_k m)"
        by simp
    qed simp
    finally show ?thesis
      using assms(4) by simp
  qed
  then have Pl: "cv_pos (hb_x (w + ?j)) = q * ?X + (a + 1) * 2 ^ (G - (w + ?j))"
    using assms(3) wk by simp
  show ?thesis
  proof (cases "a + 1 < 2 ^ ?j \<and> ?j < z")
    case True
    have "(2 ^ ?j - (a + 1)) * 2 ^ (G - (w + ?j)) + cv_pos (hb_x (w + ?j)) = (q + 1) * ?X"
    proof -
      have s1: "2 ^ ?j - (a + 1) + (a + 1) = (2::nat) ^ ?j"
        using True by simp
      have "(2 ^ ?j - (a + 1)) * 2 ^ (G - (w + ?j)) + (a + 1) * 2 ^ (G - (w + ?j)) =
          (2 ^ ?j - (a + 1) + (a + 1)) * 2 ^ (G - (w + ?j))"
        by (rule add_mult_distrib[symmetric])
      also have "\<dots> = 2 ^ ?j * 2 ^ (G - hb_k m)"
        using s1 wk by simp
      finally have "(2 ^ ?j - (a + 1)) * 2 ^ (G - (w + ?j)) + (a + 1) * 2 ^ (G - (w + ?j)) = 2 ^ ?j * 2 ^ (G - hb_k m)" .
      then show ?thesis
        using Pl pw by (simp add: algebra_simps)
    qed
    then show ?thesis
      using fl_fills[of "2 ^ ?j - (a + 1)" w ?j q z] True assms(5) by (simp add: tsize_def)
  next
    case False
    show ?thesis
    proof (cases "a + 1 < 2 ^ ?j")
      case True
      have "hb_k m - w = z"
        using False True assms(6) by linarith
      then show ?thesis
        using True by (simp add: tsize_def)
    next
      case False
      text \<open>The codes of length \<open>k\<close> fill the table.\<close>
      have "2 ^ ?j \<le> a + 1"
        using False by simp
      then have "2 ^ ?j * 2 ^ (G - hb_k m) \<le> (a + 1) * 2 ^ (G - hb_k m)"
        by (rule mult_right_mono) simp
      then have "(q + 1) * ?X \<le> cv_pos (hb_x (hb_k m))"
        using Pl pw wk by (simp add: algebra_simps)
      have "\<forall>m'. inQ w q m' \<longrightarrow> m' < hb_x (hb_k m)"
      proof (intro allI impI, rule ccontr)
        fix m' assume m': "inQ w q m'" "\<not> m' < hb_x (hb_k m)"
        have "hb_x (hb_k m) \<le> m'"
          using m'(2) by simp
        then have "cv_pos (hb_x (hb_k m)) \<le> cv_pos m'"
          by (rule cv_pos_mono)
        then have "(q + 1) * ?X \<le> cv_pos m'"
          using \<open>(q + 1) * ?X \<le> cv_pos (hb_x (hb_k m))\<close> by (rule order.trans[rotated])
        then have "q + 1 \<le> cv_pos m' div ?X"
          by (simp add: less_eq_div_iff_mult_less_eq)
        then show False
          using m'(1) by (simp add: inQ_def)
      qed
      have "\<forall>m'. inQ w q m' \<longrightarrow> hb_k m' \<le> w + ?j"
      proof (intro allI impI)
        fix m' assume m': "inQ w q m'"
        then have "m' < hb_c_sum" "m' < hb_x (hb_k m)"
          using \<open>\<forall>m'. inQ w q m' \<longrightarrow> m' < hb_x (hb_k m)\<close> by (simp_all add: inQ_def)
        then have "hb_k m' \<le> hb_k m"
          using hb_k_le_iff[of m' "hb_k m"] by simp
        then show "hb_k m' \<le> w + ?j"
          using wk by simp
      qed
      then show ?thesis
        using False by (simp add: tsize_def)
    qed
  qed
qed

end

end
