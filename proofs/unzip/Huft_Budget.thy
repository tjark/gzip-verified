theory Huft_Budget
  imports Huft_Table
begin

method_setup timed = \<open>Scan.lift Parse.nat -- Method.text_closure >> (fn (n, text) => fn ctxt => fn facts => fn cst =>
  Timeout.apply (seconds (Real.fromInt n)) (fn () => Seq.of_list (Seq.list_of (Seq.take 1 (Method.evaluate_runtime text ctxt facts cst)))) ())\<close>

section \<open>How much of the table pool \<open>huft_build\<close> needs\<close>

text \<open>
  \<open>tb M G L\<close> bounds the pool entries of the tables for a complete code of \<open>M\<close> codes of length
  at most \<open>G\<close> with \<open>L\<close> lookup bits: the root table, and at each depth \<open>h * L < G\<close> at most
  \<open>M div 2\<close> tables of at most \<open>2 ^ min L (G - h * L)\<close> entries, each with one header entry.
\<close>

definition tb :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tb M G L = 2 ^ L + 1 + (\<Sum>h\<in>{1..G}. if h * L < G then (M div 2) * (2 ^ min L (G - h * L) + 1) else 0)"

lemma dvd_less_add:
  fixes b x y :: nat
  assumes "b dvd x" "b dvd y" "y < x"
  shows "y + b \<le> x"
proof -
  obtain i where i: "x = b * i"
    using assms(1) by (timed 20 \<open>elim dvdE\<close>)
  obtain j where j: "y = b * j"
    using assms(2) by (timed 20 \<open>elim dvdE\<close>)
  have "j < i"
    using assms(3) unfolding i j by (timed 20 \<open>simp add: mult_less_cancel1\<close>)
  then have "b * Suc j \<le> b * i"
    by (intro mult_le_mono2) simp
  then show ?thesis
    unfolding i j by (timed 20 \<open>simp\<close>)
qed

lemma div_eq_bounds:
  fixes x q B :: nat
  assumes "q * B \<le> x" "x < q * B + B"
  shows "x div B = q"
proof -
  have B: "0 < B"
    using assms by (timed 20 \<open>simp\<close>)
  define r where "r = x - q * B"
  have x: "x = r + q * B" and r: "r < B"
    using assms by (timed 20 \<open>simp_all add: r_def\<close>)
  show ?thesis
    unfolding x using B r by (timed 20 \<open>simp\<close>)
qed

context code_seq
begin

text \<open>In a complete code, a node that has a longer code below it has at least two codes below it.\<close>

lemma two_codes:
  assumes c: "complete" and i: "inQ d q m"
  shows "\<exists>m'. m' \<noteq> m \<and> inQ d q m'"
proof -
  define B where "B = (2::nat) ^ (G - d)"
  have m: "m < hb_c_sum" and dk: "d < hb_k m" and q: "cv_pos m div B = q"
    using i unfolding inQ_def B_def by (timed 20 \<open>simp_all\<close>)
  have kG: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by (timed 20 \<open>simp\<close>)
  have Bpos: "0 < B"
    by (timed 20 \<open>simp add: B_def\<close>)
  have small: "(2::nat) ^ (G - hb_k m) < B"
    unfolding B_def using dk kG by (intro power_strict_increasing) simp_all
  have bdB: "(2::nat) ^ (G - hb_k m) dvd B"
    unfolding B_def using dk by (intro le_imp_power_dvd) simp
  have dvP: "2 ^ (G - hb_k m) dvd cv_pos m"
    by (rule pow_dvd_cv_pos[OF m])
  have dm: "cv_pos m = q * B + cv_pos m mod B"
    using div_mult_mod_eq[of "cv_pos m" B] q by (timed 20 \<open>simp\<close>)
  have "cv_pos m mod B < B"
    using Bpos by (timed 20 \<open>simp\<close>)
  then have qlo: "q * B \<le> cv_pos m" and qhi: "cv_pos m < q * B + B"
    using dm by linarith+
  have PM: "cv_pos hb_c_sum = 2 ^ G"
    using c by (timed 20 \<open>simp add: complete_def\<close>)
  have BG: "B dvd 2 ^ G"
    unfolding B_def using dk kG by (intro le_imp_power_dvd) simp
  show ?thesis
  proof (cases "B dvd cv_pos m")
    case True
    then have "cv_pos m mod B = 0"
      by (timed 20 \<open>simp\<close>)
    then have Pm: "cv_pos m = q * B"
      using dm by (timed 20 \<open>simp\<close>)
    have PS: "cv_pos (Suc m) = q * B + 2 ^ (G - hb_k m)"
      using Pm by (timed 20 \<open>simp add: cv_pos_Suc\<close>)
    have SM: "Suc m < hb_c_sum"
    proof (rule ccontr)
      assume "\<not> Suc m < hb_c_sum"
      then have "Suc m = hb_c_sum"
        using m by (timed 20 \<open>simp\<close>)
      then have "B dvd q * B + 2 ^ (G - hb_k m)"
        using PS PM BG by (timed 20 \<open>simp\<close>)
      then have "B dvd 2 ^ (G - hb_k m)"
        by (timed 20 \<open>simp add: dvd_add_right_iff\<close>)
      then show False
        using small by (timed 20 \<open>simp add: nat_dvd_not_less\<close>)
    qed
    have "hb_k m \<le> hb_k (Suc m)"
      using hb_k_mono[of m "Suc m"] SM by (timed 20 \<open>simp\<close>)
    moreover have "cv_pos (Suc m) div B = q"
    proof -
      have "q * B \<le> cv_pos (Suc m)" "cv_pos (Suc m) < q * B + B"
        using PS small by (timed 20 \<open>simp_all\<close>)
      then show ?thesis
        by (rule div_eq_bounds)
    qed
    ultimately have "inQ d q (Suc m)"
      unfolding inQ_def B_def[symmetric] using SM dk by (timed 20 \<open>simp\<close>)
    then show ?thesis
      by (intro exI[of _ "Suc m"]) simp
  next
    case False
    then have m0: "m \<noteq> 0"
      by (timed 20 \<open>metis cv_pos_0 dvd_0_right\<close>)
    then obtain m' where mm: "m = Suc m'"
      by (cases m) simp_all
    have m': "m' < hb_c_sum"
      using m mm by (timed 20 \<open>simp\<close>)
    have Pmm: "cv_pos m = cv_pos m' + 2 ^ (G - hb_k m')"
      using mm by (timed 20 \<open>simp add: cv_pos_Suc\<close>)
    have kk: "hb_k m' \<le> hb_k m"
      using hb_k_mono[of m' m] m mm by (timed 20 \<open>simp\<close>)
    have dk': "d < hb_k m'"
    proof (rule ccontr)
      assume "\<not> d < hb_k m'"
      then have "B dvd 2 ^ (G - hb_k m')"
        unfolding B_def by (intro le_imp_power_dvd) simp
      moreover have "2 ^ (G - hb_k m') dvd cv_pos m'"
        by (rule pow_dvd_cv_pos[OF m'])
      ultimately have "B dvd cv_pos m'"
        by (rule dvd_trans)
      then have "B dvd cv_pos m"
        using \<open>B dvd 2 ^ (G - hb_k m')\<close> Pmm by (timed 20 \<open>simp\<close>)
      then show False
        using False by (timed 20 \<open>simp\<close>)
    qed
    define b' where "b' = (2::nat) ^ (G - hb_k m')"
    have b'B: "b' dvd B"
      unfolding b'_def B_def using dk' by (intro le_imp_power_dvd) simp
    have b'P: "b' dvd cv_pos m"
      unfolding b'_def using Pmm pow_dvd_cv_pos[OF m'] by (timed 20 \<open>simp\<close>)
    have "b' dvd q * B"
      using b'B by (timed 20 \<open>simp\<close>)
    moreover have "q * B < cv_pos m"
    proof -
      have "cv_pos m \<noteq> q * B"
        using False by (timed 20 \<open>auto\<close>)
      then show ?thesis
        using qlo by (timed 20 \<open>simp\<close>)
    qed
    ultimately have "q * B + b' \<le> cv_pos m"
      by (rule dvd_less_add[OF b'P])
    then have lo: "q * B \<le> cv_pos m'"
      using Pmm b'_def by (timed 20 \<open>simp\<close>)
    have hi: "cv_pos m' < q * B + B"
      using Pmm qhi by (timed 20 \<open>simp\<close>)
    have "cv_pos m' div B = q"
      using lo hi by (rule div_eq_bounds)
    then have "inQ d q m'"
      unfolding inQ_def B_def[symmetric] using m' dk' by (timed 20 \<open>simp\<close>)
    moreover have "m' \<noteq> m"
      using mm by (timed 20 \<open>simp\<close>)
    ultimately show ?thesis
      by (timed 20 \<open>blast\<close>)
  qed
qed

text \<open>Hence the nodes at one depth that have longer codes below them are at most \<open>hb_c_sum div 2\<close>.\<close>

lemma level_count:
  assumes c: "complete" and fin: "finite Q" and inh: "\<forall>q\<in>Q. \<exists>m. inQ d q m"
  shows "2 * card Q \<le> hb_c_sum"
proof -
  define F where "F = (\<lambda>q. {m. inQ d q m})"
  have sub: "F q \<subseteq> {..<hb_c_sum}" for q
    unfolding F_def inQ_def by (timed 20 \<open>auto\<close>)
  have finF: "finite (F q)" for q
    using sub finite_subset by (timed 20 \<open>blast\<close>)
  have two: "2 \<le> card (F q)" if qQ: "q \<in> Q" for q
  proof -
    have "\<exists>m. inQ d q m"
      using inh qQ by blast
    then obtain m where m: "inQ d q m"
      by blast
    obtain m' where m': "m' \<noteq> m" "inQ d q m'"
      using two_codes[OF c m] by (timed 20 \<open>blast\<close>)
    have "{m, m'} \<subseteq> F q"
      using m m'(2) unfolding F_def by (timed 20 \<open>simp\<close>)
    then have "card {m, m'} \<le> card (F q)"
      by (rule card_mono[OF finF])
    then show ?thesis
      using m'(1) by (timed 20 \<open>simp\<close>)
  qed
  have disj: "F q \<inter> F q' = {}" if "q \<in> Q" "q' \<in> Q" "q \<noteq> q'" for q q'
    using that unfolding F_def inQ_def by (timed 20 \<open>auto\<close>)
  have "2 * card Q = (\<Sum>q\<in>Q. 2)"
    by (timed 20 \<open>simp\<close>)
  also have "\<dots> \<le> (\<Sum>q\<in>Q. card (F q))"
    by (rule sum_mono) (rule two)
  also have "\<dots> = card (\<Union>q\<in>Q. F q)"
    by (rule card_UN_disjoint[symmetric]) (use fin finF disj in auto)
  also have "\<dots> \<le> card {..<hb_c_sum}"
    by (rule card_mono) (use sub in auto)
  finally show ?thesis
    by (timed 20 \<open>simp\<close>)
qed

text \<open>The pool budget of a set of tables with the shape built by \<open>huft_build\<close>.\<close>

lemma tab_budget:
  fixes S :: "tab set" and L :: nat
  assumes c: "complete" and L1: "1 \<le> L" and fin: "finite S"
    and dist: "\<forall>T\<in>S. \<forall>T'\<in>S. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
    and dv: "\<forall>T\<in>S. L dvd td T" and tzL: "\<forall>T\<in>S. tz T \<le> L"
    and tzG: "\<forall>T\<in>S. 0 < td T \<longrightarrow> td T + tz T \<le> G"
    and inh: "\<forall>T\<in>S. 0 < td T \<longrightarrow> (\<exists>m. inQ (td T) (tq T) m)"
    and q0: "\<forall>T\<in>S. td T = 0 \<longrightarrow> tq T = 0"
  shows "(\<Sum>T\<in>S. (2::nat) ^ tz T + 1) \<le> tb hb_c_sum G L"
proof -
  define S0 where "S0 = {T\<in>S. td T = 0}"
  define Sh where "Sh = (\<lambda>h. {T\<in>S. td T = h * L})"
  have lvl: "\<exists>h\<in>{1..G}. td T = h * L \<and> h * L < G" if TS: "T \<in> S" and tp: "0 < td T" for T
  proof -
    have "L dvd td T"
      using dv TS by (timed 20 \<open>blast\<close>)
    then obtain h where h: "td T = L * h"
      by (timed 20 \<open>elim dvdE\<close>)
    have "\<exists>m. inQ (td T) (tq T) m"
      using inh TS tp by (timed 20 \<open>blast\<close>)
    then obtain m where mq: "inQ (td T) (tq T) m"
      by (timed 20 \<open>blast\<close>)
    have tG: "td T < G"
      using mq hb_k_bounds[of m] unfolding inQ_def by (timed 20 \<open>simp\<close>)
    have "1 \<le> h"
      using h tp by (cases h) simp_all
    moreover have "h \<le> td T"
      using h L1 by (timed 20 \<open>simp\<close>)
    then have "h \<le> G"
      using tG by simp
    ultimately show ?thesis
      using h tG by (intro bexI[of _ h]) (simp_all add: mult.commute)
  qed
  have Seq: "S = S0 \<union> (\<Union>h\<in>{1..G}. Sh h)"
  proof
    show "S \<subseteq> S0 \<union> (\<Union>h\<in>{1..G}. Sh h)"
    proof
      fix T assume T: "T \<in> S"
      show "T \<in> S0 \<union> (\<Union>h\<in>{1..G}. Sh h)"
      proof (cases "td T = 0")
        case True
        then show ?thesis using T by (timed 20 \<open>simp add: S0_def\<close>)
      next
        case False
        then obtain h where "h \<in> {1..G}" "td T = h * L"
          using lvl[OF T] by (timed 20 \<open>blast\<close>)
        then show ?thesis using T by (timed 20 \<open>auto simp: Sh_def\<close>)
      qed
    qed
  qed (auto simp: S0_def Sh_def)
  have finS0: "finite S0" and finSh: "finite (Sh h)" for h
    using fin by (timed 20 \<open>simp_all add: S0_def Sh_def\<close>)
  have dj0: "S0 \<inter> (\<Union>h\<in>{1..G}. Sh h) = {}"
    using L1 by (timed 20 \<open>auto simp: S0_def Sh_def\<close>)
  have djh: "Sh h \<inter> Sh h' = {}" if "h \<noteq> h'" for h h'
    using that L1 by (timed 20 \<open>auto simp: Sh_def\<close>)
  have "(\<Sum>T\<in>S. (2::nat) ^ tz T + 1) = (\<Sum>T\<in>S0. (2::nat) ^ tz T + 1) + (\<Sum>T\<in>(\<Union>h\<in>{1..G}. Sh h). (2::nat) ^ tz T + 1)"
    unfolding Seq by (rule sum.union_disjoint) (use finS0 finSh dj0 in auto)
  also have "(\<Sum>T\<in>(\<Union>h\<in>{1..G}. Sh h). (2::nat) ^ tz T + 1) = (\<Sum>h\<in>{1..G}. \<Sum>T\<in>Sh h. (2::nat) ^ tz T + 1)"
    by (rule sum.UNION_disjoint) (use finSh djh in auto)
  finally have split: "(\<Sum>T\<in>S. (2::nat) ^ tz T + 1) = (\<Sum>T\<in>S0. (2::nat) ^ tz T + 1) + (\<Sum>h\<in>{1..G}. \<Sum>T\<in>Sh h. (2::nat) ^ tz T + 1)" .
  have b0: "(\<Sum>T\<in>S0. (2::nat) ^ tz T + 1) \<le> 2 ^ L + 1"
  proof -
    have eq: "\<forall>T\<in>S0. \<forall>T'\<in>S0. T = T'"
      using dist q0 by (auto simp: S0_def)
    have one: "card S0 \<le> 1"
      using card_le_Suc0_iff_eq[OF finS0] eq by simp
    have "(\<Sum>T\<in>S0. (2::nat) ^ tz T + 1) \<le> (\<Sum>T\<in>S0. (2::nat) ^ L + 1)"
      by (rule sum_mono) (use tzL in \<open>auto simp: S0_def intro: power_increasing\<close>)
    also have "\<dots> = card S0 * (2 ^ L + 1)"
      by (timed 20 \<open>simp\<close>)
    also have "\<dots> \<le> 2 ^ L + 1"
      using one by (cases "card S0") simp_all
    finally show ?thesis .
  qed
  have bh: "(\<Sum>T\<in>Sh h. (2::nat) ^ tz T + 1) \<le> (if h * L < G then (hb_c_sum div 2) * (2 ^ min L (G - h * L) + 1) else 0)"
    if h: "h \<in> {1..G}" for h
  proof (cases "h * L < G")
    case False
    have "Sh h = {}"
    proof (rule ccontr)
      assume "Sh h \<noteq> {}"
      then obtain T where T: "T \<in> S" "td T = h * L"
        by (timed 20 \<open>auto simp: Sh_def\<close>)
      then have "0 < td T"
        using h L1 by (timed 20 \<open>simp\<close>)
      then show False
        using lvl[OF T(1)] T(2) False by (timed 20 \<open>auto\<close>)
    qed
    then show ?thesis
      using False by (timed 20 \<open>simp\<close>)
  next
    case True
    have pos: "0 < h * L"
      using h L1 by (timed 20 \<open>simp\<close>)
    have inj: "inj_on tq (Sh h)"
      using dist by (timed 20 \<open>auto simp: Sh_def inj_on_def\<close>)
    have "2 * card (tq ` Sh h) \<le> hb_c_sum"
    proof (rule level_count[OF c, where d = "h * L"])
      show "finite (tq ` Sh h)"
        using finSh by (timed 20 \<open>simp\<close>)
      show "\<forall>q\<in>tq ` Sh h. \<exists>m. inQ (h * L) q m"
      proof
        fix q assume "q \<in> tq ` Sh h"
        then obtain T where T: "T \<in> S" "td T = h * L" "q = tq T"
          by (auto simp: Sh_def)
        then have "0 < td T"
          using pos by simp
        then show "\<exists>m. inQ (h * L) q m"
          using inh T by metis
      qed
    qed
    then have card: "card (Sh h) \<le> hb_c_sum div 2"
      using card_image[OF inj] by (timed 20 \<open>simp\<close>)
    have "(\<Sum>T\<in>Sh h. (2::nat) ^ tz T + 1) \<le> (\<Sum>T\<in>Sh h. (2::nat) ^ min L (G - h * L) + 1)"
    proof (rule sum_mono)
      fix T assume T: "T \<in> Sh h"
      then have "tz T \<le> min L (G - h * L)"
        using tzL tzG pos by (timed 20 \<open>auto simp: Sh_def\<close>)
      then show "2 ^ tz T + 1 \<le> (2::nat) ^ min L (G - h * L) + 1"
        by (timed 20 \<open>simp add: power_increasing\<close>)
    qed
    also have "\<dots> = card (Sh h) * (2 ^ min L (G - h * L) + 1)"
      by (timed 20 \<open>simp\<close>)
    also have "\<dots> \<le> (hb_c_sum div 2) * (2 ^ min L (G - h * L) + 1)"
      using card by (rule mult_right_mono) simp
    finally show ?thesis
      using True by (timed 20 \<open>simp\<close>)
  qed
  have "(\<Sum>h\<in>{1..G}. \<Sum>T\<in>Sh h. (2::nat) ^ tz T + 1) \<le>
      (\<Sum>h\<in>{1..G}. if h * L < G then (hb_c_sum div 2) * (2 ^ min L (G - h * L) + 1) else 0)"
    by (rule sum_mono) (rule bh)
  then show ?thesis
    unfolding split tb_def using b0 by (timed 20 \<open>linarith\<close>)
qed

end

end
