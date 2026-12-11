theory Unzip_Huft_Link
  imports Unzip_Huft_Prologue Huft_Link
begin

section \<open>Decoding a symbol with the tables built by \<open>huft_build\<close>\<close>

text \<open>The pool holds correct tables for the code lengths \<open>ls\<close>, with root table at \<open>t0\<close>.\<close>

definition tab_ok :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "tab_ok ls G L V pl t0 u \<longleftrightarrow> (\<exists>TBL T0. huft_tables (hks ls G (2 ^ G - kraft G ls)) G L \<and>
     huft_tables.tabs_ok (hks ls G (2 ^ G - kraft G ls)) G L V pl TBL (length (hks ls G (2 ^ G - kraft G ls))) \<and>
     huft_tables.shape_ok (hks ls G (2 ^ G - kraft G ls)) G L TBL \<and>
     huft_tables.paths_ok (hks ls G (2 ^ G - kraft G ls)) G L TBL (length (hks ls G (2 ^ G - kraft G ls))) \<and>
     T0 \<in> TBL \<and> td T0 = 0 \<and> tq T0 = 0 \<and> tz T0 = L \<and> tu T0 = t0 \<and>
     (\<forall>x \<in> set ls. x \<le> G) \<and> G \<le> 16 \<and> (\<forall>T \<in> TBL. 2 \<le> tu T \<and> tu T + 2 ^ tz T \<le> Suc u))"

text \<open>The tables only depend on the pool up to \<open>u\<close>.\<close>

lemma tab_ok_frame:
  assumes tab: "tab_ok ls G L V pl t0 u" and fr: "\<forall>x \<le> u. pl' x = pl x"
  shows "tab_ok ls G L V pl' t0 u"
proof -
  have cong: "huft_tables.tabs_ok ks G L V pl' TBL M"
    if ht: "huft_tables ks G L" and ok: "huft_tables.tabs_ok ks G L V pl TBL M"
      and rg: "\<forall>T \<in> TBL. 2 \<le> tu T \<and> tu T + 2 ^ tz T \<le> Suc u" for ks TBL M
  proof (rule huft_tables.tabs_ok_cong[OF ht ok])
    show "\<forall>T\<in>TBL. \<forall>j < 2 ^ tz T. pl' (tu T + j) = pl (tu T + j)"
    proof (intro ballI allI impI)
      fix T and j :: nat assume T: "T \<in> TBL" and j: "j < 2 ^ tz T"
      have "tu T + j \<le> u"
        using rg T j by fastforce
      then show "pl' (tu T + j) = pl (tu T + j)"
        using fr by blast
    qed
  qed
  show ?thesis
    using tab cong unfolding tab_ok_def by blast
qed

context gzip_all_global_addresses
begin

text \<open>The value of the table entry of symbol \<open>v\<close>.\<close>

definition symv :: "(16 word ptr \<Rightarrow> 16 word) \<Rightarrow> 32 word \<Rightarrow> 16 word ptr \<Rightarrow> 16 word ptr \<Rightarrow> nat \<Rightarrow> nat \<times> nat" where
  "symv h sa d e v = (let w = (of_nat v :: 32 word) in
     if w < sa then (if w < 0x100 then 16 else 15, unat (UCAST(32 \<rightarrow> 16) w))
     else (unat (UCAST(16 \<rightarrow> 8) (h (e +\<^sub>p uint (w - sa)))), unat (h (d +\<^sub>p uint (w - sa)))))"

lemma hval_symv:
  assumes v: "\<forall>m < N. aview (hb_v_'' s0) m = sy ! m"
    and s: "hb_s_'' s0 = sa" "hb_d_'' s0 = d" "hb_e_'' s0 = e"
    and n: "hb_n_'' s0 = of_nat N" "N \<le> 288" and m: "m < N"
  shows "hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>) = symv (heap_w16 s0) sa d e (sy ! m)"
proof -
  have m288: "m < 288"
    using m n by simp
  have pv: "hb_v_'' s0.[m] = of_nat (sy ! m)"
    using v[rule_format, OF m] m288 by (intro word_of_unat) (simp add: aview_def)
  have lt: "\<not> (of_nat N :: 32 word) \<le> of_nat m"
    using m n by (simp add: word_le_nat_alt unat_of_nat_eq)
  have um: "unat (of_nat m :: 32 word) = m"
    using m288 by (simp add: unat_of_nat_eq)
  show ?thesis
    using m lt um pv s n by (simp add: hval_def symv_def Let_def)
qed

lemma brel_tab_ok:
  assumes br: "brel ks G L V N s0 t TBL pth (length ks) used"
    and su: "bsetup ks G L V N s0"
    and ks: "ks = hks ls G (2 ^ G - kraft G ls)" and lsG: "\<forall>x \<in> set ls. x \<le> G"
  shows "tab_ok ls G L V (pool_of t) (unat (huft_t t)) used"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16"
    using su unfolding bsetup_def by blast+
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have ok: "hb.tabs_ok (pool_of t) TBL (length ks)" and sh: "hb.shape_ok TBL" and pa: "hb.paths_ok TBL (length ks)"
    and bd: "hb.bounded TBL" and rg: "hb.region TBL used" and po: "hb.path_ok pth TBL (length ks)"
    and us: "unat (huft_used_'' t) = used" "used \<le> 0x3FFFF"
    and htt: "huft_t t = of_nat (tu (pth ! 0))" and tz0: "tz (pth ! 0) = L"
    using br unfolding brel_def bcore_def by blast+
  have pne: "pth \<noteq> []"
    using po by (simp add: hb.path_ok_def)
  have p0: "pth ! 0 \<in> TBL" "td (pth ! 0) = 0"
    using po pne by (simp_all add: hb.path_ok_def)
  have tq0: "tq (pth ! 0) = 0"
    using bd p0 unfolding hb.bounded_def by fastforce
  have "tu (pth ! 0) + 2 ^ tz (pth ! 0) \<le> Suc used"
    using rg p0 unfolding hb.region_def by blast
  then have "tu (pth ! 0) \<le> 262144"
    using us by linarith
  then have "tu (pth ! 0) < 2 ^ 32"
    by simp
  then have ut: "unat (huft_t t) = tu (pth ! 0)"
    unfolding htt by (simp add: unat_of_nat_eq)
  show ?thesis
    unfolding tab_ok_def
    using ht ok sh pa p0 tq0 tz0 ut lsG G16 rg unfolding ks hb.region_def
    by (intro exI[of _ TBL] exI[of _ "pth ! 0"]) simp
qed

lemma brel_budget:
  assumes br: "brel ks G L V N s0 t TBL pth m used" and su: "bsetup ks G L V N s0"
  shows "used \<le> unat (huft_used_'' s0) + tb (length ks) G L"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and gs: "hb_g_'' s0 = of_nat G"
    using su unfolding bsetup_def by blast+
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have cpl: "hb.complete"
    using su unfolding bsetup_def by blast
  have sh: "hb.shape_ok TBL" and bd: "hb.bounded TBL" and inh: "hb.inhabited TBL"
    using br unfolding brel_def bcore_def by blast+
  have pf: "pfr s0 t TBL used"
    using br unfolding brel_def by blast
  have pfin: "finite TBL" and psum: "used = unat (huft_used_'' s0) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1)"
    and pdist: "\<forall>T\<in>TBL. \<forall>T'\<in>TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
    and ptg: "\<forall>T\<in>TBL. td T + tz T \<le> unat (hb_g_'' s0)"
    using pf unfolding pfr_def by blast+
  have g0: "unat (hb_g_'' s0) = G"
    using gs G16 by (simp add: unat_of_nat_eq)
  have "(\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1) \<le> tb hb.hb_c_sum G L"
  proof (rule hb.tab_budget[OF cpl hb.l_pos pfin pdist])
    show "\<forall>T\<in>TBL. L dvd td T"
      using sh unfolding hb.shape_ok_def by blast
    show "\<forall>T\<in>TBL. tz T \<le> L"
      using bd unfolding hb.bounded_def by blast
    show "\<forall>T\<in>TBL. 0 < td T \<longrightarrow> td T + tz T \<le> G"
      using ptg g0 by simp
    show "\<forall>T\<in>TBL. 0 < td T \<longrightarrow> (\<exists>m. hb.inQ (td T) (tq T) m)"
      using inh unfolding hb.inhabited_def by blast
    show "\<forall>T\<in>TBL. td T = 0 \<longrightarrow> tq T = 0"
      using bd unfolding hb.bounded_def by fastforce
  qed
  then show ?thesis
    using psum by simp
qed


section \<open>Pool budgets of the codes accepted by the specification\<close>

lemma tb_ge: "2 ^ L + 1 \<le> tb M G L"
  unfolding tb_def by simp

lemma tb_GL: "G \<le> L \<Longrightarrow> 1 \<le> L \<Longrightarrow> tb M G L = 2 ^ L + 1"
proof -
  assume a: "G \<le> L" "1 \<le> L"
  have "\<forall>h\<in>{1..G}. \<not> h * L < G"
  proof
    fix h :: nat assume "h \<in> {1..G}"
    then have "L \<le> h * L" by simp
    then show "\<not> h * L < G" using a by linarith
  qed
  then show ?thesis unfolding tb_def by simp
qed

lemma tb_mono:
  assumes "M \<le> M'" "G \<le> G'"
  shows "tb M G L \<le> tb M' G' L"
proof -
  let ?f = "\<lambda>M G h. if h * L < G then (M div 2) * (2 ^ min L (G - h * L) + 1) else (0::nat)"
  have "(\<Sum>h\<in>{1..G}. ?f M G h) \<le> (\<Sum>h\<in>{1..G}. ?f M' G' h)"
  proof (rule sum_mono)
    fix h assume "h \<in> {1..G}"
    show "?f M G h \<le> ?f M' G' h"
    proof (cases "h * L < G")
      case True
      then have g: "h * L < G'" using assms by simp
      have "M div 2 \<le> M' div 2" using assms by (simp add: div_le_mono)
      moreover have "(2::nat) ^ min L (G - h * L) \<le> 2 ^ min L (G' - h * L)"
        using assms by (intro power_increasing) simp_all
      ultimately show ?thesis using True g by (simp add: add_mono mult_le_mono)
    qed simp
  qed
  also have "\<dots> \<le> (\<Sum>h\<in>{1..G'}. ?f M' G' h)"
    by (rule sum_mono2) (use assms in auto)
  finally show ?thesis unfolding tb_def by simp
qed

lemma kraft_le_min:
  assumes "\<forall>x \<in> set ls. x \<noteq> 0 \<longrightarrow> c \<le> x"
  shows "kraft G ls \<le> length ls * 2 ^ (G - c)"
  using assms
proof (induction ls)
  case Nil
  then show ?case by (simp add: kraft_def)
next
  case (Cons a ls)
  have "(if a = 0 then 0 else (2::nat) ^ (G - a)) \<le> 2 ^ (G - c)"
    using Cons.prems by (auto intro: power_increasing)
  moreover have "kraft G ls \<le> length ls * 2 ^ (G - c)"
    using Cons by simp
  ultimately show ?case
    by (simp add: kraft_def)
qed

lemma tb_valid:
  fixes ls :: "nat list"
  assumes hk: "huft_ok ls" and nz: "\<exists>x \<in> set ls. x \<noteq> 0" and N: "length ls \<le> Nmax" and Nm: "Nmax < 2 ^ Suc m0"
    and m: "1 \<le> m0" "m0 \<le> 15"
  defines "G \<equiv> fold max ls 0" and "L \<equiv> min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0)"
  shows "tb (length (hks ls G (2 ^ G - kraft G ls))) G L \<le> tb Nmax 15 m0"
proof -
  define j0 where "j0 = (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)"
  have LL: "L = min (max m0 j0) G"
    unfolding L_def j0_def G_def ..
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  obtain x where x: "x \<in> set ls" "x \<noteq> 0"
    using nz by blast
  have cx: "1 \<le> x \<and> count_list ls x \<noteq> 0"
    using x by (simp add: count_list_0_iff)
  have j0: "1 \<le> j0" "j0 \<le> x"
    unfolding j0_def using LeastI[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0", OF cx]
      Least_le[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0" x, OF cx] by simp_all
  have xG: "x \<le> G" using lsG x by blast
  have hk': "G \<le> 15" "kraft G ls = 2 ^ G \<or> (kraft G ls < 2 ^ G \<and> G \<le> 1)"
    using hk unfolding huft_ok_def G_def Let_def by simp_all
  have base: "2 ^ m0 + 1 \<le> tb Nmax 15 m0"
    by (rule tb_ge)
  show ?thesis
  proof (cases "G \<le> m0")
    case True
    then have L: "L = G" using LL j0 x xG by simp
    have "tb (length (hks ls G (2 ^ G - kraft G ls))) G L = 2 ^ G + 1"
      unfolding L by (rule tb_GL) (use j0 x xG in simp_all)
    also have "\<dots> \<le> 2 ^ m0 + 1"
      using True by (simp add: power_increasing)
    finally show ?thesis using base by simp
  next
    case False
    then have Gm: "m0 < G" by simp
    then have cpl: "kraft G ls = 2 ^ G"
      using hk'(2) m by auto
    have jm: "j0 \<le> m0"
    proof (rule ccontr)
      assume "\<not> j0 \<le> m0"
      then have jm': "Suc m0 \<le> j0" by simp
      have low: "\<forall>z \<in> set ls. z \<noteq> 0 \<longrightarrow> Suc m0 \<le> z"
      proof (intro ballI impI)
        fix z assume z: "z \<in> set ls" "z \<noteq> 0"
        have "1 \<le> z \<and> count_list ls z \<noteq> 0" using z by (simp add: count_list_0_iff)
        then have "j0 \<le> z" unfolding j0_def by (rule Least_le)
        then show "Suc m0 \<le> z" using jm' by simp
      qed
      have "kraft G ls \<le> length ls * 2 ^ (G - Suc m0)"
        by (rule kraft_le_min[OF low])
      also have "\<dots> \<le> Nmax * 2 ^ (G - Suc m0)"
        using N by simp
      also have "\<dots> < 2 ^ Suc m0 * 2 ^ (G - Suc m0)"
        using Nm by simp
      also have "\<dots> = 2 ^ (Suc m0 + (G - Suc m0))"
        by (simp only: power_add)
      also have "\<dots> = 2 ^ G"
        using Gm by simp
      finally show False using cpl by simp
    qed
    have L: "L = m0" using LL jm Gm by simp
    have y0: "2 ^ G - kraft G ls = 0" using cpl by simp
    have len: "length (hks ls G (2 ^ G - kraft G ls)) \<le> Nmax"
      unfolding y0 hks_def using length_syms_le[of ls G] N by simp
    show ?thesis
      unfolding L by (rule tb_mono[OF len hk'(1)])
  qed
qed

lemma tb_two:
  assumes "G \<le> 3 * L" "2 \<le> G"
  shows "tb M G L = 2 ^ L + 1 + (if L < G then (M div 2) * (2 ^ min L (G - L) + 1) else 0) +
    (if 2 * L < G then (M div 2) * (2 ^ min L (G - 2 * L) + 1) else 0)"
proof -
  let ?f = "\<lambda>h. if h * L < G then (M div 2) * (2 ^ min L (G - h * L) + 1) else (0::nat)"
  have s: "{1..G} = {1, 2} \<union> {3..G}"
    using assms(2) by auto
  have z: "(\<Sum>h\<in>{3..G}. ?f h) = 0"
  proof (rule sum.neutral, rule ballI)
    fix h assume "h \<in> {3..G}"
    then have "3 \<le> h" by simp
    then have "3 * L \<le> h * L" by (rule mult_le_mono1)
    then have "\<not> h * L < G" using assms(1) by linarith
    then show "?f h = 0" by simp
  qed
  have "(\<Sum>h\<in>{1..G}. ?f h) = (\<Sum>h\<in>{1, 2}. ?f h) + (\<Sum>h\<in>{3..G}. ?f h)"
    unfolding s by (rule sum.union_disjoint) auto
  then show ?thesis
    unfolding tb_def using z by simp
qed

lemma tb_values: "tb 288 15 9 = 9873" "tb 30 15 6 = 1175" "tb 19 15 7 = 1317" "tb 288 9 7 = 849"
  by (simp_all add: tb_two)

theorem huft_build_tab:
  fixes s :: lifted_globals and ls :: "nat list" and b n sa :: "32 word" and d e :: "16 word ptr"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and l15: "\<forall>x \<in> set ls. x \<le> 15"
    and m: "slv s m = of_nat m0" "1 \<le> m0" "m0 \<le> 9"
    and vt: "IS_VALID(32 word) s tp" and vm: "IS_VALID(32 word) s (mptr m)" and tm: "tp \<noteq> mptr m"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) s (e +\<^sub>p int k) \<and> IS_VALID(16 word) s (d +\<^sub>p int k)"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
  defines "G \<equiv> fold max ls 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0"
  defines "L \<equiv> min (max m0 j0) G"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  assumes kr: "kraft G ls \<le> 2 ^ G"
    and few: "(kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L"
    and bud3: "used + 3 \<le> 0x3FFFF" and bud: "used + tb (length (hks ls G y)) G L \<le> 0x3FFFF"
  shows "huft_build' b n sa d e tp m \<bullet> s \<lbrace>\<lambda>r t.
    hb_r_'' t = tp \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    ((G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s) \<or>
    (0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
        (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 s) sa d e v)) \<and>
     used \<le> unat (huft_used_'' t) \<and> unat (huft_used_'' t) \<le> used + tb (length (hks ls G y)) G L \<and>
     unat (huft_used_'' t) \<le> 0x3FFFF \<and> pool_valid t \<and>
     (\<forall>x \<le> used. pool_of t x = pool_of s x)))\<rbrace>"
proof -
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  have N288: "length (syms ls G) \<le> 288"
    using length_syms_le[of ls G] ls n by simp
  show ?thesis
    apply (rule runs_to_weaken[OF huft_build'_correct[OF ls n l15 m vt vm tm sy us pv]])
    subgoal using kr unfolding G_def .
    subgoal using few unfolding G_def j0_def L_def .
    subgoal using bud3 .
    subgoal using bud unfolding G_def j0_def L_def y_def .
    subgoal premises p0 for r t
    proof -
      note p = p0[folded G_def, folded j0_def, folded L_def, folded y_def]
      have hrt: "hb_r_'' t = tp" and frt: "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p"
        using p by blast+
      note pd = p[THEN conjunct2, THEN conjunct2]
      show ?thesis
    proof (cases "G = 0")
      case True
      then show ?thesis
        using p by auto
    next
      case False
      then obtain s0 TBL pth used' where G0: "0 < G" and rr: "(r = Result 0 \<or> r = Result 1)" "(r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1)"
        and hb: "hbe t = hbe s" and slv: "slv t m = of_nat L"
        and su: "bsetup (hks ls G y) G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m (length (syms ls G)))\<rparr>)) (length (syms ls G)) s0"
        and br: "brel (hks ls G y) G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m (length (syms ls G)))\<rparr>)) (length (syms ls G)) s0 t TBL pth (length (hks ls G y)) used'"
        and f0: "\<forall>m < length (syms ls G). aview (hb_v_'' s0) m = syms ls G ! m" "hb_s_'' s0 = sa"
          "hb_d_'' s0 = d" "hb_e_'' s0 = e" "hb_n_'' s0 = of_nat (length (syms ls G))"
        and ps0: "pool_of s0 = pool_of s" "huft_used_'' s0 = huft_used_'' s"
        using pd False
        apply -
        apply (erule disjE)
         apply simp
        apply (elim conjE exE)
        apply (rule asm_rl)
        apply (erule meta_allE)+
        apply (erule meta_impE, assumption)+
        apply assumption
        done
      have tab0: "tab_ok ls G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m (length (syms ls G)))\<rparr>)) (pool_of t) (unat (huft_t t)) used'"
        by (rule brel_tab_ok[OF br su _ lsG]) (simp add: y_def)
      have tab: "tab_ok ls G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m (length (syms ls G)))\<rparr>)) (pool_of t) (unat (heap_w32 t tp)) used'"
        using tab0 hrt by simp
      have ut: "unat (huft_used_'' t) = used'" "used' \<le> 0x3FFFF" "pool_valid t"
        and pf: "pfr s0 t TBL used'"
        using br unfolding brel_def bcore_def by blast+
      have uu: "used \<le> used'" and pfx: "\<forall>x \<le> used. pool_of t x = pool_of s x"
        using pf ps0 us(1) unfolding pfr_def by simp_all
      have h16: "heap_w16 s0 = heap_w16 s"
      proof -
        have "bframe t = bframe s0"
          using br unfolding brel_def by blast
        then have "heap_w16 t = heap_w16 s0"
          by (rule bframe_sel)
        moreover have "heap_w16 (hbe t) = heap_w16 (hbe s)"
          using hb by simp
        ultimately show ?thesis
          by (simp add: hbe_def)
      qed
      have val: "hval (s0\<lparr>hb_p_'' := of_nat (min (idx ls v) (length (syms ls G)))\<rparr>) = symv (heap_w16 s) sa d e v"
        if "v < length ls" "ls ! v \<noteq> 0" for v
      proof -
        have v1: "1 \<le> ls ! v" "ls ! v \<le> G"
          using that lsG by auto
        have il: "idx ls v < length (syms ls G)"
          by (rule idx_less[OF that(1) v1])
        have "syms ls G ! idx ls v = v"
          by (rule take_syms(2)[OF that(1) v1])
        then show ?thesis
          using hval_symv[OF f0 N288 il] h16 by simp
      qed
      have exV: "\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
          (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 s) sa d e v)"
        using tab[folded ut(1)] val by blast
      have uu': "used \<le> unat (huft_used_'' t)" "unat (huft_used_'' t) \<le> 0x3FFFF"
        using uu ut by simp_all
      have ub: "unat (huft_used_'' t) \<le> used + tb (length (hks ls G y)) G L"
        using brel_budget[OF br su] ut(1) ps0(2) us(1) unfolding y_def by simp
      show ?thesis
        using hrt frt G0 rr hb slv exV uu' ut(3) pfx ub by blast
    qed
    qed
    done
qed

end

end
