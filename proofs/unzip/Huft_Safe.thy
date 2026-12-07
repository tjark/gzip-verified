theory Huft_Safe
  imports Huft_Table
begin

section \<open>The structure of Gzip's tables for any code\<close>

text \<open>
  For an incomplete code with maximal length at least 2, Gzip builds the tables (with dummy codes
  of maximal length) and then rejects the code. These tables need not satisfy the invariants of
  \<^locale>\<open>huft_tables\<close>: a code that needs several new levels at once gets intermediate tables
  of more than \<open>l\<close> bits. The structure that makes Gzip's writes stay inside its tables still
  holds: the tables on the path of the current code, the closed tables off the path, and the
  allocation. \<open>spath_ok\<close> is \<^const>\<open>huft_tables.path_ok\<close> without the table sizes, and \<open>slast\<close>
  says that the last table of the path is big enough for the codes still to come below it.
\<close>

context huft_tables
begin

definition spath_ok :: "tab list \<Rightarrow> tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "spath_ok pth TBL m \<longleftrightarrow> pth \<noteq> [] \<and>
     (\<forall>h < length pth. pth ! h \<in> TBL \<and> td (pth ! h) = h * l \<and> (m < hb_c_sum \<longrightarrow> inQ (h * l) (tq (pth ! h)) m)) \<and>
     (\<forall>h < length pth - 1. l \<le> tz (pth ! h))"

definition slast :: "tab list \<Rightarrow> nat \<Rightarrow> bool" where
  "slast pth m \<longleftrightarrow> l \<le> tz (last pth) \<or>
     (\<forall>m'. m \<le> m' \<longrightarrow> inQ (td (last pth)) (tq (last pth)) m' \<longrightarrow> hb_k m' \<le> td (last pth) + tz (last pth))"

definition sbounded :: "tab set \<Rightarrow> bool" where
  "sbounded TBL \<longleftrightarrow> (\<forall>T\<in>TBL. tq T < 2 ^ td T \<and> 1 \<le> tz T \<and> td T + tz T \<le> G)"

lemma on_path_s:
  assumes po: "spath_ok pth TBL m" and co: "closed_ok pth TBL m" and m: "m < hb_c_sum"
    and T: "T \<in> TBL" "inQ (td T) (tq T) m"
  shows "\<exists>h < length pth. T = pth ! h \<and> td T = h * l"
proof -
  have "T \<in> set pth"
    using co T unfolding closed_ok_def by blast
  then obtain h where "h < length pth" "T = pth ! h"
    by (auto simp: in_set_conv_nth)
  then show ?thesis
    using po by (auto simp: spath_ok_def)
qed

lemma td_last_s:
  assumes "spath_ok pth TBL m"
  shows "td (last pth) = (length pth - 1) * l" "last pth \<in> TBL"
  using assms by (simp_all add: spath_ok_def last_conv_nth)

lemma last_inQ_s:
  assumes "spath_ok pth TBL m" "m < hb_c_sum"
  shows "inQ (td (last pth)) (tq (last pth)) m"
  using assms by (simp add: spath_ok_def last_conv_nth)

lemma fresh_node_s:
  assumes pa: "paths_ok TBL m" and po: "spath_ok pth TBL m" and co: "closed_ok pth TBL m"
    and m: "m < hb_c_sum" and d: "td (last pth) < d" "l dvd d" "d < hb_k m"
    and m0: "m0 < m" "inQ d (cv_pos m div 2 ^ (G - d)) m0"
  shows False
proof -
  obtain h where h: "d = h * l"
    using d(2) by (metis dvdE mult.commute)
  have "0 < h * l"
    using d(1) h by (cases "h * l") simp_all
  moreover have "h * l < hb_k m0"
    using d h m0(2) by (simp add: inQ_def)
  ultimately have "0 < h * l \<and> h * l < hb_k m0"
    by simp
  then obtain T where T: "T \<in> TBL" "td T = d" "inQ d (tq T) m0"
    using pa m0(1) h unfolding paths_ok_def by blast
  have "tq T = cv_pos m div 2 ^ (G - d)"
    using inQ_q_unique[OF T(3) m0(2)] .
  then have "inQ (td T) (tq T) m"
    using T(2) d m by (simp add: inQ_def)
  then obtain h' where h': "h' < length pth" "td T = h' * l"
    using on_path_s[OF po co m T(1)] by blast
  then have "h' * l \<le> (length pth - 1) * l"
    by (intro mult_le_mono1) simp
  then have "td T \<le> td (last pth)"
    using td_last_s[OF po] h' by simp
  then show False
    using T(2) d(1) by simp
qed

lemma newtab_first_s:
  assumes pa: "paths_ok TBL m" and po: "spath_ok pth TBL m" and co: "closed_ok pth TBL m"
    and m: "m < hb_c_sum" and deep: "td (last pth) + l < hb_k m"
    and d': "d' = td (last pth) + l" and q': "q' = cv_pos m div 2 ^ (G - d')"
  shows "inQ d' q' m" "cv_pos m = q' * 2 ^ (G - d')" "cv m = q' * 2 ^ (hb_k m - d')"
    "rv (hb_k m) (cv m) = rv d' q'" "rv (hb_k m) (cv m) < 2 ^ d'"
proof -
  have L: "td (last pth) = (length pth - 1) * l"
    using td_last_s[OF po] by simp
  have dK: "d' < hb_k m"
    using deep d' by simp
  show Qn: "inQ d' q' m"
    using m dK q' by (simp add: inQ_def)
  have ldvd: "l dvd d'"
    using L d' by simp
  have nofin: "\<not> inQ d' q' m0" if "m0 < m" for m0
  proof
    assume "inQ d' q' m0"
    then show False
      using fresh_node_s[OF pa po co m _ ldvd dK that] d' q' l_pos by simp
  qed
  show first: "cv_pos m = q' * 2 ^ (G - d')"
    by (rule inQ_first[OF fits Qn]) (use nofin in blast)
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp
  have "(2::nat) ^ (G - d') = 2 ^ (hb_k m - d') * 2 ^ (G - hb_k m)"
    using dK km by (simp flip: power_add)
  then have "cv m * 2 ^ (G - hb_k m) = (q' * 2 ^ (hb_k m - d')) * 2 ^ (G - hb_k m)"
    using first cv_pos_cv[OF m] by (simp add: mult.assoc)
  then show cv: "cv m = q' * 2 ^ (hb_k m - d')"
    by simp
  have "rv (d' + (hb_k m - d')) (q' * 2 ^ (hb_k m - d')) = rv d' q'"
    by (rule rv_shift)
  then show rvq: "rv (hb_k m) (cv m) = rv d' q'"
    using dK cv by simp
  show "rv (hb_k m) (cv m) < 2 ^ d'"
    unfolding rvq by (rule rv_less)
qed

text \<open>A code that needs a deeper table has a last table of at least \<open>l\<close> bits.\<close>

lemma slast_deep:
  assumes po: "spath_ok pth TBL m" and la: "slast pth m" and m: "m < hb_c_sum"
    and deep: "td (last pth) + l < hb_k m"
  shows "l \<le> tz (last pth)"
proof (rule ccontr)
  assume n: "\<not> l \<le> tz (last pth)"
  then have "hb_k m \<le> td (last pth) + tz (last pth)"
    using la last_inQ_s[OF po m] unfolding slast_def by blast
  then show False
    using n deep by simp
qed

text \<open>A code that needs no deeper table fits into the last table.\<close>

lemma slast_fits:
  assumes po: "spath_ok pth TBL m" and la: "slast pth m" and m: "m < hb_c_sum"
    and nd: "hb_k m \<le> td (last pth) + l"
  shows "hb_k m \<le> td (last pth) + tz (last pth)"
  using la last_inQ_s[OF po m] nd unfolding slast_def by force

text \<open>The entry of the link to a new table lies inside its parent, the last table of the path.\<close>

lemma link_index:
  assumes pa: "paths_ok TBL m" and po: "spath_ok pth TBL m" and co: "closed_ok pth TBL m"
    and la: "slast pth m" and m: "m < hb_c_sum" and deep: "td (last pth) + l < hb_k m"
  shows "rv (hb_k m) (cv m) div 2 ^ td (last pth) < 2 ^ tz (last pth)"
proof -
  have lz: "l \<le> tz (last pth)"
    by (rule slast_deep[OF po la m deep])
  have "rv (hb_k m) (cv m) < 2 ^ (td (last pth) + l)"
    using newtab_first_s(5)[OF pa po co m deep refl refl] .
  also have "\<dots> \<le> 2 ^ (td (last pth) + tz (last pth))"
    using lz by (intro power_increasing) simp_all
  finally show ?thesis
    by (simp add: div_less_iff_less_mult power_add mult.commute)
qed

subsection \<open>A new table\<close>

theorem newtab_safe:
  assumes pa: "paths_ok TBL m" and inh: "inhabited TBL" and dj: "disjoint TBL" and rg: "region TBL used"
    and po: "spath_ok pth TBL m" and co: "closed_ok pth TBL m" and la: "slast pth m" and sb: "sbounded TBL"
    and m: "m < hb_c_sum" and deep: "td (last pth) + l < hb_k m"
    and d': "d' = td (last pth) + l" and q': "q' = cv_pos m div 2 ^ (G - d')"
    and a: "a + 1 = hb_x (hb_k m) - m"
    and zb: "zb = tsize hb_c d' (min (G - d') l) (hb_k m) a"
  defines "Tn \<equiv> (used + 2, d', q', zb)"
  shows "paths_ok (insert Tn TBL) m" "inhabited (insert Tn TBL)" "disjoint (insert Tn TBL)"
    "region (insert Tn TBL) (used + 1 + 2 ^ zb)" "spath_ok (pth @ [Tn]) (insert Tn TBL) m"
    "closed_ok (pth @ [Tn]) (insert Tn TBL) m" "slast (pth @ [Tn]) m" "sbounded (insert Tn TBL)"
    "d' + zb \<le> G" "1 \<le> zb" "hb_k m \<le> d' + zb \<or> d' + l < hb_k m"
proof -
  let ?L = "last pth" and ?k = "hb_k m" and ?z = "min (G - d') l"
  have sel: "tu Tn = used + 2" "td Tn = d'" "tq Tn = q'" "tz Tn = zb"
    by (simp_all add: Tn_def)
  have pne: "pth \<noteq> []"
    using po by (simp add: spath_ok_def)
  have L: "?L \<in> TBL" "td ?L = (length pth - 1) * l"
    using td_last_s[OF po] by simp_all
  have km: "1 \<le> ?k" "?k \<le> G"
    using hb_k_bounds[OF m] by simp_all
  have dK: "d' < ?k"
    using deep d' by simp
  note nf = newtab_first_s[OF pa po co m deep d' q']
  have Qn: "inQ d' q' m"
    by (rule nf(1))
  have zbb: "?k - d' \<le> zb" "zb \<le> max ?z (?k - d')"
    using tsize_bounds[of ?k d' hb_c ?z a] zb by simp_all
  show z1: "1 \<le> zb"
    using zbb dK by simp
  show dz: "d' + zb \<le> G"
    using zbb km dK by simp
  have lz: "l \<le> tz ?L"
    by (rule slast_deep[OF po la m deep])
  have lastn: "slast (pth @ [Tn]) m \<and> (?k \<le> d' + zb \<or> d' + l < ?k)"
  proof (cases "d' + l < ?k")
    case True
    have "l < ?k - d'"
      using True by linarith
    then have "\<not> (?k - d' < ?z)"
      by simp
    then have "zb = ?k - d'"
      unfolding zb tsize_def by (simp only: if_not_P[of "_ \<and> \<not> _"] de_Morgan_conj simp_thms) simp
    then have "l \<le> zb"
      using True by simp
    then show ?thesis
      using True by (simp add: slast_def sel)
  next
    case False
    then have kz: "?k \<le> d' + ?z"
      using km by simp
    have fl: "zb = ?z \<or> (\<forall>m'. inQ d' q' m' \<longrightarrow> hb_k m' \<le> d' + zb)"
      using tsize_fills[OF fits Qn nf(2) a _ kz] dK km zb by simp
    have "l \<le> zb \<or> (\<forall>m'. inQ d' q' m' \<longrightarrow> hb_k m' \<le> d' + zb)"
    proof (cases "zb = ?z")
      case True
      show ?thesis
      proof (cases "l \<le> G - d'")
        case True
        then show ?thesis
          using \<open>zb = ?z\<close> by simp
      next
        case False
        then have "zb = G - d'"
          using \<open>zb = ?z\<close> by simp
        moreover have "hb_k m' \<le> G" if "inQ d' q' m'" for m'
          using that hb_k_bounds by (simp add: inQ_def)
        ultimately show ?thesis
          using dz by auto
      qed
    next
      case False
      then show ?thesis
        using fl by simp
    qed
    then show ?thesis
      using zbb by (auto simp: slast_def sel)
  qed
  show "slast (pth @ [Tn]) m"
    using lastn by simp
  show "?k \<le> d' + zb \<or> d' + l < ?k"
    using lastn by simp
  have rgT: "2 \<le> tu T \<and> tu T + 2 ^ tz T \<le> Suc used" if "T \<in> TBL" for T
    using rg that by (simp add: region_def)
  have nin: "Tn \<notin> TBL"
  proof
    assume "Tn \<in> TBL"
    then have "used + 2 + 2 ^ zb \<le> Suc used"
      using rgT sel by fastforce
    then show False
      by simp
  qed
  show "paths_ok (insert Tn TBL) m"
    using pa unfolding paths_ok_def by blast
  show "inhabited (insert Tn TBL)"
    using inh Qn m sel unfolding inhabited_def by (auto simp: inQ_def)
  show "disjoint (insert Tn TBL)"
    unfolding disjoint_def
  proof (intro ballI impI allI)
    fix T T' and j j' :: nat
    assume T: "T \<in> insert Tn TBL" and T': "T' \<in> insert Tn TBL" and ne: "T \<noteq> T'"
      and j: "j < 2 ^ tz T" and j': "j' < 2 ^ tz T'"
    have old: "tu X + i < used + 1" if "X \<in> TBL" "i < 2 ^ tz X" for X i
      using rgT[OF that(1)] that(2) by simp
    show "tu T + j \<noteq> tu T' + j'"
    proof (cases "T = Tn")
      case True
      then have "T' \<in> TBL"
        using T' ne by simp
      then show ?thesis
        using old[OF _ j'] True sel by fastforce
    next
      case False
      then have TT: "T \<in> TBL"
        using T by simp
      show ?thesis
      proof (cases "T' = Tn")
        case True
        then show ?thesis
          using old[OF TT j] sel by fastforce
      next
        case False
        then have "T' \<in> TBL"
          using T' by simp
        then show ?thesis
          using dj TT ne j j' unfolding disjoint_def by blast
      qed
    qed
  qed
  show "region (insert Tn TBL) (used + 1 + 2 ^ zb)"
    unfolding region_def using rgT sel by fastforce
  show "sbounded (insert Tn TBL)"
    using sb inQ_q_less[OF Qn] z1 dz sel unfolding sbounded_def by auto
  have dl: "d' = length pth * l"
    using d' L pne by (cases "length pth") simp_all
  have ph: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * l \<and> inQ (h * l) (tq (pth ! h)) m"
    "\<And>h. h < length pth - 1 \<Longrightarrow> l \<le> tz (pth ! h)"
    using po m by (simp_all add: spath_ok_def)
  have lzn: "l \<le> tz (pth ! (length pth - 1))"
    using lz pne by (simp add: last_conv_nth)
  show "spath_ok (pth @ [Tn]) (insert Tn TBL) m"
    unfolding spath_ok_def
  proof (intro conjI allI impI)
    show "pth @ [Tn] \<noteq> []"
      by simp
  next
    fix h assume h: "h < length (pth @ [Tn])"
    show "(pth @ [Tn]) ! h \<in> insert Tn TBL"
      using ph(1) h by (cases "h < length pth") (simp_all add: nth_append)
    show "td ((pth @ [Tn]) ! h) = h * l"
      using ph(1) h dl sel by (cases "h < length pth") (simp_all add: nth_append)
  next
    fix h assume h: "h < length (pth @ [Tn])" "m < hb_c_sum"
    show "inQ (h * l) (tq ((pth @ [Tn]) ! h)) m"
    proof (cases "h < length pth")
      case True
      then show ?thesis
        using ph(1) by (simp add: nth_append)
    next
      case False
      then have "h = length pth"
        using h by simp
      then show ?thesis
        using Qn dl sel by (simp add: nth_append)
    qed
  next
    fix h assume h: "h < length (pth @ [Tn]) - 1"
    then have "h < length pth"
      by simp
    then show "l \<le> tz ((pth @ [Tn]) ! h)"
    proof (cases "h < length pth - 1")
      case True
      then show ?thesis
        using ph(2) \<open>h < length pth\<close> by (simp add: nth_append)
    next
      case False
      then have "h = length pth - 1"
        using \<open>h < length pth\<close> by simp
      then show ?thesis
        using lzn \<open>h < length pth\<close> by (simp add: nth_append)
    qed
  qed
  show "closed_ok (pth @ [Tn]) (insert Tn TBL) m"
    using co unfolding closed_ok_def by auto
qed

subsection \<open>Backing up to the tables of the next code\<close>

theorem backup_safe:
  assumes po: "spath_ok pth TBL m" and co: "closed_ok pth TBL m" and la: "slast pth m" and m: "m < hb_c_sum"
    and k: "1 \<le> k" "k \<le> length pth"
    and keep: "\<And>h. h < k \<Longrightarrow> Suc m < hb_c_sum \<Longrightarrow> inQ (h * l) (tq (pth ! h)) (Suc m)"
    and drop: "\<And>h. k \<le> h \<Longrightarrow> h < length pth \<Longrightarrow> \<not> inQ (h * l) (tq (pth ! h)) (Suc m)"
  shows "spath_ok (take k pth) TBL (Suc m)" "closed_ok (take k pth) TBL (Suc m)" "slast (take k pth) (Suc m)"
proof -
  have p: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * l \<and> inQ (h * l) (tq (pth ! h)) m"
    "\<And>h. h < length pth - 1 \<Longrightarrow> l \<le> tz (pth ! h)"
    using po m by (simp_all add: spath_ok_def)
  show "spath_ok (take k pth) TBL (Suc m)"
    unfolding spath_ok_def using k p keep by auto
  show "closed_ok (take k pth) TBL (Suc m)"
    unfolding closed_ok_def
  proof (intro ballI impI allI)
    fix T m' assume T: "T \<in> TBL" "T \<notin> set (take k pth)" and m': "Suc m \<le> m'"
    show "\<not> inQ (td T) (tq T) m'"
    proof (cases "T \<in> set pth")
      case False
      then show ?thesis
        using co T m' unfolding closed_ok_def by simp
    next
      case True
      then obtain h where h: "h < length pth" "T = pth ! h"
        by (auto simp: in_set_conv_nth)
      have "\<not> h < k"
        using T(2) h k by (metis in_set_conv_nth length_take min.absorb2 nth_take)
      then have nd: "\<not> inQ (h * l) (tq T) (Suc m)"
        using drop h by simp
      have im: "inQ (h * l) (tq T) m" and dT: "td T = h * l"
        using p(1)[OF h(1)] h(2) by simp_all
      show ?thesis
      proof
        assume "inQ (td T) (tq T) m'"
        then have "inQ (h * l) (tq T) (Suc m)"
          using inQ_between[OF im _ _ m'] dT by simp
        then show False
          using nd by simp
      qed
    qed
  qed
  show "slast (take k pth) (Suc m)"
  proof (cases "k = length pth")
    case True
    then show ?thesis
      using la unfolding slast_def by auto
  next
    case False
    then have "k - 1 < length pth - 1"
      using k by simp
    then have "l \<le> tz (pth ! (k - 1))"
      by (rule p(2))
    moreover have "last (take k pth) = pth ! (k - 1)"
      using k by (subst last_conv_nth) (auto simp: min_def)
    ultimately show ?thesis
      by (simp add: slast_def)
  qed
qed

subsection \<open>The root table\<close>

theorem root_safe:
  assumes M0: "0 < hb_c_sum" and u: "2 \<le> u" and lG: "l \<le> G"
  defines "T0 \<equiv> (u, 0, 0, l)"
  shows "paths_ok {T0} 0" "inhabited {T0}" "disjoint {T0}" "region {T0} (u + 2 ^ l - 1)"
    "spath_ok [T0] {T0} 0" "closed_ok [T0] {T0} 0" "slast [T0] 0" "sbounded {T0}"
proof -
  have sel: "tu T0 = u" "td T0 = 0" "tq T0 = 0" "tz T0 = l"
    by (simp_all add: T0_def)
  show "paths_ok {T0} 0"
    by (simp add: paths_ok_def)
  show "inhabited {T0}"
    using sel inQ_0[OF M0] M0 by (auto simp: inhabited_def)
  show "disjoint {T0}"
    by (simp add: disjoint_def)
  show "region {T0} (u + 2 ^ l - 1)"
    using sel u by (simp add: region_def)
  show "spath_ok [T0] {T0} 0"
    using sel inQ_0 by (simp add: spath_ok_def)
  show "closed_ok [T0] {T0} 0"
    by (simp add: closed_ok_def)
  show "slast [T0] 0"
    using sel by (simp add: slast_def)
  show "sbounded {T0}"
    using sel l_pos lG by (simp add: sbounded_def)
qed

subsection \<open>After entering a code\<close>

lemma paths_ok_step:
  assumes pa: "paths_ok TBL m" and po: "spath_ok pth TBL m" and m: "m < hb_c_sum"
    and k: "hb_k m \<le> (length pth - 1) * l + l"
  shows "paths_ok TBL (Suc m)"
  unfolding paths_ok_def
proof (intro allI impI)
  fix m' h assume m': "m' < Suc m" and h: "0 < h * l \<and> h * l < hb_k m'"
  show "\<exists>T\<in>TBL. td T = h * l \<and> inQ (h * l) (tq T) m'"
  proof (cases "m' < m")
    case True
    then show ?thesis
      using pa h unfolding paths_ok_def by blast
  next
    case False
    then have mm: "m' = m"
      using m' by simp
    have pne: "pth \<noteq> []"
      using po by (simp add: spath_ok_def)
    have "h * l < length pth * l"
      using h k mm pne by (cases "length pth") simp_all
    then have hl: "h < length pth"
      by simp
    then show ?thesis
      using po m mm unfolding spath_ok_def by blast
  qed
qed

end

end
