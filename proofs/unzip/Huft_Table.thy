theory Huft_Table
  imports Huft_Code Huft_Walk
begin

section \<open>The table invariant of \<open>huft_build\<close>\<close>

text \<open>
  A table is \<open>(u, d, qv, zb)\<close>: its entries are at \<open>u, \<dots>, u + 2 ^ zb - 1\<close>, it decodes the codes
  below the node \<open>qv\<close> at depth \<open>d\<close>, and it is indexed by the next \<open>zb\<close> bits. The stream bits
  that lead to entry \<open>j\<close> are \<open>addr T j\<close>.
\<close>

type_synonym tab = "nat \<times> nat \<times> nat \<times> nat"

fun tu :: "tab \<Rightarrow> nat" where "tu (u, d, qv, zb) = u"
fun td :: "tab \<Rightarrow> nat" where "td (u, d, qv, zb) = d"
fun tq :: "tab \<Rightarrow> nat" where "tq (u, d, qv, zb) = qv"
fun tz :: "tab \<Rightarrow> nat" where "tz (u, d, qv, zb) = zb"

definition addr :: "tab \<Rightarrow> nat \<Rightarrow> bool list" where
  "addr T j = msb_bits (td T) (tq T) @ lsb_bits (tz T) j"

lemma length_addr [simp]: "length (addr T j) = td T + tz T"
  by (simp add: addr_def)

lemma lsb_bits_bits_nat': "lsb_bits (length xs) (bits_nat xs) = xs"
proof (induction xs)
  case Nil
  show ?case by (simp add: lsb_bits_def)
next
  case (Cons b xs)
  then show ?case by (simp add: lsb_bits_Suc)
qed

lemma lsb_bits_sbits: "lsb_bits n (sbits S i n) = map S [i..<i + n]"
  using lsb_bits_bits_nat'[of "map S [i..<i + n]"] by (simp add: sbits_def)

locale huft_tables = code_seq +
  fixes l :: nat and V :: "nat \<Rightarrow> nat \<times> nat"
  assumes fits: "fits" and l_pos: "1 \<le> l" and l16: "l \<le> 16"
begin

subsection \<open>Obligations of the table entries\<close>

text \<open>
  A finished code \<open>m\<close> that is a prefix of the entry's bits is decoded there.  Gzip leaves the
  fields that are never read uninitialised: \<open>t\<close> of a leaf, and \<open>n\<close> of an invalid code (\<open>e = 99\<close>).
\<close>

definition leaf_ok :: "(nat \<Rightarrow> ent option) \<Rightarrow> tab \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "leaf_ok pl T j m \<longleftrightarrow> (prefix (cv_bits m) (addr T j) \<and> td T < hb_k m \<longrightarrow>
     (\<exists>n t. pl (tu T + j) = Some (fst (V m), hb_k m - td T, n, t) \<and> (fst (V m) \<le> 16 \<longrightarrow> n = snd (V m))))"

text \<open>A table \<open>T'\<close> one level below whose node is the entry's bits is pointed to.\<close>

definition ptr_ok :: "(nat \<Rightarrow> ent option) \<Rightarrow> tab \<Rightarrow> nat \<Rightarrow> tab \<Rightarrow> bool" where
  "ptr_ok pl T j T' \<longleftrightarrow> (td T' = td T + l \<and> tz T = l \<and> msb_bits (td T') (tq T') = addr T j \<longrightarrow>
     (\<exists>n. pl (tu T + j) = Some (16 + tz T', l, n, tu T')))"

definition tabs_ok :: "(nat \<Rightarrow> ent option) \<Rightarrow> tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "tabs_ok pl TBL m \<longleftrightarrow> (\<forall>T\<in>TBL. \<forall>j < 2 ^ tz T.
     (\<forall>m' < m. leaf_ok pl T j m') \<and> (\<forall>T'\<in>TBL. ptr_ok pl T j T'))"

text \<open>Shape of the tables: depths are multiples of \<open>l\<close>, sizes are \<open>1..16\<close> bits, a table is
  only smaller than \<open>l\<close> bits if its subtree has no longer codes, and a table's size exceeds
  the remaining length of each of its codes by at most 8 (this bounds the lookahead).\<close>

definition shape_ok :: "tab set \<Rightarrow> bool" where
  "shape_ok TBL \<longleftrightarrow> (\<forall>T\<in>TBL. l dvd td T \<and> 1 \<le> tz T \<and> tz T \<le> 16 \<and>
     (\<forall>m. inQ (td T) (tq T) m \<longrightarrow> hb_k m \<le> td T + tz T \<or> tz T = l) \<and>
     (\<forall>m. inQ (td T) (tq T) m \<longrightarrow> tz T \<le> hb_k m - td T + 8))"

text \<open>Every finished code has the tables of all levels above it.\<close>

definition paths_ok :: "tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "paths_ok TBL m \<longleftrightarrow> (\<forall>m' < m. \<forall>h. 0 < h * l \<and> h * l < hb_k m' \<longrightarrow>
     (\<exists>T\<in>TBL. td T = h * l \<and> inQ (h * l) (tq T) m'))"

subsection \<open>Decoding with correct tables\<close>

lemma inQ_0:
  assumes "m < hb_c_sum"
  shows "inQ 0 0 m"
proof -
  have "cv_pos (Suc m) \<le> 2 ^ G"
    using fits cv_pos_mono[of "Suc m" hb_c_sum] assms by (simp add: fits_def)
  then have "cv_pos m < 2 ^ G"
  proof -
    have "0 < (2::nat) ^ (G - hb_k m)"
      by simp
    then show ?thesis
      using cv_pos_Suc[of m] \<open>cv_pos (Suc m) \<le> 2 ^ G\<close> by linarith
  qed
  then show ?thesis
    using assms hb_k_bounds[OF assms] by (simp add: inQ_def)
qed

text \<open>The bits of code \<open>m\<close> after its first \<open>d\<close> bits, as seen in the stream.\<close>

lemma addr_match:
  assumes T: "inQ (td T) (tq T) m" and S: "\<forall>k < hb_k m. S (i + k) = cv_bits m ! k"
  shows "\<forall>k < min (hb_k m) (td T + tz T). addr T (sbits S (i + td T) (tz T)) ! k = cv_bits m ! k"
proof (intro allI impI)
  fix k assume k: "k < min (hb_k m) (td T + tz T)"
  have pre: "take (td T) (cv_bits m) = msb_bits (td T) (tq T)"
    by (rule inQ_prefix[OF T])
  have dk: "td T < hb_k m"
    using T by (simp add: inQ_def)
  show "addr T (sbits S (i + td T) (tz T)) ! k = cv_bits m ! k"
  proof (cases "k < td T")
    case True
    then have "addr T (sbits S (i + td T) (tz T)) ! k = msb_bits (td T) (tq T) ! k"
      by (simp add: addr_def nth_append)
    also have "\<dots> = take (td T) (cv_bits m) ! k"
      by (simp only: pre)
    also have "\<dots> = cv_bits m ! k"
      using True by simp
    finally show ?thesis .
  next
    case False
    have kk: "k - td T < tz T"
      using k False by arith
    then have "addr T (sbits S (i + td T) (tz T)) ! k = S (i + td T + (k - td T))"
      using False by (simp add: addr_def nth_append lsb_bits_sbits)
    also have "\<dots> = cv_bits m ! k"
      using S k False by simp
    finally show ?thesis .
  qed
qed

lemma prefix_by_nth:
  assumes "length xs \<le> length ys" "\<forall>k < length xs. ys ! k = xs ! k"
  shows "prefix xs ys"
proof -
  have "take (length xs) ys = xs"
    using assms by (intro nth_equalityI) simp_all
  then show ?thesis
    by (metis prefix_def append_take_drop_id)
qed

theorem tables_decode:
  assumes ok: "tabs_ok pl TBL hb_c_sum" and sh: "shape_ok TBL" and pa: "paths_ok TBL hb_c_sum"
    and S: "\<forall>k < hb_k m. S (i + k) = cv_bits m ! k" and e: "fst (V m) \<le> 16"
  shows "T \<in> TBL \<Longrightarrow> inQ (td T) (tq T) m \<Longrightarrow> hb_k m - td T < f \<Longrightarrow>
    \<exists>idx b t. walk f pl (tu T) (tz T) S (i + td T) = Some (idx, i + hb_k m) \<and>
      pl idx = Some (fst (V m), b, snd (V m), t) \<and> (\<exists>T'\<in>TBL. tu T' \<le> idx)"
proof (induction f arbitrary: T)
  case 0
  then show ?case by simp
next
  case (Suc f)
  note T = Suc.prems(1) and Q = Suc.prems(2) and fT = Suc.prems(3)
  obtain u d qv zb where Tq: "T = (u, d, qv, zb)"
    by (cases T) auto
  have m: "m < hb_c_sum" and dk: "d < hb_k m"
    using Q Tq by (simp_all add: inQ_def)
  have sh1: "l dvd d" "1 \<le> zb" "zb \<le> 16" "hb_k m \<le> d + zb \<or> zb = l" "zb \<le> hb_k m - d + 8"
    using sh T Q Tq unfolding shape_ok_def by fastforce+
  define j where "j = sbits S (i + d) zb"
  have jl: "j < 2 ^ zb"
    using bits_nat_less'[of "map S [i + d..<i + d + zb]"] by (simp add: j_def sbits_def)
  have am: "\<forall>k < min (hb_k m) (d + zb). addr T j ! k = cv_bits m ! k"
    using addr_match[of T m S i] Q S Tq by (simp add: j_def)
  have okT: "\<forall>m' < hb_c_sum. leaf_ok pl T j m'" "\<forall>T'\<in>TBL. ptr_ok pl T j T'"
    using ok T jl Tq unfolding tabs_ok_def by auto
  show ?case
  proof (cases "hb_k m \<le> d + zb")
    case True
    have "prefix (cv_bits m) (addr T j)"
      using am True Tq by (intro prefix_by_nth) simp_all
    then obtain t where Pe: "pl (u + j) = Some (fst (V m), hb_k m - d, snd (V m), t)"
      using okT(1) m dk Tq e unfolding leaf_ok_def by fastforce
    have "walk (Suc f) pl u zb S (i + d) = Some (u + j, i + hb_k m)"
      using Pe sh1 True dk e by (simp add: j_def)
    moreover have "\<exists>T'\<in>TBL. tu T' \<le> u + j"
      using T Tq by (intro bexI[of _ T]) simp_all
    ultimately show ?thesis
      using Pe Tq by (intro exI[of _ "u + j"] exI[of _ "hb_k m - d"] exI[of _ t]) simp
  next
    case False
    then have zl: "zb = l"
      using sh1 by simp
    obtain h where h: "d = h * l"
      using sh1(1) by (metis dvdE mult.commute)
    have "0 < Suc h * l \<and> Suc h * l < hb_k m"
      using False zl h l_pos by simp
    then obtain T' where T': "T' \<in> TBL" "td T' = d + l" "inQ (d + l) (tq T') m"
      using pa m h unfolding paths_ok_def by (metis add.commute mult_Suc)
    have "msb_bits (td T') (tq T') = take (d + l) (cv_bits m)"
      using inQ_prefix[OF T'(3)] T'(2) by simp
    also have "\<dots> = addr T j"
    proof (rule nth_equalityI)
      show "length (take (d + l) (cv_bits m)) = length (addr T j)"
        using False zl Tq by simp
      fix k assume "k < length (take (d + l) (cv_bits m))"
      then show "take (d + l) (cv_bits m) ! k = addr T j ! k"
        using am zl False Tq by simp
    qed
    finally have "msb_bits (td T') (tq T') = addr T j" .
    then obtain n where Pp: "pl (u + j) = Some (16 + tz T', l, n, tu T')"
      using okT(2) T' zl Tq unfolding ptr_ok_def by fastforce
    have z': "1 \<le> tz T'" "tz T' \<le> 16"
      using sh T' unfolding shape_ok_def by auto
    have IH: "\<exists>idx b t. walk f pl (tu T') (tz T') S (i + td T') = Some (idx, i + hb_k m) \<and>
        pl idx = Some (fst (V m), b, snd (V m), t) \<and> (\<exists>T'\<in>TBL. tu T' \<le> idx)"
    proof -
      have "hb_k m - td T' < f"
        using fT False l_pos T'(2) zl Tq by simp
      then show ?thesis
        using Suc.IH[OF T'(1) T'(3)[folded T'(2)]] by blast
    qed
    have "walk (Suc f) pl u zb S (i + d) = walk f pl (tu T') (tz T') S (i + td T')"
      using Pp z' zl sh1 T'(2) by (simp add: j_def add.assoc)
    then show ?thesis
      using IH Tq by simp
  qed
qed


subsection \<open>Invariants of the construction\<close>

definition inhabited :: "tab set \<Rightarrow> bool" where
  "inhabited TBL \<longleftrightarrow> (\<forall>T\<in>TBL. \<exists>m0 < hb_c_sum. inQ (td T) (tq T) m0)"

definition disjoint :: "tab set \<Rightarrow> bool" where
  "disjoint TBL \<longleftrightarrow> (\<forall>T\<in>TBL. \<forall>T'\<in>TBL. T \<noteq> T' \<longrightarrow>
     (\<forall>j < 2 ^ tz T. \<forall>j' < 2 ^ tz T'. tu T + j \<noteq> tu T' + j'))"

definition bounded :: "tab set \<Rightarrow> bool" where
  "bounded TBL \<longleftrightarrow> (\<forall>T\<in>TBL. tq T < 2 ^ td T \<and> tz T \<le> l)"

text \<open>The tables on the path to the current code \<open>m\<close>; the last one is the current table.\<close>

definition path_ok :: "tab list \<Rightarrow> tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "path_ok pth TBL m \<longleftrightarrow> pth \<noteq> [] \<and>
     (\<forall>h < length pth. pth ! h \<in> TBL \<and> td (pth ! h) = h * l \<and> (m < hb_c_sum \<longrightarrow> inQ (h * l) (tq (pth ! h)) m)) \<and>
     (\<forall>h < length pth - 1. tz (pth ! h) = l)"

text \<open>Tables off the path have no codes left.\<close>

definition closed_ok :: "tab list \<Rightarrow> tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "closed_ok pth TBL m \<longleftrightarrow> (\<forall>T\<in>TBL. T \<notin> set pth \<longrightarrow> (\<forall>m'. m \<le> m' \<longrightarrow> \<not> inQ (td T) (tq T) m'))"

lemma prefix_inQ:
  assumes "m0 < hb_c_sum" "d < hb_k m0" "qv < 2 ^ d" "prefix (msb_bits d qv) (cv_bits m0)"
  shows "inQ d qv m0"
proof -
  have "take d (cv_bits m0) = msb_bits d qv"
    using assms(4) by (metis length_msb_bits prefix_def append_eq_conv_conj)
  then have "msb_bits d (cv m0 div 2 ^ (hb_k m0 - d)) = msb_bits d qv"
    using take_cv_bits[of d m0] assms(2) by simp
  moreover have "cv m0 div 2 ^ (hb_k m0 - d) < 2 ^ d"
  proof -
    have "cv m0 < 2 ^ (hb_k m0 - d) * 2 ^ d"
      using cv_less[OF fits assms(1)] assms(2) by (simp flip: power_add)
    then show ?thesis
      by (simp add: div_less_iff_less_mult mult.commute)
  qed
  ultimately have "cv m0 div 2 ^ (hb_k m0 - d) = qv"
    using msb_bits_inj assms(3) by blast
  then show ?thesis
    using cv_pos_div[OF assms(1)] assms(1,2) by (simp add: inQ_def)
qed

lemma cv_bits_same:
  assumes "prefix (cv_bits a) X" "prefix (cv_bits b) X" "a < hb_c_sum" "b < hb_c_sum"
  shows "a = b"
proof (rule ccontr)
  assume "a \<noteq> b"
  have "prefix (cv_bits a) (cv_bits b) \<or> prefix (cv_bits b) (cv_bits a)"
    using assms(1,2) prefix_same_cases by blast
  then show False
    using cv_bits_prefix_free[OF fits assms(3,4)] cv_bits_prefix_free[OF fits assms(4,3)] \<open>a \<noteq> b\<close> by auto
qed

lemma addr_prefix_inQ:
  assumes "bounded TBL" "T \<in> TBL" "m0 < hb_c_sum" "td T < hb_k m0"
    and "prefix (cv_bits m0) (addr T j) \<or> prefix (addr T j) (cv_bits m0)"
  shows "inQ (td T) (tq T) m0"
proof (rule prefix_inQ[OF assms(3,4)])
  show "tq T < 2 ^ td T"
    using assms(1,2) by (simp add: bounded_def)
  have p: "prefix (msb_bits (td T) (tq T)) (addr T j)"
    by (simp add: addr_def)
  from assms(5) show "prefix (msb_bits (td T) (tq T)) (cv_bits m0)"
  proof
    assume "prefix (cv_bits m0) (addr T j)"
    then have "prefix (msb_bits (td T) (tq T)) (cv_bits m0) \<or> prefix (cv_bits m0) (msb_bits (td T) (tq T))"
      using p prefix_same_cases by blast
    then show ?thesis
      using assms(4) prefix_length_le by fastforce
  next
    assume "prefix (addr T j) (cv_bits m0)"
    then show ?thesis
      using p prefix_order.order_trans by blast
  qed
qed

subsection \<open>Entering a code into the current table\<close>

text \<open>Entering code \<open>m\<close> as the entry \<open>r\<close> into the table \<open>T\<close>.\<close>

definition fill :: "(nat \<Rightarrow> ent option) \<Rightarrow> tab \<Rightarrow> nat \<Rightarrow> ent \<Rightarrow> nat \<Rightarrow> ent option" where
  "fill pl T m r x = (if \<exists>j < 2 ^ tz T. x = tu T + j \<and> prefix (cv_bits m) (addr T j)
     then Some r else pl x)"

definition ent_ok :: "tab \<Rightarrow> nat \<Rightarrow> ent \<Rightarrow> bool" where
  "ent_ok T m r \<longleftrightarrow> (\<exists>n t. r = (fst (V m), hb_k m - td T, n, t) \<and> (fst (V m) \<le> 16 \<longrightarrow> n = snd (V m)))"

lemma fill_ok:
  assumes ok: "tabs_ok pl TBL m" and sh: "shape_ok TBL" and pa: "paths_ok TBL m"
    and inh: "inhabited TBL" and dj: "disjoint TBL" and bd: "bounded TBL"
    and po: "path_ok pth TBL m" and co: "closed_ok pth TBL m" and m: "m < hb_c_sum"
    and cov: "hb_k m \<le> td (last pth) + tz (last pth)" and r: "ent_ok (last pth) m r"
  shows "tabs_ok (fill pl (last pth) m r) TBL (Suc m)" "paths_ok TBL (Suc m)"
proof -
  let ?Th = "last pth" and ?pl' = "fill pl (last pth) m r"
  have pne: "pth \<noteq> []"
    using po by (simp add: path_ok_def)
  have Th: "?Th \<in> TBL" "td ?Th = (length pth - 1) * l"
    using po pne by (simp_all add: path_ok_def last_conv_nth)
  have ptab: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * l \<and> inQ (h * l) (tq (pth ! h)) m"
    using po m by (simp add: path_ok_def)
  have pl_full: "\<And>h. h < length pth - 1 \<Longrightarrow> tz (pth ! h) = l"
    using po by (simp add: path_ok_def)
  text \<open>Only the current table can hold code \<open>m\<close>.\<close>
  have only: "T = ?Th" if T: "T \<in> TBL" "td T < hb_k m" "hb_k m \<le> td T + tz T"
      and Q: "inQ (td T) (tq T) m" for T
  proof -
    have "T \<in> set pth"
      using co T Q unfolding closed_ok_def by blast
    then obtain h where h: "h < length pth" "T = pth ! h"
      by (auto simp: in_set_conv_nth)
    show ?thesis
    proof (rule ccontr)
      assume "T \<noteq> ?Th"
      then have hl: "h < length pth - 1"
        using h pne by (metis One_nat_def Suc_pred last_conv_nth length_greater_0_conv less_SucE)
      have "td T + tz T \<le> td ?Th"
      proof -
        have "td T + tz T = Suc h * l"
          using ptab[OF h(1)] pl_full[OF hl] h by simp
        also have "\<dots> \<le> (length pth - 1) * l"
          using hl by (intro mult_le_mono1) simp
        finally show ?thesis
          using Th by simp
      qed
      moreover have "td ?Th < hb_k m"
        using ptab[of "length pth - 1"] pne Th by (simp add: last_conv_nth inQ_def)
      ultimately show False
        using T by simp
    qed
  qed
  have Thin: "inQ (td ?Th) (tq ?Th) m"
    using ptab[of "length pth - 1"] pne by (simp add: last_conv_nth)
  text \<open>Cells written by \<open>fill\<close>.\<close>
  have written: "T = ?Th \<and> prefix (cv_bits m) (addr T j)"
    if T: "T \<in> TBL" "j < 2 ^ tz T" and w: "\<exists>j' < 2 ^ tz ?Th. tu T + j = tu ?Th + j' \<and> prefix (cv_bits m) (addr ?Th j')" for T and j :: nat
  proof -
    obtain j' where j': "j' < 2 ^ tz ?Th" "tu T + j = tu ?Th + j'" "prefix (cv_bits m) (addr ?Th j')"
      using w by blast
    have "T = ?Th"
      using dj T Th(1) j' unfolding disjoint_def by blast
    then show ?thesis
      using j' by simp
  qed
  show "tabs_ok ?pl' TBL (Suc m)"
    unfolding tabs_ok_def
  proof (intro ballI allI impI)
    fix T and j :: nat assume T: "T \<in> TBL" and j: "j < 2 ^ tz T"
    have old: "\<forall>m' < m. leaf_ok pl T j m'" "\<forall>T'\<in>TBL. ptr_ok pl T j T'"
      using ok T j unfolding tabs_ok_def by auto
    have A: "\<forall>m' < Suc m. leaf_ok ?pl' T j m'"
    proof (intro allI impI)
      fix m' assume m': "m' < Suc m"
      show "leaf_ok ?pl' T j m'"
      proof (cases "m' = m")
        case True
        show ?thesis
          unfolding leaf_ok_def
        proof
          assume a: "prefix (cv_bits m') (addr T j) \<and> td T < hb_k m'"
          have "hb_k m \<le> td T + tz T"
            using a True prefix_length_le by fastforce
          moreover have "inQ (td T) (tq T) m"
            using addr_prefix_inQ[OF bd T m, of j] a True by simp
          ultimately have "T = ?Th"
            using only T a True by simp
          then show "\<exists>n t. ?pl' (tu T + j) = Some (fst (V m'), hb_k m' - td T, n, t) \<and> (fst (V m') \<le> 16 \<longrightarrow> n = snd (V m'))"
            using a j True r by (auto simp: fill_def ent_ok_def)
        qed
      next
        case False
        then have m'm: "m' < m"
          using m' by simp
        show ?thesis
          unfolding leaf_ok_def
        proof
          assume a: "prefix (cv_bits m') (addr T j) \<and> td T < hb_k m'"
          have "\<not> (\<exists>j' < 2 ^ tz ?Th. tu T + j = tu ?Th + j' \<and> prefix (cv_bits m) (addr ?Th j'))"
          proof
            assume "\<exists>j' < 2 ^ tz ?Th. tu T + j = tu ?Th + j' \<and> prefix (cv_bits m) (addr ?Th j')"
            then have "T = ?Th" "prefix (cv_bits m) (addr T j)"
              using written[OF T j] by simp_all
            then have "m' = m"
              using cv_bits_same[of m' "addr T j" m] a m m'm by simp
            then show False
              using m'm by simp
          qed
          then have "?pl' (tu T + j) = pl (tu T + j)"
            unfolding fill_def by (rule if_not_P)
          then show "\<exists>n t. ?pl' (tu T + j) = Some (fst (V m'), hb_k m' - td T, n, t) \<and> (fst (V m') \<le> 16 \<longrightarrow> n = snd (V m'))"
            using old(1) m'm a unfolding leaf_ok_def by simp
        qed
      qed
    qed
    have B: "\<forall>T'\<in>TBL. ptr_ok ?pl' T j T'"
    proof
      fix T' assume T': "T' \<in> TBL"
      show "ptr_ok ?pl' T j T'"
        unfolding ptr_ok_def
      proof
        assume a: "td T' = td T + l \<and> tz T = l \<and> msb_bits (td T') (tq T') = addr T j"
        have "\<not> (\<exists>j' < 2 ^ tz ?Th. tu T + j = tu ?Th + j' \<and> prefix (cv_bits m) (addr ?Th j'))"
        proof
          assume "\<exists>j' < 2 ^ tz ?Th. tu T + j = tu ?Th + j' \<and> prefix (cv_bits m) (addr ?Th j')"
          then have pw: "prefix (cv_bits m) (addr T j)"
            using written[OF T j] by simp
          obtain m0 where m0: "m0 < hb_c_sum" "inQ (td T') (tq T') m0"
            using inh T' unfolding inhabited_def by blast
          have "prefix (msb_bits (td T') (tq T')) (cv_bits m0)"
            using inQ_prefix[OF m0(2)] m0(2) by (metis inQ_def prefix_def append_take_drop_id)
          then have "prefix (cv_bits m) (cv_bits m0)"
            using pw a by (metis prefix_order.order_trans)
          moreover have "m \<noteq> m0"
            using m0(2) pw a prefix_length_le by (fastforce simp: inQ_def)
          ultimately show False
            using cv_bits_prefix_free[OF fits m m0(1)] by simp
        qed
        then have "?pl' (tu T + j) = pl (tu T + j)"
          unfolding fill_def by (rule if_not_P)
        moreover have "ptr_ok pl T j T'"
          using old(2) T' by blast
        then obtain n where "pl (tu T + j) = Some (16 + tz T', l, n, tu T')"
          using a unfolding ptr_ok_def by blast
        ultimately show "\<exists>n. ?pl' (tu T + j) = Some (16 + tz T', l, n, tu T')"
          by simp
      qed
    qed
    show "(\<forall>m' < Suc m. leaf_ok ?pl' T j m') \<and> (\<forall>T'\<in>TBL. ptr_ok ?pl' T j T')"
      using A B by simp
  qed
  show "paths_ok TBL (Suc m)"
    unfolding paths_ok_def
  proof (intro allI impI)
    fix m' h assume m': "m' < Suc m" and h: "0 < h * l \<and> h * l < hb_k m'"
    show "\<exists>T\<in>TBL. td T = h * l \<and> inQ (h * l) (tq T) m'"
    proof (cases "m' = m")
      case False
      then show ?thesis
        using pa m' h unfolding paths_ok_def by simp
    next
      case True
      have "tz ?Th \<le> l"
        using bd Th(1) by (simp add: bounded_def)
      then have "h * l < (length pth - 1) * l + l"
        using h cov Th True by simp
      moreover have "(length pth - 1) * l + l = length pth * l"
        using pne by (cases "length pth") simp_all
      ultimately have "h * l < length pth * l"
        by simp
      then have "h < length pth"
        by (simp add: mult_less_cancel2)
      then show ?thesis
        using ptab True by blast
    qed
  qed
qed


subsection \<open>Creating a table\<close>

definition region :: "tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "region TBL used \<longleftrightarrow> (\<forall>T\<in>TBL. 2 \<le> tu T \<and> tu T + 2 ^ tz T \<le> Suc used)"

lemma inQ_take:
  assumes "inQ d2 q2 m0" "d1 \<le> d2" "take d1 (msb_bits d2 q2) = msb_bits d1 q1" "q1 < 2 ^ d1"
  shows "inQ d1 q1 m0"
proof -
  have m0: "m0 < hb_c_sum" "d2 < hb_k m0"
    using assms(1) by (simp_all add: inQ_def)
  have "take d1 (cv_bits m0) = take d1 (take d2 (cv_bits m0))"
    using assms(2) by (simp add: min_def)
  also have "\<dots> = msb_bits d1 q1"
    using inQ_prefix[OF assms(1)] assms(3) by simp
  finally have "prefix (msb_bits d1 q1) (cv_bits m0)"
    by (metis prefix_def append_take_drop_id)
  then show ?thesis
    using prefix_inQ[OF m0(1) _ assms(4)] m0(2) assms(2) by simp
qed

lemma inQ_q_unique: "inQ d q m \<Longrightarrow> inQ d q' m \<Longrightarrow> q = q'"
  by (simp add: inQ_def)

lemma inQ_q_less:
  assumes "inQ d q m"
  shows "q < 2 ^ d"
proof -
  have m: "m < hb_c_sum" "d < hb_k m"
    using assms by (simp_all add: inQ_def)
  have "cv_pos (Suc m) \<le> 2 ^ G"
    using fits cv_pos_mono[of "Suc m" hb_c_sum] m by (simp add: fits_def)
  moreover have "0 < (2::nat) ^ (G - hb_k m)"
    by simp
  ultimately have "cv_pos m < 2 ^ G"
    using cv_pos_Suc[of m] by linarith
  moreover have "(2::nat) ^ G = 2 ^ d * 2 ^ (G - d)"
    using m hb_k_bounds[OF m(1)] by (simp flip: power_add)
  ultimately have "cv_pos m < 2 ^ d * 2 ^ (G - d)"
    by simp
  then have "cv_pos m div 2 ^ (G - d) < 2 ^ d"
    by (subst div_less_iff_less_mult) simp_all
  then show ?thesis
    using assms by (simp add: inQ_def)
qed

text \<open>Tables holding the current code are on the path.\<close>

lemma on_path:
  assumes po: "path_ok pth TBL m" and co: "closed_ok pth TBL m" and m: "m < hb_c_sum"
    and T: "T \<in> TBL" "inQ (td T) (tq T) m"
  shows "\<exists>h < length pth. T = pth ! h \<and> td T = h * l"
proof -
  have "T \<in> set pth"
    using co T unfolding closed_ok_def by blast
  then obtain h where "h < length pth" "T = pth ! h"
    by (auto simp: in_set_conv_nth)
  then show ?thesis
    using po by (auto simp: path_ok_def)
qed

lemma td_last:
  assumes "path_ok pth TBL m"
  shows "td (last pth) = (length pth - 1) * l" "last pth \<in> TBL"
  using assms by (simp_all add: path_ok_def last_conv_nth)

text \<open>No code before \<open>m\<close> lies below a node that \<open>m\<close> reaches first.\<close>

lemma fresh_node:
  assumes pa: "paths_ok TBL m" and po: "path_ok pth TBL m" and co: "closed_ok pth TBL m"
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
    using on_path[OF po co m T(1)] by blast
  then have "h' * l \<le> (length pth - 1) * l"
    by (intro mult_le_mono1) simp
  then have "td T \<le> td (last pth)"
    using td_last[OF po] h' by simp
  then show False
    using T(2) d(1) by simp
qed

lemma newtab_ok:
  assumes ok: "tabs_ok pl TBL m" and sh: "shape_ok TBL" and pa: "paths_ok TBL m"
    and inh: "inhabited TBL" and dj: "disjoint TBL" and bd: "bounded TBL" and rg: "region TBL used"
    and po: "path_ok pth TBL m" and co: "closed_ok pth TBL m" and m: "m < hb_c_sum"
    and deep: "td (last pth) + tz (last pth) < hb_k m" and nj: "hb_k m \<le> td (last pth) + 2 * l"
    and d': "d' = td (last pth) + l" and q': "q' = cv_pos m div 2 ^ (G - d')"
    and z': "z' = min (G - d') l" and a: "a + 1 = hb_x (hb_k m) - m"
    and zb: "zb = tsize hb_c d' z' (hb_k m) a"
    and jp: "jp < 2 ^ l" "addr (last pth) jp = take d' (cv_bits m)"
    and pl1: "\<And>T j. T \<in> TBL \<Longrightarrow> j < 2 ^ tz T \<Longrightarrow> tu T + j \<noteq> tu (last pth) + jp \<Longrightarrow> pl' (tu T + j) = pl (tu T + j)"
    and pl2: "pl' (tu (last pth) + jp) = Some (16 + zb, l, n, used + 2)" and G16: "G \<le> 16"
  defines "Tn \<equiv> (used + 2, d', q', zb)"
  shows "tabs_ok pl' (insert Tn TBL) m" "shape_ok (insert Tn TBL)" "paths_ok (insert Tn TBL) m"
    "inhabited (insert Tn TBL)" "disjoint (insert Tn TBL)" "bounded (insert Tn TBL)"
    "region (insert Tn TBL) (used + 1 + 2 ^ zb)" "path_ok (pth @ [Tn]) (insert Tn TBL) m"
    "closed_ok (pth @ [Tn]) (insert Tn TBL) m" "hb_k m \<le> d' + zb"
proof -
  let ?L = "last pth"
  have pne: "pth \<noteq> []"
    using po by (simp add: path_ok_def)
  have L: "?L \<in> TBL" "td ?L = (length pth - 1) * l"
    using td_last[OF po] by simp_all
  have Lin: "inQ (td ?L) (tq ?L) m"
    using po m pne by (simp add: path_ok_def last_conv_nth)
  have tzL: "tz ?L = l"
    using sh L(1) Lin deep unfolding shape_ok_def by fastforce
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp
  have dK: "d' < hb_k m"
    using deep tzL d' by simp
  have Qn: "inQ d' q' m"
    using m dK q' by (simp add: inQ_def)
  have qless: "q' < 2 ^ d'"
    by (rule inQ_q_less[OF Qn])
  have ldvd: "l dvd d'"
    using L(2) d' by simp
  text \<open>No finished code lies below the new node.\<close>
  have nofin: "\<not> inQ d' q' m0" if "m0 < m" for m0
  proof
    assume "inQ d' q' m0"
    then show False
      using fresh_node[OF pa po co m _ ldvd dK that] d' q' l_pos by simp
  qed
  have first: "cv_pos m = q' * 2 ^ (G - d')"
    by (rule inQ_first[OF fits Qn]) (use nofin in blast)
  have njz: "hb_k m \<le> d' + z'"
    using nj d' z' km by simp
  have zfill: "zb = z' \<or> (\<forall>m'. inQ d' q' m' \<longrightarrow> hb_k m' \<le> d' + zb)"
  proof -
    have "d' + z' \<le> G"
      using z' dK km by simp
    then show ?thesis
      using tsize_fills[OF fits Qn first a _ njz] zb by simp
  qed
  have zb_b: "hb_k m - d' \<le> zb" "zb \<le> max z' (hb_k m - d')"
    using tsize_bounds[of "hb_k m" d' hb_c z' a] zb by simp_all
  have "hb_k m - d' \<le> z'"
    using njz by simp
  then have zb_bounds: "hb_k m - d' \<le> zb" "zb \<le> l"
    using zb_b z' by simp_all
  show "hb_k m \<le> d' + zb"
    using zb_bounds dK by simp
  have zb1: "1 \<le> zb" "zb \<le> 16"
    using zb_bounds dK l16 by simp_all
  text \<open>The tables below the new node are off the path, so no code reaches them any more.\<close>
  have below: "False" if T: "T \<in> TBL" "d' \<le> td T" "inQ (td T) (tq T) m0"
      "take d' (msb_bits (td T) (tq T)) = msb_bits d' q'" for T m0
  proof -
    have T0: "inQ d' q' m0"
      using inQ_take[OF T(3) T(2) T(4) qless] .
    have "T \<notin> set pth"
    proof
      assume "T \<in> set pth"
      then obtain h where h: "h < length pth" "T = pth ! h"
        by (auto simp: in_set_conv_nth)
      then have "td T = h * l"
        using po by (simp add: path_ok_def)
      moreover have "h * l \<le> (length pth - 1) * l"
        using h(1) by (intro mult_le_mono1) simp
      ultimately have "td T \<le> td ?L"
        using L(2) by simp
      then show False
        using T(2) d' l_pos L by simp
    qed
    then have "m0 < m"
      using co T(1,3) unfolding closed_ok_def by (meson not_le)
    then show False
      using nofin T0 by simp
  qed
  let ?TB = "insert Tn TBL"
  have Tn_sel: "tu Tn = used + 2" "td Tn = d'" "tq Tn = q'" "tz Tn = zb"
    by (simp_all add: Tn_def)
  have Tn_new: "Tn \<notin> TBL"
    using rg Tn_sel unfolding region_def by fastforce
  have old_cells: "tu T + j \<le> used" if "T \<in> TBL" "j < 2 ^ tz T" for T and j :: nat
    using rg that unfolding region_def by fastforce
  text \<open>The pointer cell is only constrained by the new table.\<close>
  have ptr_cell: "T = ?L \<and> j = jp" if T: "T \<in> TBL" "j < 2 ^ tz T" "tu T + j = tu ?L + jp" for T and j :: nat
  proof -
    have "T = ?L"
      using dj T L(1) jp(1) tzL unfolding disjoint_def by fastforce
    then show ?thesis
      using T by simp
  qed
  show "tabs_ok pl' ?TB m"
    unfolding tabs_ok_def
  proof (intro ballI allI impI)
    fix T and j :: nat assume T: "T \<in> ?TB" and j: "j < 2 ^ tz T"
    show "(\<forall>m' < m. leaf_ok pl' T j m') \<and> (\<forall>T'\<in>?TB. ptr_ok pl' T j T')"
    proof (cases "T = Tn")
      case True
      have A: "\<forall>m' < m. leaf_ok pl' T j m'"
      proof (intro allI impI)
        fix m' assume m': "m' < m"
        show "leaf_ok pl' T j m'"
          unfolding leaf_ok_def
        proof
          assume p: "prefix (cv_bits m') (addr T j) \<and> td T < hb_k m'"
          have "inQ d' q' m'"
          proof -
            have "prefix (msb_bits d' q') (cv_bits m')"
            proof -
              have "prefix (msb_bits d' q') (addr T j)"
                using True Tn_sel by (simp add: addr_def)
              moreover have "length (msb_bits d' q') \<le> length (cv_bits m')"
                using p True Tn_sel by simp
              ultimately show ?thesis
                using p prefix_same_cases prefix_length_le
                by (metis prefix_length_prefix)
            qed
            then show ?thesis
              using prefix_inQ[OF _ _ qless] p True Tn_sel m' m by simp
          qed
          then show "\<exists>n t. pl' (tu T + j) = Some (fst (V m'), hb_k m' - td T, n, t) \<and> (fst (V m') \<le> 16 \<longrightarrow> n = snd (V m'))"
            using nofin m' by simp
        qed
      qed
      have B: "\<forall>T'\<in>?TB. ptr_ok pl' T j T'"
      proof
        fix T' assume T': "T' \<in> ?TB"
        show "ptr_ok pl' T j T'"
          unfolding ptr_ok_def
        proof
          assume c: "td T' = td T + l \<and> tz T = l \<and> msb_bits (td T') (tq T') = addr T j"
          have T'old: "T' \<in> TBL"
            using T' c True Tn_sel l_pos by auto
          obtain m0 where m0: "m0 < hb_c_sum" "inQ (td T') (tq T') m0"
            using inh T'old unfolding inhabited_def by blast
          from c have e: "msb_bits (td T') (tq T') = addr T j"
            by blast
          have "take d' (addr T j) = msb_bits d' q'"
            using True Tn_sel by (simp add: addr_def)
          then have "take d' (msb_bits (td T') (tq T')) = msb_bits d' q'"
            by (simp only: e)
          then show "\<exists>n. pl' (tu T + j) = Some (16 + tz T', l, n, tu T')"
            using below[OF T'old _ m0(2)] c True Tn_sel by simp
        qed
      qed
      show ?thesis
        using A B by simp
    next
      case False
      then have Told: "T \<in> TBL"
        using T by simp
      have cell: "tu T + j \<le> used"
        using old_cells[OF Told j] .
      have old: "\<forall>m' < m. leaf_ok pl T j m'" "\<forall>T'\<in>TBL. ptr_ok pl T j T'"
        using ok Told j unfolding tabs_ok_def by auto
      show ?thesis
      proof (cases "tu T + j = tu ?L + jp")
        case False
        then have eq: "pl' (tu T + j) = pl (tu T + j)"
          using pl1[OF Told j] by simp
        have A: "\<forall>m' < m. leaf_ok pl' T j m'"
          using old(1) eq unfolding leaf_ok_def by simp
        have B: "\<forall>T'\<in>?TB. ptr_ok pl' T j T'"
        proof
          fix T' assume T': "T' \<in> ?TB"
          show "ptr_ok pl' T j T'"
          proof (cases "T' = Tn")
            case True
            show ?thesis
              unfolding ptr_ok_def
            proof
              assume c: "td T' = td T + l \<and> tz T = l \<and> msb_bits (td T') (tq T') = addr T j"
              have "inQ (td T) (tq T) m"
              proof (rule inQ_take[OF _ _ _ ])
                show "inQ (td T') (tq T') m"
                  using True Tn_sel Qn by simp
                show "td T \<le> td T'"
                  using c by simp
                from c have e: "msb_bits (td T') (tq T') = addr T j"
                  by blast
                have "take (td T) (addr T j) = msb_bits (td T) (tq T)"
                  by (simp add: addr_def)
                then show "take (td T) (msb_bits (td T') (tq T')) = msb_bits (td T) (tq T)"
                  by (simp only: e)
                show "tq T < 2 ^ td T"
                  using bd Told by (simp add: bounded_def)
              qed
              then obtain h where h: "h < length pth" "T = pth ! h" "td T = h * l"
                using on_path[OF po co m Told] by blast
              have "td T = td ?L"
                using c True Tn_sel d' by simp
              then have "T = ?L"
                using h L pne l_pos by (simp add: last_conv_nth)
              moreover have "addr ?L j = addr ?L jp"
                using c True Tn_sel jp(2) d' \<open>T = ?L\<close> inQ_prefix[OF Qn] by simp
              then have "lsb_bits l j = lsb_bits l jp"
                using tzL by (simp add: addr_def)
              then have "j = jp"
                using j jp(1) tzL \<open>T = ?L\<close> bits_nat_lsb_bits by (metis mod_less)
              ultimately show "\<exists>n. pl' (tu T + j) = Some (16 + tz T', l, n, tu T')"
                using False by simp
            qed
          next
            case False
            then have "T' \<in> TBL"
              using T' by simp
            then have "ptr_ok pl T j T'"
              using old(2) by blast
            then show ?thesis
              using eq unfolding ptr_ok_def by simp
          qed
        qed
        show ?thesis
          using A B by simp
      next
        case True
        then have TL: "T = ?L" "j = jp"
          using ptr_cell[OF Told j] by simp_all
        have A: "\<forall>m' < m. leaf_ok pl' T j m'"
        proof (intro allI impI)
          fix m' assume m': "m' < m"
          show "leaf_ok pl' T j m'"
            unfolding leaf_ok_def
          proof
            assume p: "prefix (cv_bits m') (addr T j) \<and> td T < hb_k m'"
            then have "prefix (cv_bits m') (cv_bits m)"
              using TL jp(2) by (metis prefix_order.order_trans take_is_prefix)
            then show "\<exists>n t. pl' (tu T + j) = Some (fst (V m'), hb_k m' - td T, n, t) \<and> (fst (V m') \<le> 16 \<longrightarrow> n = snd (V m'))"
              using cv_bits_prefix_free[OF fits _ m] m' m by simp
          qed
        qed
        have B: "\<forall>T'\<in>?TB. ptr_ok pl' T j T'"
        proof
          fix T' assume T': "T' \<in> ?TB"
          show "ptr_ok pl' T j T'"
            unfolding ptr_ok_def
          proof
            assume c: "td T' = td T + l \<and> tz T = l \<and> msb_bits (td T') (tq T') = addr T j"
            show "\<exists>n. pl' (tu T + j) = Some (16 + tz T', l, n, tu T')"
            proof (cases "T' = Tn")
              case True
              then show ?thesis
                using pl2 TL Tn_sel by simp
            next
              case False
              then have T'old: "T' \<in> TBL"
                using T' by simp
              have "inQ (td T') (tq T') m"
              proof -
                from c have e: "msb_bits (td T') (tq T') = addr T j"
                  by blast
                then have "msb_bits (td T') (tq T') = take d' (cv_bits m)"
                  using TL jp(2) by (simp only:)
                then have "prefix (msb_bits (td T') (tq T')) (cv_bits m)"
                  by (metis prefix_def append_take_drop_id)
                moreover have "tq T' < 2 ^ td T'"
                  using bd T'old by (simp add: bounded_def)
                moreover have "td T' < hb_k m"
                  using c TL d' dK by simp
                ultimately show ?thesis
                  using prefix_inQ[OF m] by blast
              qed
              then obtain h where h: "h < length pth" "td T' = h * l"
                using on_path[OF po co m T'old] by blast
              have "h * l \<le> (length pth - 1) * l"
                using h(1) by (intro mult_le_mono1) simp
              then have "td T' \<le> td ?L"
                using L(2) h(2) by simp
              then show ?thesis
                using c TL l_pos by simp
            qed
          qed
        qed
        show ?thesis
          using A B by simp
      qed
    qed
  qed
  have Zn: "hb_k m' \<le> d' + zb \<or> zb = l" if "inQ d' q' m'" for m'
  proof (cases "zb = z'")
    case True
    have "hb_k m' \<le> G" "d' \<le> G"
      using that hb_k_bounds dK km by (auto simp: inQ_def)
    then show ?thesis
      using True z' by (cases "G - d' \<le> l") (simp_all add: min_def)
  next
    case False
    then show ?thesis
      using zfill that by simp
  qed
  have Zl: "zb \<le> hb_k m' - d' + 8" if "inQ d' q' m'" for m'
  proof -
    have dm: "d' < hb_k m'"
      using that by (simp add: inQ_def)
    have zG: "zb + d' \<le> G"
      using zb_b(2) z' km dK by simp
    have ld: "l \<le> d'"
      using d' by simp
    show ?thesis
      using dm zG ld zb_bounds(2) G16 by linarith
  qed
  show "shape_ok ?TB"
    unfolding shape_ok_def
  proof
    fix T assume "T \<in> ?TB"
    then show "l dvd td T \<and> 1 \<le> tz T \<and> tz T \<le> 16 \<and>
        (\<forall>m. inQ (td T) (tq T) m \<longrightarrow> hb_k m \<le> td T + tz T \<or> tz T = l) \<and>
        (\<forall>m. inQ (td T) (tq T) m \<longrightarrow> tz T \<le> hb_k m - td T + 8)"
    proof
      assume "T = Tn"
      then show ?thesis
        using zb1 ldvd Zn Zl Tn_sel by simp
    next
      assume "T \<in> TBL"
      then show ?thesis
        using sh unfolding shape_ok_def by blast
    qed
  qed
  show "paths_ok ?TB m"
    using pa unfolding paths_ok_def by blast
  show "inhabited ?TB"
    using inh Qn m Tn_sel unfolding inhabited_def by auto
  show "disjoint ?TB"
    unfolding disjoint_def
  proof (intro ballI allI impI)
    fix T T' and j j' :: nat assume T: "T \<in> ?TB" and T': "T' \<in> ?TB" and ne: "T \<noteq> T'"
      and j: "j < 2 ^ tz T" and j': "j' < 2 ^ tz T'"
    show "tu T + j \<noteq> tu T' + j'"
    proof (cases "T = Tn \<or> T' = Tn")
      case True
      then show ?thesis
        using ne T T' j j' old_cells Tn_sel by fastforce
    next
      case False
      then show ?thesis
        using dj T T' ne j j' unfolding disjoint_def by simp
    qed
  qed
  show "bounded ?TB"
    using bd qless zb_bounds Tn_sel unfolding bounded_def by auto
  show "region ?TB (used + 1 + 2 ^ zb)"
    using rg Tn_sel unfolding region_def by auto
  have P1: "(pth @ [Tn]) ! h \<in> ?TB \<and> td ((pth @ [Tn]) ! h) = h * l \<and>
        (m < hb_c_sum \<longrightarrow> inQ (h * l) (tq ((pth @ [Tn]) ! h)) m)" if h: "h < length (pth @ [Tn])" for h
  proof (cases "h < length pth")
    case True
    then show ?thesis
      using po by (simp add: path_ok_def nth_append)
  next
    case False
    then have "h = length pth"
      using h by simp
    then show ?thesis
      using Tn_sel Qn d' L(2) pne by (cases "length pth") (simp_all add: nth_append add.commute)
  qed
  have P2: "tz ((pth @ [Tn]) ! h) = l" if h: "h < length (pth @ [Tn]) - 1" for h
  proof (cases "h < length pth - 1")
    case True
    then have "h < length pth"
      by simp
    then show ?thesis
      using po True by (simp add: path_ok_def nth_append)
  next
    case False
    then have "h = length pth - 1"
      using h by simp
    then show ?thesis
      using tzL pne by (simp add: nth_append last_conv_nth)
  qed
  show "path_ok (pth @ [Tn]) ?TB m"
    unfolding path_ok_def using P1 P2 by blast
  show "closed_ok (pth @ [Tn]) ?TB m"
    using co unfolding closed_ok_def by auto
qed


subsection \<open>Backing up after a code\<close>

lemma backup_ok:
  assumes po: "path_ok pth TBL m" and co: "closed_ok pth TBL m" and m: "m < hb_c_sum"
    and k: "1 \<le> k" "k \<le> length pth"
    and keep: "\<And>h. h < k \<Longrightarrow> Suc m < hb_c_sum \<Longrightarrow> inQ (h * l) (tq (pth ! h)) (Suc m)"
    and drop: "\<And>h. k \<le> h \<Longrightarrow> h < length pth \<Longrightarrow> \<not> inQ (h * l) (tq (pth ! h)) (Suc m)"
  shows "path_ok (take k pth) TBL (Suc m)" "closed_ok (take k pth) TBL (Suc m)"
proof -
  have p: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * l \<and> inQ (h * l) (tq (pth ! h)) m"
    "\<And>h. h < length pth - 1 \<Longrightarrow> tz (pth ! h) = l"
    using po m by (simp_all add: path_ok_def)
  show "path_ok (take k pth) TBL (Suc m)"
    unfolding path_ok_def using k p keep by auto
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
qed

subsection \<open>The root table\<close>

lemma root_ok:
  assumes M0: "0 < hb_c_sum" and u: "2 \<le> u" and l8: "l \<le> hb_k 0 + 8"
  defines "T0 \<equiv> (u, 0, 0, l)"
  shows "tabs_ok pl {T0} 0" "shape_ok {T0}" "paths_ok {T0} 0" "inhabited {T0}" "disjoint {T0}"
    "bounded {T0}" "region {T0} (u + 2 ^ l - 1)" "path_ok [T0] {T0} 0" "closed_ok [T0] {T0} 0"
proof -
  have sel: "tu T0 = u" "td T0 = 0" "tq T0 = 0" "tz T0 = l"
    by (simp_all add: T0_def)
  show "tabs_ok pl {T0} 0"
    using sel l_pos by (simp add: tabs_ok_def ptr_ok_def)
  have "l \<le> hb_k m + 8" if "inQ 0 0 m" for m
  proof -
    have "m < hb_c_sum"
      using that by (simp add: inQ_def)
    then show ?thesis
      using l8 hb_k_mono[of 0 m] by simp
  qed
  then show "shape_ok {T0}"
    using sel l_pos l16 by (simp add: shape_ok_def)
  show "paths_ok {T0} 0"
    by (simp add: paths_ok_def)
  show "inhabited {T0}"
    using sel inQ_0[OF M0] M0 by (auto simp: inhabited_def)
  show "disjoint {T0}"
    by (simp add: disjoint_def)
  show "bounded {T0}"
    using sel by (simp add: bounded_def)
  show "region {T0} (u + 2 ^ l - 1)"
    using sel u by (simp add: region_def)
  show "path_ok [T0] {T0} 0"
    using sel inQ_0 by (simp add: path_ok_def)
  show "closed_ok [T0] {T0} 0"
    by (simp add: closed_ok_def)
qed

text \<open>The root table has exactly \<open>l\<close> bits when \<open>l\<close> lies between the shortest and the longest
  code length.\<close>

lemma root_size:
  assumes M0: "0 < hb_c_sum" and kl: "hb_k 0 \<le> l" and lG: "l \<le> G" and Gk: "\<exists>m < hb_c_sum. hb_k m = G"
    and a: "a + 1 = hb_x (hb_k 0)"
  shows "tsize hb_c 0 (min G l) (hb_k 0) a = l"
proof -
  have Q: "inQ 0 0 0"
    by (rule inQ_0[OF M0])
  have "tsize hb_c 0 (min (G - 0) l) (hb_k 0) a = min (G - 0) l \<or>
      (\<forall>m'. inQ 0 0 m' \<longrightarrow> hb_k m' \<le> 0 + tsize hb_c 0 (min (G - 0) l) (hb_k 0) a)"
    by (rule tsize_fills[OF fits Q]) (use a kl lG in simp_all)
  moreover have z: "min G l = l"
    using lG by simp
  ultimately have d: "tsize hb_c 0 l (hb_k 0) a = l \<or> (\<forall>m'. inQ 0 0 m' \<longrightarrow> hb_k m' \<le> tsize hb_c 0 l (hb_k 0) a)"
    by simp
  have le: "tsize hb_c 0 l (hb_k 0) a \<le> l"
    using tsize_bounds[of "hb_k 0" 0 hb_c l a] kl by simp
  obtain mg where mg: "mg < hb_c_sum" "hb_k mg = G"
    using Gk by blast
  show ?thesis
    using d
  proof
    assume "tsize hb_c 0 l (hb_k 0) a = l"
    then show ?thesis
      by (simp only: z)
  next
    assume "\<forall>m'. inQ 0 0 m' \<longrightarrow> hb_k m' \<le> tsize hb_c 0 l (hb_k 0) a"
    then have "hb_k mg \<le> tsize hb_c 0 l (hb_k 0) a"
      using inQ_0[OF mg(1)] by blast
    then have "G \<le> tsize hb_c 0 l (hb_k 0) a"
      using mg(2) by simp
    then have "tsize hb_c 0 l (hb_k 0) a = l"
      using le lG by linarith
    then show ?thesis
      by (simp only: z)
  qed
qed

subsection \<open>Tables never skip a level\<close>

lemma nojump:
  assumes pa: "paths_ok TBL m" and po: "path_ok pth TBL m" and co: "closed_ok pth TBL m"
    and m: "m < hb_c_sum" and deep: "td (last pth) + l < hb_k m"
    and few: "(complete \<and> hb_c_sum < 2 ^ Suc l) \<or> G \<le> 2 * l"
  shows "hb_k m \<le> td (last pth) + 2 * l"
  using few
proof
  assume "G \<le> 2 * l"
  then show ?thesis
    using hb_k_bounds[OF m] by simp
next
  assume c: "complete \<and> hb_c_sum < 2 ^ Suc l"
  define d' where "d' = td (last pth) + l"
  define q' where "q' = cv_pos m div 2 ^ (G - d')"
  have Qn: "inQ d' q' m"
    using m deep by (simp add: inQ_def d'_def q'_def)
  have ldvd: "l dvd d'"
    using td_last[OF po] by (simp add: d'_def)
  have first: "cv_pos m = q' * 2 ^ (G - d')"
  proof (rule inQ_first[OF fits Qn])
    fix m0 assume "m0 < m"
    show "\<not> inQ d' q' m0"
    proof
      assume "inQ d' q' m0"
      then show False
        using fresh_node[OF pa po co m _ ldvd _ \<open>m0 < m\<close>] deep l_pos by (simp add: d'_def q'_def)
    qed
  qed
  have "2 ^ (hb_k m - d') \<le> hb_c_sum - m"
    using inQ_count[OF _ Qn first] c by simp
  then have "(2::nat) ^ (hb_k m - d') < 2 ^ Suc l"
    using c by linarith
  then have "hb_k m - d' < Suc l"
    using power_strict_increasing_iff[of "2::nat" "hb_k m - d'" "Suc l"] by simp
  then show ?thesis
    by (simp add: d'_def)
qed

end

end
