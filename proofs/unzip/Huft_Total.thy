theory Huft_Total
  imports Huft_Table Huft_Sort
begin

section \<open>Decoding arbitrary bits with Gzip's tables\<close>

lemma msb_bits_rev_lsb: "msb_bits l c = rev (lsb_bits l c)"
  by (rule nth_equalityI) (simp_all add: msb_bits_def lsb_bits_def rev_nth)

lemma msb_bits_surj: "msb_bits (length bs) (bits_nat (rev bs)) = bs"
  using lsb_bits_bits_nat'[of "rev bs"] by (simp add: msb_bits_rev_lsb)

lemma bits_nat_rev_less: "bits_nat (rev bs) < 2 ^ length bs"
  using bits_nat_less'[of "rev bs"] by simp

lemma step_exists:
  fixes P :: "nat \<Rightarrow> bool"
  assumes "P 0" "\<not> P n"
  shows "\<exists>m < n. P m \<and> \<not> P (Suc m)"
  using assms
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "P n")
    case True
    then show ?thesis using Suc.prems by auto
  next
    case False
    then obtain m where "m < n" "P m" "\<not> P (Suc m)"
      using Suc.IH Suc.prems(1) by blast
    then show ?thesis using less_SucI by blast
  qed
qed

subsection \<open>Codes of real symbols\<close>

lemma distinct_syms: "distinct (syms ls G)"
proof -
  have "distinct (concat (map (filt ls) [a..<b]))" for a b
  proof (induction b)
    case (Suc b)
    have d1: "distinct (filt ls b)"
      by (simp add: filt_def)
    have dj: "set (concat (map (filt ls) [a..<b])) \<inter> set (filt ls b) = {}"
      by (auto simp: set_filt)
    show ?case
      using Suc d1 dj by (cases "a \<le> b") (simp_all add: distinct_append)
  qed simp
  then show ?thesis
    by (simp only: syms_def)
qed

lemma syms_props:
  assumes "m < length (syms ls G)"
  shows "syms ls G ! m < length ls" "1 \<le> ls ! (syms ls G ! m)" "ls ! (syms ls G ! m) \<le> G"
proof -
  have "syms ls G ! m \<in> set (syms ls G)"
    using assms by (rule nth_mem)
  then show "syms ls G ! m < length ls" "1 \<le> ls ! (syms ls G ! m)" "ls ! (syms ls G ! m) \<le> G"
    by (auto simp: syms_def set_filt)
qed

lemma idx_syms:
  assumes m: "m < length (syms ls G)"
  shows "idx ls (syms ls G ! m) = m"
proof -
  note p = syms_props[OF m]
  have i: "idx ls (syms ls G ! m) < length (syms ls G)"
    by (rule idx_less[OF p])
  have "syms ls G ! idx ls (syms ls G ! m) = syms ls G ! m"
    by (rule take_syms(2)[OF p])
  then show ?thesis
    using nth_eq_iff_index_eq[OF distinct_syms i m] by simp
qed

text \<open>A real code (not one of Gzip's dummy codes) found in the bits decodes to its symbol.\<close>

theorem code_decode_sym:
  assumes G: "1 \<le> G" and lsG: "\<forall>x \<in> set ls. x \<le> G" and kr: "kraft G ls \<le> 2 ^ G"
    and m: "m < length (syms ls G)"
    and pre: "prefix (code_seq.cv_bits (hks ls G y) G m) (drop i bs)"
  shows "decode_sym ls bs i = Some (syms ls G ! m, i + ls ! (syms ls G ! m))"
proof -
  define s where "s = syms ls G ! m"
  note p = syms_props[OF m, folded s_def]
  have im: "idx ls s = m"
    unfolding s_def by (rule idx_syms[OF m])
  have cb: "code_seq.cv_bits (hks ls G y) G m = code_bits ls s"
    using hks_code(4)[OF G p, of y] im by simp
  obtain rest where "drop i bs = code_bits ls s @ rest"
    using pre cb by (auto simp: prefix_def)
  moreover have "kraft_ok ls"
    by (rule kraft_okI[OF lsG kr])
  moreover have "ls ! s \<noteq> 0"
    using p by simp
  ultimately show ?thesis
    unfolding s_def[symmetric] using decode_sym_code_bits p(1) by blast
qed

context code_seq
begin

text \<open>A complete code covers every position in \<open>[0, 2 ^ G)\<close>.\<close>

lemma complete_cover:
  assumes c: "complete" and x: "x < 2 ^ G"
  shows "\<exists>m < hb_c_sum. cv_pos m \<le> x \<and> x < cv_pos (Suc m)"
proof -
  have "\<not> cv_pos hb_c_sum \<le> x"
    using c x by (simp add: complete_def)
  then obtain m where "m < hb_c_sum" "cv_pos m \<le> x" "\<not> cv_pos (Suc m) \<le> x"
    using step_exists[of "\<lambda>m. cv_pos m \<le> x" hb_c_sum] by auto
  then show ?thesis
    by auto
qed

text \<open>Hence every string of \<open>G\<close> bits starts with a code.\<close>

theorem complete_match:
  assumes c: "complete" and bs: "length bs = G"
  shows "\<exists>m < hb_c_sum. prefix (cv_bits m) bs"
proof -
  define x where "x = bits_nat (rev bs)"
  have xl: "x < 2 ^ G"
    using bits_nat_rev_less[of bs] bs by (simp add: x_def)
  obtain m where m: "m < hb_c_sum" and lo: "cv_pos m \<le> x" and hi: "x < cv_pos (Suc m)"
    using complete_cover[OF c xl] by blast
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp
  define d where "d = (2::nat) ^ (G - hb_k m)"
  have d0: "0 < d"
    by (simp add: d_def)
  have "cv m * d \<le> x" "x < cv m * d + d"
    using lo hi cv_pos_cv[OF m] by (simp_all add: cv_pos_Suc d_def)
  then have xd: "x div d = cv m"
    using d0 by (simp add: div_nat_eqI mult.commute)
  have "bs = msb_bits G x"
    using msb_bits_surj[of bs] bs by (simp add: x_def)
  also have "\<dots> = msb_bits (hb_k m + (G - hb_k m)) x"
    using km by simp
  also have "\<dots> = msb_bits (hb_k m) (x div d) @ msb_bits (G - hb_k m) x"
    unfolding d_def by (rule msb_bits_add)
  finally have "bs = cv_bits m @ msb_bits (G - hb_k m) x"
    by (simp add: xd cv_bits_def)
  then show ?thesis
    using m by (intro exI[of _ m]) (simp add: prefix_def)
qed

end

text \<open>
  \<open>walk99 f P t l S i\<close>: the walk of \<^const>\<open>walk\<close> reaches an entry with \<open>e = 99\<close> (an invalid
  code), at which Gzip's decoders stop with an error.
\<close>

fun walk99 :: "nat \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
  "walk99 0 P t l S i = False"
| "walk99 (Suc f) P t l S i =
     (l \<le> 16 \<and>
      (case P (t + sbits S i l) of
         None \<Rightarrow> False
       | Some (e, b, n, t') \<Rightarrow> b \<le> l \<and> l \<le> b + 8 \<and>
           (if e \<le> 16 then False else if e = 99 then True else if 32 < e then False
            else walk99 f P t' (e - 16) S (i + b))))"

context huft_tables
begin

theorem tables_decode99:
  assumes ok: "tabs_ok pl TBL hb_c_sum" and sh: "shape_ok TBL" and pa: "paths_ok TBL hb_c_sum"
    and S: "\<forall>k < hb_k m. S (i + k) = cv_bits m ! k" and e: "fst (V m) = 99"
  shows "T \<in> TBL \<Longrightarrow> inQ (td T) (tq T) m \<Longrightarrow> hb_k m - td T < f \<Longrightarrow>
    walk99 f pl (tu T) (tz T) S (i + td T)"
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
    then obtain n t where Pe: "pl (u + j) = Some (fst (V m), hb_k m - d, n, t)"
      using okT(1) m dk Tq unfolding leaf_ok_def by fastforce
    show ?thesis
      using Pe sh1 True dk e Tq by (simp add: j_def)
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
    have IH: "walk99 f pl (tu T') (tz T') S (i + td T')"
    proof -
      have "hb_k m - td T' < f"
        using fT False l_pos T'(2) zl Tq by simp
      then show ?thesis
        using Suc.IH[OF T'(1) T'(3)[folded T'(2)]] by blast
    qed
    have "16 + tz T' \<noteq> 99"
      using z' by simp
    then show ?thesis
      using IH Pp z' zl sh1 T'(2) Tq by (simp add: j_def add.assoc)
  qed
qed

text \<open>
  With a complete code (Gzip completes incomplete codes with dummy codes of value 99), the
  walk on any bits either finds the leaf of the code that starts there, or an invalid entry.
\<close>

theorem tables_total:
  assumes ok: "tabs_ok pl TBL hb_c_sum" and sh: "shape_ok TBL" and pa: "paths_ok TBL hb_c_sum"
    and c: "complete" and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" and G16: "G \<le> 16"
    and V: "\<forall>m < hb_c_sum. fst (V m) \<le> 16 \<or> fst (V m) = 99"
  shows "(\<exists>m < hb_c_sum. (\<forall>k < hb_k m. S (i + k) = cv_bits m ! k) \<and> fst (V m) \<le> 16 \<and>
      (\<exists>idx b t. walk 17 pl (tu T0) (tz T0) S i = Some (idx, i + hb_k m) \<and>
        pl idx = Some (fst (V m), b, snd (V m), t))) \<or>
    walk99 17 pl (tu T0) (tz T0) S i"
proof -
  obtain m where m: "m < hb_c_sum" and pre: "prefix (cv_bits m) (map S [i..<i + G])"
    using complete_match[OF c, of "map S [i..<i + G]"] by auto
  have km: "1 \<le> hb_k m" "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp_all
  have Sm: "\<forall>k < hb_k m. S (i + k) = cv_bits m ! k"
  proof (intro allI impI)
    fix k assume k: "k < hb_k m"
    obtain zs where "map S [i..<i + G] = cv_bits m @ zs"
      using pre by (auto simp: prefix_def)
    then have "map S [i..<i + G] ! k = cv_bits m ! k"
      using k by (simp add: nth_append)
    then show "S (i + k) = cv_bits m ! k"
      using k km by simp
  qed
  have Q: "inQ (td T0) (tq T0) m"
    using inQ_0[OF m] T0 by simp
  have f: "hb_k m - td T0 < 17"
    using km G16 T0 by simp
  show ?thesis
  proof (cases "fst (V m) \<le> 16")
    case True
    then show ?thesis
      using tables_decode[OF ok sh pa Sm True T0(1) Q f] m Sm T0(2) by auto
  next
    case False
    then have "fst (V m) = 99"
      using V m by auto
    then show ?thesis
      using tables_decode99[OF ok sh pa Sm _ T0(1) Q f] T0(2) by simp
  qed
qed

end

end
