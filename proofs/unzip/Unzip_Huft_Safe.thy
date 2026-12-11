theory Unzip_Huft_Safe
  imports Unzip_Huft_Total Huft_Safe Unzip_Huft_Link
begin

section \<open>\<open>huft_build\<close> on incomplete codes: memory safety\<close>

context gzip_all_global_addresses
begin

text \<open>
  The safety invariant of \<open>huft_build\<close> before the tables for code \<open>m\<close> are made:
  \<^const>\<open>bcore\<close> without the table contents and with the table sizes of
  \<^const>\<open>huft_tables.spath_ok\<close> and \<^const>\<open>huft_tables.slast\<close>. (\<open>V\<close> is not used.)
\<close>

definition sbcore :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> tab set \<Rightarrow>
    tab list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sbcore ks G L N y TBL pth m used \<longleftrightarrow>
     huft_tables.paths_ok ks G L TBL m \<and> huft_tables.inhabited ks G TBL \<and> huft_tables.disjoint TBL \<and>
     huft_tables.region TBL used \<and> huft_tables.spath_ok ks G L pth TBL m \<and>
     huft_tables.closed_ok ks G pth TBL m \<and> huft_tables.slast ks G L pth m \<and> huft_tables.sbounded G TBL \<and>
     unat (huft_used_'' y) = used \<and> used \<le> 0x3FFFF \<and> pool_valid y \<and>
     hb_h_'' y = of_nat (length pth - 1) \<and> hb_w_'' y = of_nat ((length pth - 1) * L) \<and>
     (m < length ks \<longrightarrow> hb_i_'' y = of_nat (rv (ks ! m) (code_seq.cv ks G m))) \<and>
     (\<forall>h < length pth. hb_x_'' y.[h] = of_nat (rv (h * L) (tq (pth ! h))) \<and> hb_u_'' y.[h] = of_nat (tu (pth ! h))) \<and>
     hb_p_'' y = of_nat (min m N) \<and> huft_t y = of_nat (tu (pth ! 0)) \<and> tz (pth ! 0) = L \<and>
     hbt_ok y TBL used"

text \<open>Assumptions on the fixed fields (\<^const>\<open>bsetup\<close> without the values, budget and \<open>few\<close>).\<close>

definition ssetup :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ssetup ks G L N s0 \<longleftrightarrow> huft_tables ks G L \<and> G \<le> 16 \<and> length ks < 2 ^ 16 \<and>
     hb_l_'' s0 = of_nat L \<and> hb_g_'' s0 = of_nat G \<and> hb_n_'' s0 = of_nat N \<and> N \<le> 288 \<and>
     (\<forall>k' < 17. unat (hb_c_'' s0.[k']) \<le> 2 ^ 16) \<and>
     (\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k') \<and>
     (\<forall>j < N. \<not> hb_v_'' s0.[j] < hb_s_'' s0 \<longrightarrow>
        IS_VALID(16 word) s0 (hb_e_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0)) \<and>
        IS_VALID(16 word) s0 (hb_d_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0))) \<and>
     0 < length ks \<and> ks ! 0 \<le> L \<and> L \<le> G \<and> (\<exists>m < length ks. ks ! m = G) \<and>
     IS_VALID(32 word) s0 (hb_r_'' s0)"

subsection \<open>One new table\<close>

lemma tables_iter:
  assumes su: "ssetup ks G L N s0" and sc: "sbcore ks G L N s TBL pth m used"
    and fr: "bframe s = bframe s0" and pf: "pfr s0 s TBL used"
    and hk: "hb_k_'' s = of_nat (ks ! m)" and m: "m < length ks"
    and deep: "(length pth - 1) * L + L < ks ! m"
    and aa: "unat a + 1 = code_seq.hb_x ks (ks ! m) - m"
  shows "(do { j \<leftarrow> tables_pre; j \<leftarrow> tables_jsel a j; tables_rest j r }) \<bullet> s \<lbrace>\<lambda>res t. res = Exn 3 \<or>
    ((\<exists>r'. res = Result r') \<and> hb_k_'' t = hb_k_'' s \<and>
     (\<exists>Tn used'. sbcore ks G L N t (insert Tn TBL) (pth @ [Tn]) m used' \<and> bframe t = bframe s0 \<and>
        pfr s0 t (insert Tn TBL) used' \<and> unat (hb_q_'' t) = tu Tn \<and> unat (hb_z_'' t) = 2 ^ tz Tn))\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and Ml: "length ks < 2 ^ 16"
    and fl: "hb_l_'' s0 = of_nat L" "hb_g_'' s0 = of_nat G"
    and cb: "\<forall>k' < 17. unat (hb_c_'' s0.[k']) \<le> 2 ^ 16"
    and cnt: "\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k'"
    using su unfolding ssetup_def by blast+
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have pa: "hb.paths_ok TBL m" and inh: "hb.inhabited TBL" and dj: "hb.disjoint TBL"
    and rg: "hb.region TBL used" and po: "hb.spath_ok pth TBL m" and co: "hb.closed_ok pth TBL m"
    and la: "hb.slast pth m" and sb: "hb.sbounded TBL"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and hh: "hb_h_'' s = of_nat (length pth - 1)" and hw: "hb_w_'' s = of_nat ((length pth - 1) * L)"
    and hi: "m < hb.hb_c_sum \<longrightarrow> hb_i_'' s = of_nat (rv (hb.hb_k m) (hb.cv m))"
    and hx: "\<forall>h < length pth. hb_x_'' s.[h] = of_nat (rv (h * L) (tq (pth ! h))) \<and> hb_u_'' s.[h] = of_nat (tu (pth ! h))"
    and hp: "hb_p_'' s = of_nat (min m N)" and htt: "huft_t s = of_nat (tu (pth ! 0))"
    and tz0: "tz (pth ! 0) = L" and hbt: "hbt_ok s TBL used"
    using sc unfolding sbcore_def by blast+
  define H where "H = length pth - 1"
  let ?Lt = "last pth"
  have pne: "pth \<noteq> []"
    using po by (simp add: hb.spath_ok_def)
  have lp: "length pth = Suc H"
    using pne by (simp add: H_def)
  have tdL: "td ?Lt = H * L" and Lt: "?Lt \<in> TBL"
    using hb.td_last_s[OF po] by (simp_all add: H_def)
  have km: "1 \<le> hb.hb_k m" "hb.hb_k m \<le> G"
    using hb.hb_k_bounds[OF m] by simp_all
  have deep': "td ?Lt + L < hb.hb_k m"
    using deep tdL by (simp add: H_def)
  have H14: "H \<le> 14"
  proof -
    have "Suc H \<le> Suc H * L"
      using mult_le_mono2[OF hb.l_pos, of "Suc H"] by simp
    then show ?thesis
      using deep' tdL km G16 by (simp add: algebra_simps)
  qed
  have l16: "L \<le> 16"
    by (rule hb.l16)
  have sel: "hb_l_'' s = of_nat L" "hb_g_'' s = of_nat G" "hb_c_'' s = hb_c_'' s0"
    using bframe_sel[OF fr] fl by simp_all
  define cc where "cc = (\<lambda>k'. if k' < 17 then unat (hb_c_'' s.[k']) else 0)"
  have c1: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' s.[k']) = cc k'" and c2: "\<And>k'. cc k' \<le> 2 ^ 16"
    using cb sel(3) by (simp_all add: cc_def)
  have rgL: "tu ?Lt + 2 ^ tz ?Lt \<le> Suc used"
    using rg Lt unfolding hb.region_def by blast
  have hu_last: "unat (hb_u_'' s.[H]) = tu ?Lt"
  proof -
    have "tu ?Lt < 2 ^ 32"
      using rgL us by simp
    then show ?thesis
      using hx lp pne by (simp add: last_conv_nth unat_of_nat_less_2p32)
  qed
  have rvb: "rv (hb.hb_k m) (hb.cv m) < 2 ^ 32"
    using rv_less[of "hb.hb_k m" "hb.cv m"] km G16 power_increasing[of "hb.hb_k m" 32 "2::nat"] by simp
  have hi': "hb_i_'' s = of_nat (rv (hb.hb_k m) (hb.cv m))" "unat (hb_i_'' s) = rv (hb.hb_k m) (hb.cv m)"
    using hi m rvb by (simp_all add: unat_of_nat_less_2p32)
  have lnk: "rv (hb.hb_k m) (hb.cv m) div 2 ^ td ?Lt < 2 ^ tz ?Lt"
    by (rule hb.link_index[OF pa po co la m deep'])
  have pcl0: "unat (hb_u_'' s.[nat (int H)]) + unat (hb_i_'' s) div 2 ^ nat (int H * int L) < used + 1"
    using hu_last hi'(2) lnk rgL tdL by (simp add: nat_mult_distrib)
  have ua: "unat a < 2 ^ 16"
    using aa hb.hb_x_le[of "hb.hb_k m"] Ml by simp
  have dd: "nat ((int H + 1) * int L) = Suc H * L"
  proof -
    have "(int H + 1) * int L = int (Suc H * L)"
      by (simp add: algebra_simps)
    then show ?thesis
      by (simp only: nat_int)
  qed
  have dk: "nat ((int H + 1) * int L) < hb.hb_k m"
    using deep' tdL dd by simp
  have hw': "hb_h_'' s = word_of_int (int H)" "hb_w_'' s = word_of_int (int H * int L)"
    using hh hw by (simp_all add: H_def)
  note tb = tables_body_gen[where H = "int H" and L = L and k = "hb.hb_k m" and G = G and cc = cc and used = used
      and a = a and r = r, OF hw' sel(1) hk _ _ hb.l_pos l16 _ sel(2) _ G16 c1 c2 us pv ua dk _ _ _]
  show ?thesis
    apply (rule runs_to_weaken[OF tb])
    subgoal by simp
    subgoal using H14 by simp
    subgoal using km G16 by simp
    subgoal using km by simp
    subgoal by assumption
    subgoal using pcl0 by simp
    subgoal by simp
    subgoal using hbt by (simp add: hbt_ok_def)
    subgoal using su bframe_sel[OF fr] unfolding ssetup_def by simp
    subgoal premises pr for res t
    proof -
      define d' where "d' = Suc H * L"
      define zb where "zb = tsize cc d' (min (G - d') L) (hb.hb_k m) (unat a)"
      define q' where "q' = hb.cv_pos m div 2 ^ (G - d')"
      define Tn where "Tn = (used + 2, d', q', zb)"
      have dtd: "d' = td ?Lt + L"
        using tdL by (simp add: d'_def)
      consider (fail) "res = Exn 3" | (ok) "\<exists>r'. res = Result r'" "used + 1 + 2 ^ zb \<le> 0x3FFFF"
          "newtab s t (int H) L zb used (tu ?Lt + rv (hb.hb_k m) (hb.cv m) div 2 ^ td ?Lt)"
        using pr hu_last hi'(2) tdL unfolding dd zb_def d'_def by (auto simp: nat_mult_distrib)
      then show ?thesis
      proof cases
        case fail
        then show ?thesis by simp
      next
        case ok
        define jp where "jp = rv (hb.hb_k m) (hb.cv m) div 2 ^ td ?Lt"
        have n1: "hb_h_'' t = word_of_int (int H + 1)" "hb_w_'' t = of_nat (nat ((int H + 1) * int L))"
          "unat (hb_z_'' t) = 2 ^ zb" "unat (hb_q_'' t) = used + 2" "unat (huft_used_'' t) = used + 1 + 2 ^ zb"
          "used + 1 + 2 ^ zb \<le> 0x3FFFF"
          "hb_u_'' t = Arrays.update (hb_u_'' s) (nat (int H + 1)) (of_nat (used + 2))"
          "huft_t t = huft_t s" "hb_x_'' t = Arrays.update (hb_x_'' s) (nat (int H + 1)) (hb_i_'' s)"
          "\<forall>x. x \<noteq> used + 1 \<and> x \<noteq> tu ?Lt + jp \<and> x \<noteq> unat (hb_t_'' s) \<longrightarrow> pool_of t x = pool_of s x"
          "tab_erase t = tab_erase s" "pool_valid t" "unat (hb_t_'' t) = used + 1"
          using ok(3) unfolding newtab_def jp_def by simp_all
        have te: "hb_i_'' t = hb_i_'' s" "hb_p_'' t = hb_p_'' s" "hb_k_'' t = hb_k_'' s"
          using arg_cong[OF n1(11), of hb_i_''] arg_cong[OF n1(11), of hb_p_''] arg_cong[OF n1(11), of hb_k_'']
          by (simp_all add: tab_erase_def)
        have frt: "bframe t = bframe s0"
          using bframe_tab_erase[OF n1(11) te] fr by simp
        have zbeq: "zb = tsize hb.hb_c d' (min (G - d') L) (hb.hb_k m) (unat a)"
        proof -
          have "cc k' = hb.hb_c k'" if "d' < k'" "k' < d' + min (G - d') L" for k'
          proof -
            have "1 \<le> k'" "k' < 17"
              using that G16 by simp_all
            then show ?thesis
              using cnt sel(3) by (simp add: cc_def)
          qed
          then show ?thesis
            unfolding zb_def by (rule tsize_cong)
        qed
        note no = hb.newtab_safe[OF pa inh dj rg po co la sb m deep' dtd q'_def aa zbeq, folded Tn_def]
        note nf = hb.newtab_first_s[OF pa po co m deep' dtd q'_def]
        have sel_t: "tu Tn = used + 2" "td Tn = d'" "tq Tn = q'" "tz Tn = zb"
          by (simp_all add: Tn_def)
        have idx: "nat (int H + 1) = Suc H"
          by simp
        have rvn: "hb_i_'' s = of_nat (rv (Suc H * L) q')"
          using hi'(1) nf(4) by (simp add: d'_def)
        have g0: "unat (hb_g_'' s0) = G"
          using fl(2) G16 by (simp add: unat_of_nat_eq)
        have pfin: "finite TBL" and psum: "used = unat (huft_used_'' s0) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1)"
          and pdist: "\<forall>T\<in>TBL. \<forall>T'\<in>TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
          and u0: "unat (huft_used_'' s0) \<le> used" "\<forall>T\<in>TBL. unat (huft_used_'' s0) < tu T"
            "\<forall>x \<le> unat (huft_used_'' s0). pool_of s x = pool_of s0 x"
          and u1: "hb_t_'' s \<noteq> 0 \<longrightarrow> unat (huft_used_'' s0) < unat (hb_t_'' s)"
          using pf unfolding pfr_def by blast+
        have nin: "Tn \<notin> TBL"
        proof
          assume "Tn \<in> TBL"
          then have "used + 2 + 2 ^ zb \<le> Suc used"
            using rg sel_t unfolding hb.region_def by fastforce
          then show False
            by simp
        qed
        have nd: "\<forall>T\<in>TBL. \<not> (td T = d' \<and> tq T = q')"
        proof (intro ballI notI)
          fix T assume T: "T \<in> TBL" "td T = d' \<and> tq T = q'"
          then have iT: "hb.inQ (td T) (tq T) m"
            using nf(1) by simp
          obtain h where h: "h < length pth" "T = pth ! h" "td T = h * L"
            using hb.on_path_s[OF po co m T(1) iT] by blast
          have "h < Suc H"
            using h(1) lp by simp
          then have "h * L < Suc H * L"
            using hb.l_pos by (intro mult_less_mono1) simp_all
          then show False
            using T(2) h(3) by (simp add: d'_def)
        qed
        have pft: "pfr s0 t (insert Tn TBL) (used + 1 + 2 ^ zb)"
        proof -
          have "pool_of t x = pool_of s x" if "x \<le> unat (huft_used_'' s0)" for x
          proof -
            have "unat (huft_used_'' s0) < tu ?Lt"
              using u0(2) Lt by blast
            then have "x \<noteq> used + 1" "x \<noteq> tu ?Lt + jp" "x \<noteq> unat (hb_t_'' s)"
              using that u0(1) u1 hbt by (auto simp: hbt_ok_def)
            then show ?thesis
              using n1(10) by blast
          qed
          then have pp: "\<forall>x \<le> unat (huft_used_'' s0). pool_of t x = pool_of s0 x"
            using u0(3) by simp
          have sumI: "(\<Sum>T\<in>insert Tn TBL. (2::nat) ^ tz T + 1) = (2 ^ zb + 1) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1)"
            using pfin nin by (simp add: Tn_def)
          have dist': "\<forall>T\<in>insert Tn TBL. \<forall>T'\<in>insert Tn TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
            using pdist nd sel_t by (metis insert_iff)
          have tg: "\<forall>T\<in>insert Tn TBL. td T + tz T \<le> unat (hb_g_'' s0)"
            using sb no(9) sel_t g0 unfolding hb.sbounded_def by auto
          show ?thesis
            unfolding pfr_def
          proof (intro conjI)
            show "used + 1 + 2 ^ zb = unat (huft_used_'' s0) + (\<Sum>T\<in>insert Tn TBL. (2::nat) ^ tz T + 1)"
              using sumI psum by simp
          qed (use u0 pp pfin dist' tg n1(13) in \<open>simp_all add: Tn_def\<close>)
        qed
        have hbt_t: "hbt_ok t (insert Tn TBL) (used + 1 + 2 ^ zb)"
          unfolding hbt_ok_def
        proof (intro conjI ballI)
          show "hb_t_'' t \<noteq> 0"
          proof
            assume "hb_t_'' t = 0"
            then show False
              using n1(13) by simp
          qed
          show "unat (hb_t_'' t) \<le> used + 1 + 2 ^ zb"
            using n1(13) by simp
          fix T assume T: "T \<in> insert Tn TBL"
          show "\<not> (tu T \<le> unat (hb_t_'' t) \<and> unat (hb_t_'' t) < tu T + 2 ^ tz T)"
          proof (cases "T = Tn")
            case True
            then show ?thesis
              using n1(13) by (simp add: Tn_def)
          next
            case False
            then have "T \<in> TBL"
              using T by simp
            then have "tu T + 2 ^ tz T \<le> Suc used"
              using rg unfolding hb.region_def by blast
            then show ?thesis
              using n1(13) by simp
          qed
        qed
        have lp': "length (pth @ [Tn]) = Suc (Suc H)"
          using lp by simp
        have "sbcore ks G L N t (insert Tn TBL) (pth @ [Tn]) m (used + 1 + 2 ^ zb)"
          unfolding sbcore_def
        proof (intro conjI)
          show "\<forall>h < length (pth @ [Tn]). hb_x_'' t.[h] = of_nat (rv (h * L) (tq ((pth @ [Tn]) ! h))) \<and>
              hb_u_'' t.[h] = of_nat (tu ((pth @ [Tn]) ! h))"
          proof (intro allI impI)
            fix h assume h: "h < length (pth @ [Tn])"
            show "hb_x_'' t.[h] = of_nat (rv (h * L) (tq ((pth @ [Tn]) ! h))) \<and>
                hb_u_'' t.[h] = of_nat (tu ((pth @ [Tn]) ! h))"
            proof (cases "h = Suc H")
              case True
              then show ?thesis
                using n1(7,9) H14 rvn lp by (simp add: Tn_def nth_append idx)
            next
              case False
              then have "h < Suc H"
                using h lp by simp
              then show ?thesis
                using n1(7,9) H14 hx lp by (simp add: nth_append idx)
            qed
          qed
          show "huft_t t = of_nat (tu ((pth @ [Tn]) ! 0))"
            using n1(8) htt pne by (simp add: nth_append)
          show "tz ((pth @ [Tn]) ! 0) = L"
            using tz0 pne by (simp add: nth_append)
          show "hb_h_'' t = of_nat (length (pth @ [Tn]) - 1)"
            using n1(1) lp by simp
          show "hb_w_'' t = of_nat ((length (pth @ [Tn]) - 1) * L)"
            using n1(2) lp' dd by simp
        qed (use no n1 te hi hp hbt_t in simp_all)
        note sbc = this
        show ?thesis
          apply (rule disjI2)
          apply (intro conjI ok(1) te(3))
          apply (rule exI[of _ Tn], rule exI[of _ "used + 1 + 2 ^ zb"])
          using sbc frt pft n1(3,4) sel_t by simp
      qed
    qed
    done
qed

subsection \<open>All tables for a code\<close>

definition sbrel :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow>
    tab set \<Rightarrow> tab list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "sbrel ks G L N s0 y TBL pth m used \<longleftrightarrow> sbcore ks G L N y TBL pth m used \<and> bframe y = bframe s0 \<and>
     pfr s0 y TBL used \<and>
     (m < length ks \<and> ks ! m \<le> (length pth - 1) * L + L \<longrightarrow>
       unat (hb_q_'' y) = tu (last pth) \<and> unat (hb_z_'' y) = 2 ^ tz (last pth))"

definition strel :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow>
    tab set \<Rightarrow> tab list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "strel ks G L N s0 y TBL pth m used \<longleftrightarrow> sbcore ks G L N y TBL pth m used \<and> bframe y = bframe s0 \<and>
     pfr s0 y TBL used \<and> m < length ks \<and> ks ! m \<le> td (last pth) + tz (last pth) \<and>
     ks ! m \<le> (length pth - 1) * L + L \<and>
     unat (hb_q_'' y) = tu (last pth) \<and> unat (hb_z_'' y) = 2 ^ tz (last pth)"

lemma tables_cond:
  fixes y :: lifted_globals
  assumes "hb_w_'' y = of_nat w" "hb_l_'' y = of_nat L" "hb_k_'' y = of_nat k" "w \<le> 256" "L \<le> 16" "k \<le> 16"
  shows "(hb_w_'' y + hb_l_'' y <s hb_k_'' y) \<longleftrightarrow> w + L < k"
proof -
  have e: "hb_w_'' y + hb_l_'' y = of_nat (w + L)"
    using assms(1,2) by simp
  have "sint (of_nat (w + L) :: 32 signed word) = int (w + L)" "sint (of_nat k :: 32 signed word) = int k"
    using assms(4-6) sint_of_nat_small[of "w + L"] sint_of_nat_small[of k] by simp_all
  then show ?thesis
    unfolding word_sless_alt e assms(3) by (metis of_nat_add of_nat_less_iff)
qed

lemma tables_step_safe:
  assumes su: "ssetup ks G L N s0" and br: "sbrel ks G L N s0 s TBL pth m used"
    and hk: "hb_k_'' s = of_nat (ks ! m)" and m: "m < length ks"
    and aa: "unat a + 1 = code_seq.hb_x ks (ks ! m) - m"
  shows "huft_tables' a \<bullet> s \<lbrace>\<lambda>r t. r = Result 3 \<or>
    (r = Result 0 \<and> hb_k_'' t = hb_k_'' s \<and> (\<exists>TBL' pth' used'. strel ks G L N s0 t TBL' pth' m used'))\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16"
    and fl: "hb_l_'' s0 = of_nat L"
    using su unfolding ssetup_def by blast+
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have l16: "L \<le> 16"
    by (rule hb.l16)
  have km: "1 \<le> ks ! m" "ks ! m \<le> G"
    using hb.hb_k_bounds[OF m] by simp_all
  define P where "P = (\<lambda>t TBL' pth' used'. sbcore ks G L N t TBL' pth' m used' \<and> bframe t = bframe s0 \<and>
    pfr s0 t TBL' used' \<and> hb_k_'' t = hb_k_'' s \<and>
    ((length pth' - 1) * L + L < ks ! m \<or>
     (unat (hb_q_'' t) = tu (last pth') \<and> unat (hb_z_'' t) = 2 ^ tz (last pth'))))"
  define LI where "LI = (\<lambda>(r :: (int option, huft_C) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r = Exn e \<longrightarrow> e = (3 :: int)) \<and> (\<forall>v. r = Result v \<longrightarrow> (\<exists>TBL' pth' used'. P t TBL' pth' used')))"
  define \<mu> where "\<mu> = (\<lambda>t :: lifted_globals. 17 - unat (hb_h_'' t))"
  have Pfacts: "hb_w_'' t = of_nat ((length pth' - 1) * L) \<and> hb_l_'' t = of_nat L \<and> hb_k_'' t = of_nat (ks ! m) \<and>
      (length pth' - 1) * L \<le> 256 \<and> hb_h_'' t = of_nat (length pth' - 1) \<and> length pth' \<le> 17"
    if "P t TBL' pth' used'" for t TBL' pth' used'
  proof -
    have sc: "sbcore ks G L N t TBL' pth' m used'" and frt: "bframe t = bframe s0" and kt: "hb_k_'' t = hb_k_'' s"
      using that unfolding P_def by blast+
    have po: "hb.spath_ok pth' TBL' m"
      using sc unfolding sbcore_def by blast
    have tdl: "td (last pth') = (length pth' - 1) * L"
      using hb.td_last_s[OF po] by simp
    have "hb.inQ (td (last pth')) (tq (last pth')) m"
      using hb.last_inQ_s[OF po m] .
    then have wk: "(length pth' - 1) * L < ks ! m"
      using tdl by (simp add: hb.inQ_def)
    have "length pth' - 1 \<le> (length pth' - 1) * L"
      using hb.l_pos by simp
    then have lp: "length pth' \<le> 17"
      using wk km G16 by linarith
    have "(length pth' - 1) * L \<le> 16"
      using wk km G16 by simp
    then show ?thesis
      using sc bframe_sel[OF frt] fl kt hk lp unfolding sbcore_def by simp
  qed
  have init: "P s TBL pth used"
  proof -
    have sc: "sbcore ks G L N s TBL pth m used" and fr: "bframe s = bframe s0" and pf: "pfr s0 s TBL used"
      and q8: "m < length ks \<and> ks ! m \<le> (length pth - 1) * L + L \<longrightarrow>
         unat (hb_q_'' s) = tu (last pth) \<and> unat (hb_z_'' s) = 2 ^ tz (last pth)"
      using br unfolding sbrel_def by blast+
    show ?thesis
      unfolding P_def using sc fr pf q8 m by auto
  qed
  have sw: "sint (hb_w_'' s) = int ((length pth - 1) * L)" and sl: "sint (hb_l_'' s) = int L"
    using Pfacts[OF init] l16 sint_of_nat_small[of "(length pth - 1) * L"] sint_of_nat_small[of L] by simp_all
  show ?thesis
    unfolding huft_tables_split
    apply runs_to_vcg
    subgoal
    proof -
      have "0 \<le> int ((length pth - 1) * L)"
        by simp
      then show ?thesis
        using sw sl unfolding INT_MAX_def by linarith
    qed
    subgoal
    proof -
      have "(length pth - 1) * L \<le> 256"
        using Pfacts[OF init] by blast
      then have "int ((length pth - 1) * L) \<le> 256" "int L \<le> 16"
        using l16 by linarith+
      then show ?thesis
        using sw sl unfolding INT_MAX_def by linarith
    qed
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: huft_C, t :: lifted_globals). \<mu> t)"])
    subgoal by simp
    subgoal using init unfolding LI_def by auto
    subgoal premises p for x v t
    proof -
      obtain TBL' pth' used' where Pt: "P t TBL' pth' used'"
        using p(2) unfolding LI_def by blast
      note F = Pfacts[OF Pt]
      have nd: "\<not> (length pth' - 1) * L + L < ks ! m"
        using p(1) tables_cond[of t "(length pth' - 1) * L" L "ks ! m"] F l16 km G16 by simp
      have sc: "sbcore ks G L N t TBL' pth' m used'" and frt: "bframe t = bframe s0" and pft: "pfr s0 t TBL' used'"
        and kt: "hb_k_'' t = hb_k_'' s"
        and q8: "unat (hb_q_'' t) = tu (last pth') \<and> unat (hb_z_'' t) = 2 ^ tz (last pth')"
        using Pt nd unfolding P_def by blast+
      have po: "hb.spath_ok pth' TBL' m" and la: "hb.slast pth' m"
        using sc unfolding sbcore_def by blast+
      have tdl: "td (last pth') = (length pth' - 1) * L"
        using hb.td_last_s[OF po] by simp
      have fits: "ks ! m \<le> td (last pth') + tz (last pth')"
        using hb.slast_fits[OF po la m] nd tdl by simp
      have "strel ks G L N s0 t TBL' pth' m used'"
        unfolding strel_def using sc frt pft m fits q8 nd by auto
      then show ?thesis
        using kt by (simp add: runs_to_iff) blast
    qed
    subgoal premises p for x e t
      using p unfolding LI_def by (simp add: runs_to_iff)
    subgoal premises p for x v t
    proof -
      obtain TBL' pth' used' where Pt: "P t TBL' pth' used'"
        using p(2) unfolding LI_def by blast
      note F = Pfacts[OF Pt]
      have dp: "(length pth' - 1) * L + L < ks ! m"
        using p(1) tables_cond[of t "(length pth' - 1) * L" L "ks ! m"] F l16 km G16 by simp
      have sc: "sbcore ks G L N t TBL' pth' m used'" and frt: "bframe t = bframe s0" and pft: "pfr s0 t TBL' used'"
        and kt: "hb_k_'' t = hb_k_'' s"
        using Pt unfolding P_def by blast+
      have hkt: "hb_k_'' t = of_nat (ks ! m)"
        using kt hk by simp
      have ht: "unat (hb_h_'' t) = length pth' - 1"
      proof -
        have "length pth' \<le> 17"
          using F by blast
        then have "length pth' - 1 < 2 ^ LENGTH(32 signed)"
          by simp
        then show ?thesis
          using F unat_of_nat_eq[where 'a = "32 signed", of "length pth' - 1"] by simp
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF tables_iter[OF su sc frt pft hkt m dp aa]])
        subgoal premises q for r u
          using q
        proof
          assume "r = Exn 3"
          then show ?thesis
            unfolding LI_def by simp
        next
          assume "(\<exists>r'. r = Result r') \<and> hb_k_'' u = hb_k_'' t \<and>
            (\<exists>Tn used'. sbcore ks G L N u (insert Tn TBL') (pth' @ [Tn]) m used' \<and> bframe u = bframe s0 \<and>
               pfr s0 u (insert Tn TBL') used' \<and> unat (hb_q_'' u) = tu Tn \<and> unat (hb_z_'' u) = 2 ^ tz Tn)"
          then obtain r' Tn used'' where r: "r = Result r'" and ku: "hb_k_'' u = hb_k_'' t"
            and sc': "sbcore ks G L N u (insert Tn TBL') (pth' @ [Tn]) m used''" and fru: "bframe u = bframe s0"
            and pfu: "pfr s0 u (insert Tn TBL') used''" and qu: "unat (hb_q_'' u) = tu Tn" "unat (hb_z_'' u) = 2 ^ tz Tn"
            by blast
          have Pu: "P u (insert Tn TBL') (pth' @ [Tn]) used''"
            unfolding P_def using sc' fru pfu ku kt qu by simp
          have hu: "unat (hb_h_'' u) = length pth'"
          proof -
            have "length (pth' @ [Tn]) \<le> 17"
              using Pfacts[OF Pu] by blast
            then have "length pth' < 2 ^ LENGTH(32 signed)"
              by simp
            then show ?thesis
              using Pfacts[OF Pu] unat_of_nat_eq[where 'a = "32 signed", of "length pth'"] by simp
          qed
          have "length pth' \<le> 16"
            using Pfacts[OF Pu] by simp
          moreover have "pth' \<noteq> []"
            using sc unfolding sbcore_def hb.spath_ok_def by blast
          ultimately have "\<mu> u < \<mu> t"
            using hu ht unfolding \<mu>_def by (cases "length pth'") simp_all
          then show ?thesis
            unfolding LI_def using r Pu by auto
        qed
        done
    qed
    done
qed

subsection \<open>Entering a code\<close>

lemma entry_step_safe:
  assumes su: "ssetup ks G L N s0"
    and tr: "strel ks G L N s0 s TBL pth m used"
    and hk: "hb_k_'' s = of_nat (ks ! m)"
  shows "huft_entry' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> hb_k_'' t = hb_k_'' s \<and>
    (\<exists>pth'. sbrel ks G L N s0 t TBL pth' (Suc m) used)\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and Ml: "length ks < 2 ^ 16"
    and fl: "hb_l_'' s0 = of_nat L" "hb_n_'' s0 = of_nat N" and N: "N \<le> 288"
    and sy: "\<forall>j < N. \<not> hb_v_'' s0.[j] < hb_s_'' s0 \<longrightarrow>
        IS_VALID(16 word) s0 (hb_e_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0)) \<and>
        IS_VALID(16 word) s0 (hb_d_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0))"
    using su unfolding ssetup_def by blast+
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have pa: "hb.paths_ok TBL m"
    and inh: "hb.inhabited TBL" and dj: "hb.disjoint TBL" and sbd: "hb.sbounded TBL"
    and rg: "hb.region TBL used" and po: "hb.spath_ok pth TBL m" and co: "hb.closed_ok pth TBL m"
    and la: "hb.slast pth m"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and hh: "hb_h_'' s = of_nat (length pth - 1)" and hw: "hb_w_'' s = of_nat ((length pth - 1) * L)"
    and hi: "m < hb.hb_c_sum \<longrightarrow> hb_i_'' s = of_nat (rv (hb.hb_k m) (hb.cv m))"
    and hx: "\<forall>h < length pth. hb_x_'' s.[h] = of_nat (rv (h * L) (tq (pth ! h))) \<and> hb_u_'' s.[h] = of_nat (tu (pth ! h))"
    and hp: "hb_p_'' s = of_nat (min m N)" and htt: "huft_t s = of_nat (tu (pth ! 0))"
    and tz0: "tz (pth ! 0) = L"
    and fr: "bframe s = bframe s0" and pfs: "pfr s0 s TBL used" and m: "m < hb.hb_c_sum"
    and cov: "hb.hb_k m \<le> td (last pth) + tz (last pth)"
    and kL: "hb.hb_k m \<le> (length pth - 1) * L + L"
    and hq: "unat (hb_q_'' s) = tu (last pth)" and hz: "unat (hb_z_'' s) = 2 ^ tz (last pth)"
    using tr unfolding strel_def sbcore_def by blast+
  have hbt: "hbt_ok s TBL used"
    using tr unfolding strel_def sbcore_def by blast
  define H where "H = length pth - 1"
  let ?Lt = "last pth"
  have pne: "pth \<noteq> []"
    using po by (simp add: hb.spath_ok_def)
  have lp: "length pth = Suc H"
    using pne by (simp add: H_def)
  have tdL: "td ?Lt = H * L" and Lt: "?Lt \<in> TBL"
    using hb.td_last_s[OF po] by (simp_all add: H_def)
  have ptab: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * L \<and> hb.inQ (h * L) (tq (pth ! h)) m"
    using po m by (simp add: hb.spath_ok_def)
  have Lin: "hb.inQ (td ?Lt) (tq ?Lt) m"
    using ptab[of H] lp pne by (simp add: last_conv_nth)
  have km: "1 \<le> hb.hb_k m" "hb.hb_k m \<le> G"
    using hb.hb_k_bounds[OF m] by simp_all
  have wk: "H * L < hb.hb_k m"
    using Lin tdL by (simp add: hb.inQ_def)
  have H16: "H < 16"
  proof -
    have "H \<le> H * L"
      using hb.l_pos by simp
    then show ?thesis
      using wk km G16 by linarith
  qed
  have tzb: "1 \<le> tz ?Lt" "tz ?Lt \<le> 16"
    using sbd Lt G16 unfolding hb.sbounded_def by fastforce+
  have rgL: "tu ?Lt + 2 ^ tz ?Lt \<le> Suc used"
    using rg Lt unfolding hb.region_def by blast
  have sel: "hb_l_'' s = of_nat L" "hb_n_'' s = of_nat N" "hb_v_'' s = hb_v_'' s0" "hb_s_'' s = hb_s_'' s0"
    "hb_d_'' s = hb_d_'' s0" "hb_e_'' s = hb_e_'' s0" "IS_VALID(16 word) s = IS_VALID(16 word) s0"
    using bframe_sel[OF fr] fl by simp_all
  have cvl: "hb.cv m < 2 ^ hb.hb_k m"
    by (rule hb.cv_less[OF hb.fits m])
  have upm: "unat (hb_p_'' s) = min m N"
    unfolding hp by (rule unat_of_nat_less_2p32) (use N in simp)
  have unN: "unat (hb_n_'' s) = N"
    unfolding sel(2) by (rule unat_of_nat_less_2p32) (use N in simp)
  have pltn: "hb_p_'' s < hb_n_'' s \<longleftrightarrow> m < N"
    using upm unN by (simp add: word_less_nat_alt min_def)
  have x0: "hb_x_'' s.[0] = 0"
    using hx lp by (simp add: rv_def msb_bits_def)
  note ent = huft_entry'_correct[OF hk hw[unfolded H_def[symmetric]] hh[unfolded H_def[symmetric]] sel(1) refl
      hb.l_pos wk _ H16[THEN less_imp_le] hz _ tzb(2) hq _ pv _ cvl x0]
  show ?thesis
    apply (rule runs_to_weaken[OF ent])
    subgoal using km G16 by simp
    subgoal using cov tdL by simp
    subgoal using rgL us by simp
    subgoal using hi m by simp
    subgoal using pltn upm N by (simp add: word_less_nat_alt min_def)
    subgoal using pltn upm sy sel by simp
    subgoal premises pr for r t
    proof -
      define p' where "p' = (if hb_p_'' s < hb_n_'' s then hb_p_'' s + 1 else hb_p_'' s)"
      have r: "r = Result ()" and pvt: "pool_valid t"
        and it: "hb_i_'' t = of_nat (incv (hb.hb_k m) (hb.cv m))"
        using pr by blast+
      obtain e where ev: "fst e = fst (hval s)" "fst (snd e) = hb.hb_k m - H * L"
          "hb_p_'' s < hb_n_'' s \<longrightarrow> fst (snd (snd e)) = snd (hval s)"
        and pt: "pool_of t = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ tz ?Lt. x = tu ?Lt + j \<and>
          j mod 2 ^ (hb.hb_k m - H * L) = rv (hb.hb_k m) (hb.cv m) div 2 ^ (H * L))
        then Some e else pool_of s x)"
        using pr by (elim conjE exE) blast
      obtain h' where h': "h' \<le> H" "hb_h_'' t = of_nat h'" "hb_w_'' t = of_nat (h' * L)"
        "bmatch s (hb_i_'' t) L h'" "\<forall>h''. h' < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (hb_i_'' t) L h''"
        using pr by blast
      have teq: "t = s\<lparr>hb_p_'' := p', heap_huft_C := heap_huft_C t, hb_i_'' := hb_i_'' t, hb_h_'' := hb_h_'' t,
          hb_w_'' := hb_w_'' t\<rparr>"
        unfolding p'_def using pr by (elim conjE)
      have tf: "hb_x_'' t = hb_x_'' s" "hb_u_'' t = hb_u_'' s" "huft_used_'' t = huft_used_'' s"
        "huft_t t = huft_t s" "hb_q_'' t = hb_q_'' s" "hb_z_'' t = hb_z_'' s" "hb_k_'' t = hb_k_'' s"
        "hb_p_'' t = p'" "bframe t = bframe s" "hb_t_'' t = hb_t_'' s"
        by (subst teq, simp)+
      text \<open>The next code.\<close>
      have nx: "unat (hb_i_'' t) = rv (hb.hb_k (Suc m)) (hb.cv (Suc m))"
        "hb_i_'' t = of_nat (rv (hb.hb_k (Suc m)) (hb.cv (Suc m)))" if Sm: "Suc m < hb.hb_c_sum"
      proof -
        note n = hb.next_rv[OF Sm]
        have e: "incv (hb.hb_k m) (hb.cv m) = rv (hb.hb_k (Suc m)) (hb.cv (Suc m))"
          unfolding incv_def using n by simp
        show "hb_i_'' t = of_nat (rv (hb.hb_k (Suc m)) (hb.cv (Suc m)))"
          unfolding it e ..
        have "rv (hb.hb_k (Suc m)) (hb.cv (Suc m)) < 2 ^ 32"
          using rv_less[of "hb.hb_k (Suc m)" "hb.cv (Suc m)"] hb.hb_k_bounds[OF Sm] G16
            power_increasing[of "hb.hb_k (Suc m)" 32 "2::nat"] by simp
        then show "unat (hb_i_'' t) = rv (hb.hb_k (Suc m)) (hb.cv (Suc m))"
          unfolding it e by (rule unat_of_nat_less_2p32)
      qed
      have tqb: "tq (pth ! h) < 2 ^ (h * L)" if "h < length pth" for h
        using sbd ptab[OF that] unfolding hb.sbounded_def by auto
      have hle: "h * L \<le> H * L" if "h < length pth" for h
        using that lp by (intro mult_le_mono1) simp
      have bm: "bmatch s (hb_i_'' t) L h \<longleftrightarrow> hb.inQ (h * L) (tq (pth ! h)) (Suc m)"
        if h: "h < length pth" and Sm: "Suc m < hb.hb_c_sum" for h
      proof -
        have hl16: "h * L < 16"
          using hle[OF h] wk km G16 by linarith
        have "rv (h * L) (tq (pth ! h)) < 2 ^ 32"
          using rv_less[of "h * L" "tq (pth ! h)"] hl16 power_increasing[of "h * L" 32 "2::nat"] by simp
        then have ux: "unat (hb_x_'' s.[h]) = rv (h * L) (tq (pth ! h))"
          using hx h by (simp add: unat_of_nat_less_2p32)
        have "hb.hb_k m \<le> hb.hb_k (Suc m)"
          using hb.hb_k_mono[of m "Suc m"] Sm by simp
        then have kk: "h * L < hb.hb_k (Suc m)"
          using hle[OF h] wk by linarith
        show ?thesis
          unfolding bmatch_def ux nx(1)[OF Sm] using hb.rv_match[OF Sm kk tqb[OF h]] .
      qed
      have h'H: "Suc h' \<le> length pth"
        using h'(1) lp by simp
      have keep: "hb.inQ (h * L) (tq (pth ! h)) (Suc m)" if "h < Suc h'" "Suc m < hb.hb_c_sum" for h
      proof -
        have Q': "hb.inQ (h' * L) (tq (pth ! h')) (Suc m)"
          using bm[OF _ that(2), of h'] h'(4) h'H by simp
        have hh': "h < length pth" "h' < length pth"
          using that(1) h'H by simp_all
        have "take (h * L) (msb_bits (h' * L) (tq (pth ! h'))) = msb_bits (h * L) (tq (pth ! h))"
        proof -
          have "take (h' * L) (hb.cv_bits m) = msb_bits (h' * L) (tq (pth ! h'))"
            "take (h * L) (hb.cv_bits m) = msb_bits (h * L) (tq (pth ! h))"
            using hb.inQ_prefix ptab[OF hh'(2)] ptab[OF hh'(1)] by blast+
          moreover have "h * L \<le> h' * L"
            using that(1) by (intro mult_le_mono1) simp
          ultimately show ?thesis
            by (metis min.absorb1 take_take)
        qed
        moreover have "h * L \<le> h' * L"
          using that(1) by (intro mult_le_mono1) simp
        ultimately show ?thesis
          using hb.inQ_take[OF Q'] tqb[OF hh'(1)] by blast
      qed
      have drop: "\<not> hb.inQ (h * L) (tq (pth ! h)) (Suc m)" if "Suc h' \<le> h" "h < length pth" for h
      proof (cases "Suc m < hb.hb_c_sum")
        case True
        have "\<not> bmatch s (hb_i_'' t) L h"
          using h'(5) that lp by simp
        then show ?thesis
          using bm[OF that(2) True] by simp
      next
        case False
        then show ?thesis
          by (simp add: hb.inQ_def)
      qed
      note bo = hb.backup_safe[OF po co la m _ h'H keep drop]
      define pth' where "pth' = take (Suc h') pth"
      have lp': "length pth' = Suc h'"
        using h'H by (simp add: pth'_def)
      have pth'_nth: "pth' ! h = pth ! h" if "h < Suc h'" for h
        using that by (simp add: pth'_def)
      have pmin: "p' = of_nat (min (Suc m) N)"
      proof (cases "m < N")
        case True
        then show ?thesis
          unfolding p'_def using pltn hp by simp
      next
        case False
        then show ?thesis
          unfolding p'_def using pltn hp by simp
      qed
      have q8: "unat (hb_q_'' t) = tu (last pth') \<and> unat (hb_z_'' t) = 2 ^ tz (last pth')"
        if "Suc m < hb.hb_c_sum" "hb.hb_k (Suc m) \<le> (length pth' - 1) * L + L"
      proof (cases "h' = H")
        case True
        then have "pth' = pth"
          using lp by (simp add: pth'_def)
        then show ?thesis
          using hq hz tf by simp
      next
        case False
        then have "Suc h' * L \<le> H * L"
          using h'(1) by (intro mult_le_mono1) simp
        moreover have "hb.hb_k m \<le> hb.hb_k (Suc m)"
          using hb.hb_k_mono[of m "Suc m"] that(1) by simp
        ultimately show ?thesis
          using that(2) lp' wk by simp
      qed
      have pft: "pfr s0 t TBL used"
      proof -
        have u0: "unat (huft_used_'' s0) < tu ?Lt"
          using pfs Lt unfolding pfr_def by blast
        have "pool_of t x = pool_of s x" if "x \<le> unat (huft_used_'' s0)" for x
        proof -
          have "\<forall>j. x \<noteq> tu ?Lt + j"
            using that u0 by simp
          then show ?thesis
            unfolding pt by simp
        qed
        then show ?thesis
          using pfs tf(10) unfolding pfr_def by simp
      qed
      have hbt_t: "hbt_ok t TBL used"
        using hbt tf(10) unfolding hbt_ok_def by simp
      have "sbrel ks G L N s0 t TBL pth' (Suc m) used"
        unfolding sbrel_def sbcore_def
      proof (intro conjI)
        show "hb.paths_ok TBL (Suc m)"
          by (rule hb.paths_ok_step[OF pa po m kL])
        show "hb.spath_ok pth' TBL (Suc m)" "hb.closed_ok pth' TBL (Suc m)" "hb.slast pth' (Suc m)"
          unfolding pth'_def using bo by simp_all
        show "hb_h_'' t = of_nat (length pth' - 1)" "hb_w_'' t = of_nat ((length pth' - 1) * L)"
          using h' lp' by simp_all
        show "Suc m < hb.hb_c_sum \<longrightarrow> hb_i_'' t = of_nat (rv (hb.hb_k (Suc m)) (hb.cv (Suc m)))"
          using nx(2) by blast
        show "\<forall>h < length pth'. hb_x_'' t.[h] = of_nat (rv (h * L) (tq (pth' ! h))) \<and>
            hb_u_'' t.[h] = of_nat (tu (pth' ! h))"
          using hx tf lp' pth'_nth h'H by simp
        show "hb_p_'' t = of_nat (min (Suc m) N)"
          using tf pmin by simp
        show "huft_t t = of_nat (tu (pth' ! 0))"
          using tf htt pth'_nth[of 0] by simp
        show "tz (pth' ! 0) = L"
          using tz0 pth'_nth[of 0] by simp
        show "bframe t = bframe s0"
          using tf fr by simp
        show "Suc m < hb.hb_c_sum \<and> hb.hb_k (Suc m) \<le> (length pth' - 1) * L + L \<longrightarrow>
            unat (hb_q_'' t) = tu (last pth') \<and> unat (hb_z_'' t) = 2 ^ tz (last pth')"
          using q8 by blast
      qed (use inh dj sbd rg us pvt tf pft hbt_t in simp_all)
      then show ?thesis
        using r tf by blast
    qed
    done
qed


subsection \<open>The root table\<close>

lemma root_step_safe:
  assumes su: "ssetup ks G L N s0"
    and b0: "brel0 s0 s L used"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and aa: "unat a + 1 = code_seq.hb_x ks (ks ! 0)"
  shows "huft_tables' a \<bullet> s \<lbrace>\<lambda>r t. r = Result 3 \<or> (r = Result 0 \<and> hb_k_'' t = hb_k_'' s \<and>
    (\<exists>TBL' pth' used'. strel ks G L N s0 t TBL' pth' 0 used'))\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and Ml: "length ks < 2 ^ 16"
    and fl: "hb_l_'' s0 = of_nat L" "hb_g_'' s0 = of_nat G"
    and cb: "\<forall>k' < 17. unat (hb_c_'' s0.[k']) \<le> 2 ^ 16"
    and cnt: "\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k'"
    and M0: "0 < length ks" and k0: "ks ! 0 \<le> L" and LG: "L \<le> G" and Gk: "\<exists>m < length ks. ks ! m = G"
    using su unfolding ssetup_def by blast+
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have hh: "hb_h_'' s = - 1" and hw: "hb_w_'' s = - of_nat L" and hi: "hb_i_'' s = 0" and hp: "hb_p_'' s = 0"
    and x0: "hb_x_'' s.[0] = 0" and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and fr: "bframe s = bframe s0" and pf: "pfr s0 s {} used" and ht0: "hb_t_'' s = 0"
    using b0 unfolding brel0_def by blast+
  have sel: "hb_l_'' s = of_nat L" "hb_g_'' s = of_nat G" "hb_c_'' s = hb_c_'' s0"
    using bframe_sel[OF fr] fl by simp_all
  have km: "1 \<le> hb.hb_k 0" "hb.hb_k 0 \<le> G"
    using hb.hb_k_bounds[OF M0] by simp_all
  define cc where "cc = (\<lambda>k'. if k' < 17 then unat (hb_c_'' s.[k']) else 0)"
  have c1: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' s.[k']) = cc k'" and c2: "\<And>k'. cc k' \<le> 2 ^ 16"
    using cb sel(3) by (simp_all add: cc_def)
  have ua: "unat a < 2 ^ 16"
    using aa hb.hb_x_le[of "hb.hb_k 0"] Ml by simp
  have ue: "used = unat (huft_used_'' s0)"
    using pf unfolding pfr_def by simp
  have g0: "unat (hb_g_'' s0) = G"
    using fl(2) G16 by (simp add: unat_of_nat_eq)
  have l16: "L \<le> 16"
    by (rule hb.l16)
  have hw': "hb_h_'' s = word_of_int (- 1)" "hb_w_'' s = word_of_int (- 1 * int L)"
    using hh hw by simp_all
  note tb = tables_body_gen[where H = "- 1" and L = L and k = "hb.hb_k 0" and G = G and cc = cc and used = used
      and a = a, OF hw' sel(1) hk _ _ hb.l_pos l16 _ sel(2) _ G16 c1 c2 us pv ua]
  define zb where "zb = tsize cc 0 (min G L) (hb.hb_k 0) (unat a)"
  have zbL: "zb = L"
  proof -
    have "zb = tsize hb.hb_c 0 (min G L) (hb.hb_k 0) (unat a)"
    proof -
      have "cc k' = hb.hb_c k'" if "0 < k'" "k' < 0 + min G L" for k'
        using that G16 cnt sel(3) by (simp add: cc_def)
      then show ?thesis
        unfolding zb_def by (rule tsize_cong)
    qed
    also have "\<dots> = L"
      by (rule hb.root_size[OF M0 k0 LG Gk]) (use aa in simp)
    finally show ?thesis .
  qed
  define T0 where "T0 = (used + 2, 0::nat, 0::nat, L)"
  define D where "D = (\<lambda>t. hb_k_'' t = hb_k_'' s \<and> hb_w_'' t = 0 \<and> strel ks G L N s0 t {T0} [T0] 0 (used + 1 + 2 ^ L))"
  have root: "D t" if nt: "newtab s t (- 1) L zb used pc" for t pc
  proof -
    have n1: "hb_h_'' t = 0" "hb_w_'' t = 0"
      "unat (hb_z_'' t) = 2 ^ L" "unat (hb_q_'' t) = used + 2" "unat (huft_used_'' t) = used + 1 + 2 ^ L"
      "used + 1 + 2 ^ L \<le> 0x3FFFF"
      "hb_u_'' t = Arrays.update (hb_u_'' s) 0 (of_nat (used + 2))"
      "unat (huft_t t) = used + 2" "hb_x_'' t = hb_x_'' s"
      "\<forall>x. x \<noteq> used + 1 \<longrightarrow> pool_of t x = pool_of s x"
      "tab_erase t = tab_erase s" "pool_valid t" "unat (hb_t_'' t) = used + 1"
      using nt unfolding newtab_def zbL by simp_all
    have te: "hb_i_'' t = hb_i_'' s" "hb_p_'' t = hb_p_'' s" "hb_k_'' t = hb_k_'' s"
      using arg_cong[OF n1(11), of hb_i_''] arg_cong[OF n1(11), of hb_p_''] arg_cong[OF n1(11), of hb_k_'']
      by (simp_all add: tab_erase_def)
    have frt: "bframe t = bframe s0"
      using bframe_tab_erase[OF n1(11) te] fr by simp
    note ro = hb.root_safe[OF M0 _ LG, of "used + 2", folded T0_def]
    have pft: "pfr s0 t {T0} (used + 1 + 2 ^ L)"
    proof -
      have u0: "unat (huft_used_'' s0) \<le> used"
        and p0: "\<forall>x \<le> unat (huft_used_'' s0). pool_of s x = pool_of s0 x"
        using pf unfolding pfr_def by blast+
      have "pool_of t x = pool_of s x" if "x \<le> unat (huft_used_'' s0)" for x
      proof -
        have "x \<noteq> used + 1"
          using that u0 by linarith
        then show ?thesis
          using n1(10) by blast
      qed
      then show ?thesis
        using u0 p0 ue LG g0 n1(13) unfolding pfr_def by (simp add: T0_def)
    qed
    have hbt_t: "hbt_ok t {T0} (used + 1 + 2 ^ L)"
      unfolding hbt_ok_def
    proof (intro conjI ballI)
      show "hb_t_'' t \<noteq> 0"
      proof
        assume "hb_t_'' t = 0"
        then show False
          using n1(13) by simp
      qed
      show "unat (hb_t_'' t) \<le> used + 1 + 2 ^ L"
        using n1(13) by simp
      fix T assume "T \<in> {T0}"
      then show "\<not> (tu T \<le> unat (hb_t_'' t) \<and> unat (hb_t_'' t) < tu T + 2 ^ tz T)"
        using n1(13) by (simp add: T0_def)
    qed
    have "strel ks G L N s0 t {T0} [T0] 0 (used + 1 + 2 ^ L)"
      unfolding strel_def sbcore_def
    proof (intro conjI)
      show "hb.region {T0} (used + 1 + 2 ^ L)"
        using ro(4) by simp
      show "huft_t t = of_nat (tu ([T0] ! 0))"
        using word_of_unat[OF n1(8)] by (simp add: T0_def)
      show "0 < hb.hb_c_sum \<longrightarrow> hb_i_'' t = of_nat (rv (hb.hb_k 0) (hb.cv 0))"
        using te hi hb.cv_0[OF M0] by simp
      show "\<forall>h < length [T0]. hb_x_'' t.[h] = of_nat (rv (h * L) (tq ([T0] ! h))) \<and>
          hb_u_'' t.[h] = of_nat (tu ([T0] ! h))"
        using n1(7,9) x0 by (simp add: T0_def)
    qed (use ro n1 te hp frt M0 km k0 pft hbt_t in \<open>simp_all add: T0_def\<close>)
    then show ?thesis
      unfolding D_def using te n1(2) by simp
  qed
  have sk: "sint (hb_k_'' s) = int (hb.hb_k 0)"
    using hk km G16 sint_of_nat_small[of "hb.hb_k 0"] by simp
  have c0: "hb_w_'' s + hb_l_'' s <s hb_k_'' s"
  proof -
    have "hb_w_'' s + hb_l_'' s = 0"
      using hw sel(1) by simp
    then show ?thesis
      using sk km by (simp add: word_sless_alt)
  qed
  have cD: "\<not> (hb_w_'' t + hb_l_'' t <s hb_k_'' t)" if "D t" for t
  proof -
    have st: "strel ks G L N s0 t {T0} [T0] 0 (used + 1 + 2 ^ L)" and kt: "hb_k_'' t = hb_k_'' s"
      and wt: "hb_w_'' t = 0"
      using that unfolding D_def by blast+
    have bt: "bframe t = bframe s0"
      using st unfolding strel_def by blast
    have lt: "hb_l_'' t = of_nat L"
      using bframe_sel(1)[OF bt] fl by simp
    show ?thesis
      using tables_cond[of t 0 L "hb.hb_k 0"] wt lt kt hk l16 km G16 k0 by simp
  qed
  define LI where "LI = (\<lambda>(r :: (int option, huft_C) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r = Exn e \<longrightarrow> e = (3 :: int)) \<and> (\<forall>v. r = Result v \<longrightarrow> t = s \<or> D t))"
  have sw: "sint (hb_w_'' s) = - int L"
  proof -
    have "sint (word_of_int (- int L) :: 32 signed word) = - int L"
      using sint_of_int_eq[where x = "- int L" and 'a = "32 signed"] l16 by simp
    then show ?thesis
      using hw'(2) by simp
  qed
  have sl: "sint (hb_l_'' s) = int L"
    using sel(1) l16 sint_of_nat_small[of L] by simp
  show ?thesis
    unfolding huft_tables_split
    apply runs_to_vcg
    subgoal using sw sl by (simp add: INT_MAX_def)
    subgoal using sw sl by (simp add: INT_MAX_def)
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: huft_C, t :: lifted_globals). if t = s then 1 else 0)"])
    subgoal by simp
    subgoal unfolding LI_def by simp
    subgoal premises p for x v t
    proof -
      have "D t"
        using p c0 unfolding LI_def by auto
      then show ?thesis
        unfolding D_def by (simp add: runs_to_iff) blast
    qed
    subgoal premises p for x e t
      using p unfolding LI_def by (simp add: runs_to_iff)
    subgoal premises p for x v t
    proof -
      have ts: "t = s"
        using p cD unfolding LI_def by auto
      show ?thesis
        unfolding ts
        apply (rule runs_to_weaken[OF tb])
        subgoal by simp
        subgoal by simp
        subgoal using km G16 by simp
        subgoal using km by simp
        subgoal using km by simp
        subgoal using km by simp
        subgoal by simp
        subgoal using ht0 by simp
        subgoal by simp
        subgoal using su bframe_sel[OF fr] unfolding ssetup_def by simp
        subgoal premises q for r u
        proof -
          from q consider "r = Exn 3" | pc where "\<exists>r'. r = Result r'" "newtab s u (- 1) L zb used pc"
            unfolding zb_def by auto
          then show ?thesis
          proof cases
            case 1
            then show ?thesis
              unfolding LI_def by simp
          next
            case (2 pc)
            have Du: "D u"
              by (rule root[OF 2(2)])
            then have "u \<noteq> s"
              using cD c0 by blast
            then show ?thesis
              unfolding LI_def using 2(1) Du by auto
          qed
        qed
        done
    qed
    done
qed

subsection \<open>One code, and the loops\<close>

definition sbinv :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow>
    nat \<Rightarrow> bool" where
  "sbinv ks G L N s0 y m \<longleftrightarrow> (m = 0 \<and> (\<exists>used. brel0 s0 y L used)) \<or>
     (\<exists>TBL pth used. sbrel ks G L N s0 y TBL pth m used)"

lemma code_step_safe:
  assumes su: "ssetup ks G L N s0"
    and bi: "sbinv ks G L N s0 s m"
    and hk: "hb_k_'' s = of_nat (ks ! m)" and m: "m < length ks"
    and aa: "unat a = code_seq.hb_x ks (ks ! m) - m"
  shows "(do {
      a \<leftarrow> return (a - 1);
      r \<leftarrow> liftE (huft_tables' a);
      unless (r = 0) (throw r);
      liftE (do { ret \<leftarrow> huft_entry'; return a })
    } :: (int, 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Exn 3 \<or> (r = Result (a - 1) \<and> hb_k_'' t = hb_k_'' s \<and> sbinv ks G L N s0 t (Suc m))\<rbrace>"
proof -
  have ht: "huft_tables ks G L"
    using su unfolding ssetup_def by blast
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have ml: "m < hb.hb_x (hb.hb_k m)"
    using hb.hb_k_le_iff[OF m, of "hb.hb_k m"] by simp
  have a0: "a \<noteq> 0"
    using aa ml by auto
  have ua: "unat (a - 1) + 1 = hb.hb_x (hb.hb_k m) - m"
    using a0 aa ml by (simp add: unat_minus_one)
  have TS: "huft_tables' (a - 1) \<bullet> s \<lbrace>\<lambda>r t. r = Result 3 \<or> (r = Result 0 \<and> hb_k_'' t = hb_k_'' s \<and>
      (\<exists>TBL' pth' used'. strel ks G L N s0 t TBL' pth' m used'))\<rbrace>"
  proof (cases "\<exists>TBL pth used. sbrel ks G L N s0 s TBL pth m used")
    case True
    then obtain TBL pth used where br: "sbrel ks G L N s0 s TBL pth m used"
      by blast
    show ?thesis
      by (rule tables_step_safe[OF su br hk m ua])
  next
    case False
    then obtain used where m0: "m = 0" and b0: "brel0 s0 s L used"
      using bi unfolding sbinv_def by blast
    show ?thesis
      using root_step_safe[OF su b0 hk[unfolded m0]] ua m0 by simp
  qed
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF TS])
    subgoal premises p for r t
    proof (cases "r = Result 3")
      case True
      then show ?thesis
        by (simp add: runs_to_iff)
    next
      case False
      then obtain TBL pth used where tr: "strel ks G L N s0 t TBL pth m used" and r0: "r = Result 0"
        and kt: "hb_k_'' t = hb_k_'' s"
        using p by blast
      have hk': "hb_k_'' t = of_nat (ks ! m)"
        using kt hk by simp
      show ?thesis
        unfolding r0
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF entry_step_safe[OF su tr hk']])
        using kt unfolding sbinv_def by auto
    qed
    done
qed

subsection \<open>The codes of one length\<close>

lemma inner_loop_safe:
  assumes su: "ssetup ks G L N s0"
    and k: "1 \<le> k" "k \<le> G"
    and hk: "hb_k_'' s = of_nat k"
    and bi: "sbinv ks G L N s0 s (code_seq.hb_x ks (k - 1))"
    and a0: "unat a0 = code_seq.hb_c ks k"
  shows "(whileLoop (\<lambda>a s. a \<noteq> 0)
      (\<lambda>a. do {
         a \<leftarrow> return (a - 1);
         r \<leftarrow> liftE (huft_tables' a);
         unless (r = 0) (throw r);
         liftE (do { ret \<leftarrow> huft_entry'; return a })
       }) a0 :: (int, 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Exn 3 \<or> (\<exists>v. r = Result v \<and> hb_k_'' t = hb_k_'' s \<and> sbinv ks G L N s0 t (code_seq.hb_x ks k))\<rbrace>"
proof -
  have ht: "huft_tables ks G L"
    using su unfolding ssetup_def by blast
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have ltk: "hb.hb_x k = hb.hb_x (k - 1) + hb.hb_c k"
    using hb.hb_x_hb_c[of "k - 1"] k by simp
  define LI where "LI = (\<lambda>(r :: (int option, 32 word) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r = Exn e \<longrightarrow> e = (3 :: int)) \<and>
    (\<forall>a. r = Result a \<longrightarrow> hb_k_'' t = hb_k_'' s \<and> unat a \<le> hb.hb_c k \<and>
       sbinv ks G L N s0 t (hb.hb_x k - unat a)))"
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(a :: 32 word, t :: lifted_globals). unat a)"])
    subgoal by simp
    subgoal unfolding LI_def using a0 bi ltk by simp
    subgoal premises p for a t
      using p unfolding LI_def by auto
    subgoal premises p for e t
      using p unfolding LI_def by simp
    subgoal premises p for a t
    proof -
      have a: "a \<noteq> 0" and kt: "hb_k_'' t = hb_k_'' s" and al: "unat a \<le> hb.hb_c k"
        and bt: "sbinv ks G L N s0 t (hb.hb_x k - unat a)"
        using p unfolding LI_def by auto
      define m where "m = hb.hb_x k - unat a"
      have ua: "0 < unat a"
        using a by (simp add: unat_gt_0)
      have mlt: "m < hb.hb_x k" "hb.hb_x (k - 1) \<le> m"
        using ua al ltk by (simp_all add: m_def)
      have mM: "m < hb.hb_c_sum"
        using mlt hb.hb_x_le[of k] by simp
      have Km: "hb.hb_k m = k"
      proof -
        have "hb.hb_k m \<le> k"
          using hb.hb_k_le_iff[OF mM, of k] mlt by simp
        moreover have "\<not> hb.hb_k m \<le> k - 1"
          using hb.hb_k_le_iff[OF mM, of "k - 1"] mlt by simp
        ultimately show ?thesis
          using k by simp
      qed
      have hkt: "hb_k_'' t = of_nat (ks ! m)"
        using kt hk Km by simp
      have aa: "unat a = hb.hb_x (hb.hb_k m) - m"
        using Km mlt al ltk by (simp add: m_def)
      note cs = code_step_safe[OF su bt[folded m_def] hkt mM aa]
      show ?thesis
        apply (rule runs_to_weaken[OF cs])
        subgoal premises q for r u
        proof -
          have "unat (a - 1) = unat a - 1"
            using a by (simp add: unat_minus_one)
          moreover have "Suc m = hb.hb_x k - (unat a - 1)"
            using ua al mlt ltk by (simp add: m_def)
          ultimately show ?thesis
            using q kt al ua unfolding LI_def by (auto simp: m_def)
        qed
        done
    qed
    done
qed

lemma sbinv_frame: "sbinv ks G L N s0 y m \<Longrightarrow> bframe y = bframe s0"
  unfolding sbinv_def brel0_def sbrel_def by blast

lemma sbinv_hbk_upd: "sbinv ks G L N s0 y m \<Longrightarrow> sbinv ks G L N s0 (hb_k_''_update f y) m"
proof -
  have p: "pool_of (hb_k_''_update f y) = pool_of y"
    by (rule pool_of_cong) simp_all
  assume "sbinv ks G L N s0 y m"
  then show ?thesis
    unfolding sbinv_def brel0_def sbrel_def sbcore_def pool_valid_def pfr_def hbt_ok_def p by simp
qed

lemma outer_loop_safe:
  assumes su: "ssetup ks G L N s0"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and bi: "sbinv ks G L N s0 s 0"
  shows "(whileLoop (\<lambda>ret s. hb_k_'' s \<le>s hb_g_'' s)
      (\<lambda>ret. do {
         liftE (do { guard (\<lambda>s. hb_k_'' s <s 0x11); guard (\<lambda>s. 0 \<le>s hb_k_'' s) });
         a \<leftarrow> gets (\<lambda>s. hb_c_'' s.[unat (hb_k_'' s)]);
         a \<leftarrow> whileLoop (\<lambda>a s. a \<noteq> 0)
           (\<lambda>a. do {
              a \<leftarrow> return (a - 1);
              r \<leftarrow> liftE (huft_tables' a);
              unless (r = 0) (throw r);
              liftE (do { ret \<leftarrow> huft_entry'; return a })
            }) a;
         liftE (do {
           guard (\<lambda>s. 0 \<le> 2147483649 + sint (hb_k_'' s));
           guard (\<lambda>s. sint (hb_k_'' s) < INT_MAX);
           modify (hb_k_''_update (\<lambda>a. a + 1))
         })
       }) () :: (int, unit, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Exn 3 \<or> (r = Result () \<and> sbinv ks G L N s0 t (length ks))\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and fl: "hb_g_'' s0 = of_nat G"
    and cnt: "\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k'"
    and M0: "0 < length ks"
    using su unfolding ssetup_def by blast+
  interpret hb: huft_tables ks G L "\<lambda>_. (0, 0)"
    by (rule ht)
  have k0: "1 \<le> hb.hb_k 0" "hb.hb_k 0 \<le> G"
    using hb.hb_k_bounds[OF M0] by simp_all
  have lt0: "hb.hb_x (hb.hb_k 0 - 1) = 0"
  proof (rule ccontr)
    assume "hb.hb_x (hb.hb_k 0 - 1) \<noteq> 0"
    then have "hb.hb_k 0 \<le> hb.hb_k 0 - 1"
      using hb.hb_k_le_iff[OF M0, of "hb.hb_k 0 - 1"] by simp
    then show False
      using k0 by simp
  qed
  have ltG: "hb.hb_x G = hb.hb_c_sum"
  proof -
    have "m < hb.hb_x G" if "m < hb.hb_c_sum" for m
      using hb.hb_k_le_iff[OF that, of G] hb.hb_k_bounds[OF that] by simp
    then have "hb.hb_c_sum - 1 < hb.hb_x G"
      using M0 by simp
    then have "hb.hb_c_sum \<le> hb.hb_x G"
      by simp
    then show ?thesis
      using hb.hb_x_le[of G] by simp
  qed
  define LI where "LI = (\<lambda>(r :: (int option, unit) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r = Exn e \<longrightarrow> e = (3 :: int)) \<and>
    (\<forall>v. r = Result v \<longrightarrow> (\<exists>k. hb_k_'' t = of_nat k \<and> hb.hb_k 0 \<le> k \<and> k \<le> Suc G \<and>
       sbinv ks G L N s0 t (hb.hb_x (k - 1)))))"
  have sk: "sint (of_nat k :: 32 signed word) = int k" if "k \<le> 17" for k
    using that by (simp add: sint_of_nat_small)
  have cond: "(hb_k_'' t \<le>s hb_g_'' t) \<longleftrightarrow> k \<le> G"
    if "hb_k_'' t = of_nat k" "k \<le> Suc G" "sbinv ks G L N s0 t m" for t k m
  proof -
    have "hb_g_'' t = of_nat G"
      using bframe_sel(2)[OF sbinv_frame[OF that(3)]] fl by simp
    then show ?thesis
      using that(1,2) sk[of k] sk[of G] G16 by (simp add: word_sle_eq)
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: unit, t :: lifted_globals). nat (int G + 1 - sint (hb_k_'' t)))"])
    subgoal by simp
    subgoal
      unfolding LI_def
      apply (intro conjI allI impI)
       apply simp
      apply (rule exI[of _ "hb.hb_k 0"])
      using hk bi lt0 k0 by simp
    subgoal premises p for v t
    proof -
      obtain k where kt: "hb_k_'' t = of_nat k" "hb.hb_k 0 \<le> k" "k \<le> Suc G"
        and bt: "sbinv ks G L N s0 t (hb.hb_x (k - 1))"
        using p(2) unfolding LI_def by blast
      have "\<not> k \<le> G"
        using cond[OF kt(1,3) bt] p(1) by simp
      then have "k = Suc G"
        using kt(3) by simp
      then show ?thesis
        using bt ltG by simp
    qed
    subgoal premises p for e t
      using p unfolding LI_def by simp
    subgoal premises p for v t
    proof -
      obtain k where kt: "hb_k_'' t = of_nat k" "hb.hb_k 0 \<le> k" "k \<le> Suc G"
        and bt: "sbinv ks G L N s0 t (hb.hb_x (k - 1))"
        using p unfolding LI_def by blast
      have kG: "k \<le> G"
        using cond[OF kt(1,3) bt] p(1) by simp
      have k1: "1 \<le> k"
        using kt(2) k0 by simp
      have hct: "hb_c_'' t = hb_c_'' s0"
        using bframe_sel(3)[OF sbinv_frame[OF bt]] .
      have ukt: "unat (hb_k_'' t) = k"
        using kt(1) kG G16 by (simp add: unat_of_nat_eq)
      have a0: "unat (hb_c_'' t.[unat (hb_k_'' t)]) = hb.hb_c k"
        using cnt k1 kG G16 hct ukt by simp
      have skt: "sint (hb_k_'' t) = int k"
        using kt(1) kG G16 sk[of k] by simp
      show ?thesis
        apply (rule runs_to_bind_exception)
        apply runs_to_vcg
        subgoal using skt kG G16 by (simp add: word_sless_alt)
        subgoal using skt by (simp add: word_sle_eq)
        apply (rule runs_to_weaken[OF inner_loop_safe[OF su k1 kG kt(1) bt a0]])
        subgoal premises q for r u
        proof (cases "r = Exn 3")
          case True
          then show ?thesis
            unfolding LI_def by simp
        next
          case False
          then obtain v where rv: "r = Result v" and ku: "hb_k_'' u = hb_k_'' t"
            and bu: "sbinv ks G L N s0 u (hb.hb_x k)"
            using q by blast
          have sku: "sint (hb_k_'' u) = int k"
            using ku skt by simp
          have sk1: "sint (hb_k_'' u + 1) = int k + 1"
            using ku kt(1) kG G16 sk[of "Suc k"] by (simp add: add.commute)
          have ms2: "sint (hb_k_'' t) < sint (hb_k_'' u + 1)"
            using sk1 skt by simp
          show ?thesis
            unfolding rv
            apply simp
            apply runs_to_vcg
            subgoal using sku by simp
            subgoal using sku kG G16 by (simp add: INT_MAX_def)
            unfolding LI_def
            apply (intro conjI allI impI)
             apply simp
            apply (rule exI[of _ "Suc k"])
            using ku kt kG sbinv_hbk_upd[OF bu] apply simp
            using ms2 skt kG by simp_all
        qed
        done
    qed
    done
qed

subsection \<open>\<open>hb_main\<close> for incomplete codes\<close>

lemma hb_loop_safe:
  assumes su: "ssetup ks G L N s"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and bi: "sbinv ks G L N s s 0"
  shows "hb_loop \<bullet> s \<lbrace>\<lambda>r t. r = Exn 3 \<or> (r = Result () \<and> sbinv ks G L N s t (length ks))\<rbrace>"
  unfolding hb_loop_def by (rule outer_loop_safe[OF su hk bi])

lemma hb_main_safe:
  fixes s :: lifted_globals and ls :: "nat list" and b n :: "32 word"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and c: "\<forall>k < 17. aview (hb_c_'' s) k = count_list ls k"
    and G: "1 \<le> G" "G \<le> 15" "\<forall>x \<in> set ls. x \<le> G" "G \<in> set ls"
    and j0: "1 \<le> j0" "j0 \<le> G" "count_list ls j0 \<noteq> 0" "\<And>t. 1 \<le> t \<Longrightarrow> t < j0 \<Longrightarrow> count_list ls t = 0"
    and L: "1 \<le> L" "L \<le> G" "j0 \<le> L" "L \<le> j0 + 8"
    and st: "hb_l_'' s = of_nat L" "hb_g_'' s = of_nat G" "hb_k_'' s = of_nat j0"
    and kr: "kraft G ls \<le> 2 ^ G"
    and inc: "kraft G ls < 2 ^ G" "G \<noteq> 1"
    and sy: "\<forall>k. unat (hb_s_'' s) + k < unat n \<longrightarrow>
      IS_VALID(16 word) s (hb_e_'' s +\<^sub>p int k) \<and> IS_VALID(16 word) s (hb_d_'' s +\<^sub>p int k)"
    and ht0: "hb_t_'' s = 0"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and vr: "IS_VALID(32 word) s (hb_r_'' s)"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  defines "ks \<equiv> hks ls G y" and "N \<equiv> length (syms ls G)"
  shows "hb_main b n (of_nat j0) (of_nat G) \<bullet> s \<lbrace>\<lambda>r t. r = Result 1 \<or> r = Result 3\<rbrace>"
proof -
  have c': "\<forall>k < 17. aview (hb_c_'' s) k = (\<lambda>k. count_list ls k) k"
    using c by simp
  have cb: "\<forall>k < 17. count_list ls k \<le> 2 ^ 16"
  proof (intro allI impI)
    fix k :: nat
    have "length ls \<le> 288"
      using ls n by simp
    then show "count_list ls k \<le> 2 ^ 16"
      using count_le_length[of ls k] by simp
  qed
  have ug: "unat (of_nat G :: 32 word) = G" "unat (of_nat j0 :: 32 word) = j0"
    using G j0 by (simp_all add: unat_of_nat_eq)
  have p2: "sint ((2::32 signed word) ^ unat (of_nat j0 :: 32 word)) = 2 ^ j0"
    using pow_signed[of j0] ug j0 G by simp
  note yl = y_loop[OF c' cb j0(1,2) _ ug(2) ug(1)]
  have cnt: "\<And>t. 1 \<le> t \<Longrightarrow> t \<le> G \<Longrightarrow> count_list ls t = count_list ls t"
    by simp
  have yk: "yv (\<lambda>k. count_list ls k) j0 G - int (count_list ls G) = 2 ^ G - int (kraft G ls)"
    by (rule yv_kraft[OF cnt j0(4) j0(1,2) G(3)])
  have yi: "int y = 2 ^ G - int (kraft G ls)"
    using kr unfolding y_def by (simp add: of_nat_diff)
  have nn: "\<not> (\<exists>k. j0 \<le> k \<and> k < G \<and> yv (\<lambda>k. count_list ls k) j0 k < int (count_list ls k))"
  proof
    assume "\<exists>k. j0 \<le> k \<and> k < G \<and> yv (\<lambda>k. count_list ls k) j0 k < int (count_list ls k)"
    then obtain k where k: "j0 \<le> k" "k < G" "yv (\<lambda>k. count_list ls k) j0 k < int (count_list ls k)"
      by blast
    have "int (count_list ls k) \<le> yv (\<lambda>k. count_list ls k) j0 k"
      by (rule yv_nonneg[OF cnt j0(1) k(1,2) G(3) kr])
    then show False
      using k(3) by simp
  qed
  have cG: "sint (hb_c_'' s.[G]) = int (count_list ls G)"
  proof -
    have "unat (hb_c_'' s.[G]) = count_list ls G"
      using c G by (simp add: aview_def)
    moreover have "count_list ls G < 2 ^ 31"
    proof -
      have "count_list ls G \<le> 2 ^ 16"
        using cb G by simp
      then show ?thesis
        by simp
    qed
    ultimately show ?thesis
      using sint_u32[of "hb_c_'' s.[G]"] by simp
  qed
  show ?thesis
    unfolding hb_main_def
    apply runs_to_vcg
    subgoal
    proof -
      have "(2::nat) ^ j0 \<le> 2 ^ 15"
        using j0 G by (intro power_increasing) simp_all
      then show ?thesis
        using ug by simp
    qed
    apply (simp only: p2)
    apply (rule runs_to_weaken[OF yl])
    subgoal using G by simp
    subgoal premises p for r t
    proof -
      have t: "t = s" and r: "r = Result (of_nat G, yv (\<lambda>k. count_list ls k) j0 G)"
        using p nn by auto
      have cG': "sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) = int (count_list ls G)"
        using cG ug by simp
      have y': "yv (count_list ls) j0 G - sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) = int y"
        using yk yi cG' by simp
      have yb: "y \<le> 2 ^ 15"
      proof -
        have "y \<le> 2 ^ G"
          unfolding y_def by simp
        also have "(2::nat) ^ G \<le> 2 ^ 15"
          using G by (intro power_increasing) simp_all
        finally show ?thesis .
      qed
      have lsl: "length ls = unat n"
        using ls by simp
      have Nl: "start ls (Suc G) \<le> 288"
        using length_syms_le[of ls G] length_syms[of ls G] lsl n by simp
      show ?thesis
        unfolding t r
        apply simp
        apply runs_to_vcg
        subgoal using G by (simp add: word_less_nat_alt ug)
        subgoal using y' by (simp add: INT_MAX_def)
        subgoal using y' yb by (simp add: INT_MAX_def)
        subgoal using y' by simp
        apply (rule runs_to_weaken[OF huft_sort'_correct[where ls = ls]])
        subgoal using n by simp
        subgoal using n by simp
        subgoal using G ug by simp
        subgoal using G ug by simp
        subgoal using ls by simp
        subgoal using G(3) ug by simp
        subgoal using c G ug by (auto simp: aview_def fupdate_def)
        subgoal using Nl ug by simp
        subgoal premises q for r t2
        proof -
          note he = q(2)[THEN conjunct2, THEN conjunct1]
          have r: "r = Result ()"
            using q(2) by blast
          have hv: "\<forall>m < N. aview (hb_v_'' t2) m = syms ls G ! m" and hx: "aview (hb_x_'' t2) G = N"
            using q(2) ug unfolding N_def by auto
          have f2: "hb_g_'' t2 = of_nat G" "hb_l_'' t2 = of_nat L" "hb_k_'' t2 = of_nat j0"
            "huft_used_'' t2 = huft_used_'' s" "ll_'' t2 = ll_'' s" "pool_valid t2 = pool_valid s"
            "hbe t2 = hbe s" "hb_r_'' t2 = hb_r_'' s" "IS_VALID(32 word) t2 = IS_VALID(32 word) s"
            "heap_w32 t2 = heap_w32 s"
            using arg_cong[OF he, of hb_g_''] arg_cong[OF he, of hb_l_''] arg_cong[OF he, of hb_k_'']
              arg_cong[OF he, of huft_used_''] arg_cong[OF he, of ll_''] arg_cong[OF he, of pool_valid]
              arg_cong[OF he, of hbe] arg_cong[OF he, of hb_r_''] arg_cong[OF he, of "\<lambda>y. IS_VALID(32 word) y"]
              arg_cong[OF he, of heap_w32] st
            by (simp_all add: hx_erase_def hbe_def pool_valid_def)
          have pt2: "pool_of t2 = pool_of s"
            using arg_cong[OF he, of pool_of] by (simp add: hx_erase_def pool_of_hbupd)
          have wc: "(word_of_int (yv (count_list ls) j0 G) :: 32 word) - hb_c_'' s.[G] = of_nat y"
          proof -
            have hcG: "hb_c_'' s.[G] = of_nat (count_list ls G)"
              using c G by (intro word_of_unat) (simp add: aview_def)
            have "yv (count_list ls) j0 G = int y + int (count_list ls G)"
              using yk yi by simp
            then show ?thesis
              unfolding hcG by simp
          qed
          have hct: "hb_c_'' t2 = fupdate G (\<lambda>v. v + of_nat y) (hb_c_'' s)"
            using arg_cong[OF he, of hb_c_''] ug wc by (simp add: hx_erase_def)
          have hc2: "\<forall>k < 17. aview (hb_c_'' t2) k = count_list ls k + (if k = G then y else 0)"
          proof (intro allI impI)
            fix k :: nat assume k: "k < 17"
            show "aview (hb_c_'' t2) k = count_list ls k + (if k = G then y else 0)"
            proof (cases "k = G")
              case True
              have "unat (hb_c_'' s.[G]) = count_list ls G"
                using c G by (simp add: aview_def)
              moreover have "count_list ls G + y < 2 ^ 32"
              proof -
                have "count_list ls G \<le> 2 ^ 16"
                  using cb G by simp
                then show ?thesis
                  using yb by simp
              qed
              ultimately have "unat (hb_c_'' s.[G] + of_nat y) = count_list ls G + y"
                using yb by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              then show ?thesis
                using True k hct by (simp add: aview_def arr_fupdate_same)
            next
              case False
              then show ?thesis
                using k hct c by (simp add: aview_def arr_fupdate_other)
            qed
          qed
          have c288: "count_list ls G \<le> 288"
            using count_le_length[of ls G] lsl n by simp
          have sz0: "start ls j0 = 0"
            by (rule start_zero) (use j0(4) in simp)
          have hk0: "ks ! 0 = j0"
            using hks_nth_start(2)[OF j0(1,2), of ls y] j0(3) sz0 unfolding ks_def by simp
          have Gc: "0 < count_list ls G"
            using G(4) count_list_0_iff[of ls G] by simp
          have lks: "length ks = N + y"
            by (simp add: ks_def N_def hks_def)
          have Npos: "0 < N"
          proof -
            have "start ls j0 < N"
              using hks_nth_start(1)[OF j0(1,2), of ls] j0(3) unfolding N_def by simp
            then show ?thesis
              by simp
          qed
          have Gm: "\<exists>m < length ks. ks ! m = G"
            using hks_nth_start(1)[OF G(1) order_refl Gc] hks_nth_start(2)[OF G(1) order_refl Gc, of y] lks
            unfolding ks_def N_def
            by (intro exI[of _ "start ls G"]) (simp add: hks_def)
          have cntks: "code_seq.hb_c ks k = count_list ls k + (if k = G then y else 0)" if "1 \<le> k" for k
          proof -
            interpret cs: code_seq "hks ls G y" G
              by (rule hks_code_seq[OF G(1)])
            have z: "count_list ls k = 0" if "G < k"
              using G(3) that by (simp add: count_list_0_iff) (meson leD)
            show ?thesis
              using hks_count[OF that, of ls G y] z unfolding ks_def cs.hb_c_def by auto
          qed
          have hs2: "hb_s_'' t2 = hb_s_'' s" "hb_d_'' t2 = hb_d_'' s" "hb_e_'' t2 = hb_e_'' s"
            "IS_VALID(16 word) t2 = IS_VALID(16 word) s" "hb_t_'' t2 = hb_t_'' s"
            using arg_cong[OF he, of hb_s_''] arg_cong[OF he, of hb_d_''] arg_cong[OF he, of hb_e_'']
              arg_cong[OF he, of "\<lambda>y. IS_VALID(16 word) y"] arg_cong[OF he, of hb_t_'']
            by (simp_all add: hx_erase_def)
          have symb: "\<forall>j < N. \<not> hb_v_'' t2.[j] < hb_s_'' s \<longrightarrow>
              IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s)) \<and>
              IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s))"
          proof (intro allI impI)
            fix j assume j: "j < N" and ge: "\<not> hb_v_'' t2.[j] < hb_s_'' s"
            have j288: "j < 288"
              using j Nl unfolding N_def length_syms by simp
            have uv: "unat (hb_v_'' t2.[j]) = syms ls G ! j"
              using hv[rule_format, OF j] j288 by (simp add: aview_def)
            have vl: "syms ls G ! j < unat n"
              using syms_less[of j ls G] j ls unfolding N_def by simp
            have sv: "unat (hb_s_'' s) \<le> unat (hb_v_'' t2.[j])"
              using ge by (simp add: word_less_nat_alt)
            have ud: "unat (hb_v_'' t2.[j] - hb_s_'' s) = unat (hb_v_'' t2.[j]) - unat (hb_s_'' s)"
              using sv by (simp add: unat_sub word_le_nat_alt)
            have "unat (hb_s_'' s) + unat (hb_v_'' t2.[j] - hb_s_'' s) < unat n"
              using ud sv uv vl by simp
            then show "IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s)) \<and>
              IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s))"
              using sy unfolding uint_nat by blast
          qed
          have x0: "True"
            by simp
          have pv': "pool_valid t2"
            using f2 pv by simp
            have hn: "hb_x_'' t2.[unat (hb_g_'' t2)] = of_nat N"
            proof -
              have "unat (hb_x_'' t2.[unat (hb_g_'' t2)]) = N"
                using hx f2 G ug by (simp add: aview_def unat_of_nat_eq)
              then show ?thesis
                by (rule word_of_unat)
            qed
          have sG: "sint (hb_g_'' t2) = int G" and sL: "sint (hb_l_'' t2) = int L"
            using f2 G L by (simp_all add: sint_of_nat_small)
          show ?thesis
            unfolding r
            apply simp
            apply runs_to_vcg
            subgoal using sG G by (simp add: word_sless_alt)
            subgoal using sG by (simp add: word_sle_eq)
            subgoal using sL G L by (simp add: INT_MAX_def)
            subgoal using sL G L by (simp add: INT_MAX_def)
            apply (rule runs_to_weaken[OF hb_loop_safe[where ks = ks and G = G and L = L and N = N]])
            subgoal
              unfolding ssetup_def
              apply (intro conjI)
              subgoal using hks_tables(1)[OF G(1,3) kr L(1)] L G unfolding ks_def y_def by simp
              subgoal using G by simp
              subgoal using lks Nl yb unfolding N_def length_syms by simp
              subgoal using f2 by simp
              subgoal using f2 by simp
              subgoal using hn by simp
              subgoal using Nl unfolding N_def length_syms by simp
              subgoal using hc2 cb yb G c288 by (auto simp: aview_index)
              subgoal using hc2 cntks by (auto simp: aview_index)
              subgoal using symb hs2 by simp
              subgoal using lks Npos by simp
              subgoal using hk0 L by simp
              subgoal using L by simp
              subgoal using Gm by blast
              subgoal using f2 vr by simp
              done
            subgoal using f2 hk0 by simp
            subgoal
              unfolding sbinv_def brel0_def pfr_def
              using f2 x0 us pv' hs2 ht0 by (simp add: pool_valid_def)
            subgoal premises w for r t
              using w
              apply (elim disjE conjE)
              subgoal by (simp add: runs_to_iff)
              subgoal premises w2
              proof -
                note fr = sbinv_frame[OF w2(2)]
                have hg: "hb_g_'' t = of_nat G"
                  using bframe_sel(2)[OF fr] f2 by simp
                have yz: "yv (count_list ls) j0 G - sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) \<noteq> 0"
                  using y' inc unfolding y_def by simp
                have g1: "hb_g_'' t \<noteq> 1"
                proof -
                  have "unat (of_nat G :: 32 signed word) = G"
                    using G by (simp add: unat_of_nat_eq)
                  then show ?thesis
                    unfolding hg using inc(2) by auto
                qed
                show ?thesis
                  apply (simp only: w2(1))
                  apply simp
                  apply runs_to_vcg
                  using yz g1 by auto
              qed
              done
            done
        qed
        done
    qed
    done
qed


subsection \<open>\<open>huft_build\<close> on any code lengths\<close>

lemma hb_rest_total:
  fixes s :: lifted_globals and ls :: "nat list" and b n sa :: "32 word" and d e :: "16 word ptr"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and l15: "\<forall>x \<in> set ls. x \<le> 15"
    and m: "slv s m = of_nat m0" "1 \<le> m0" "m0 \<le> 9"
    and vt: "IS_VALID(32 word) s tp" and vm: "IS_VALID(32 word) s (mptr m)" and tm: "tp \<noteq> mptr m"
    and hr: "hb_r_'' s = tp"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) s (e +\<^sub>p int k) \<and> IS_VALID(16 word) s (d +\<^sub>p int k)"
    and hs: "hb_s_'' s = sa" "hb_d_'' s = d" "hb_e_'' s = e" "hb_t_'' s = 0"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
  defines "G \<equiv> fold max ls 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0"
  defines "L \<equiv> min (max m0 j0) G"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  defines "ks \<equiv> hks ls G y" and "N \<equiv> length (syms ls G)"
  assumes okb: "huft_ok ls \<Longrightarrow> ((kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length ks) G L \<le> 0x3FFFF"
  shows "do { hb_count b n; condition (\<lambda>s. hb_c_'' s.[0] = n) (hb_zero tp m) (do { (j, i) \<leftarrow> hb_lens m; hb_main b n j i }) } \<bullet> s \<lbrace>\<lambda>r t.
    (\<not> huft_ok ls \<longrightarrow> r \<noteq> Result 0) \<and> (kraft G ls \<le> 2 ^ G \<and> ((kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length ks) G L \<le> 0x3FFFF \<longrightarrow>
    hb_r_'' t = tp \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    ((G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s) \<or>
    (0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>s0 TBL pth used'. bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 \<and>
        brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used' \<and>
        (\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m) \<and> hb_s_'' s0 = sa \<and> hb_d_'' s0 = d \<and> hb_e_'' s0 = e \<and>
        hb_n_'' s0 = of_nat N \<and> pool_of s0 = pool_of s \<and> huft_used_'' s0 = huft_used_'' s))))\<rbrace>"
proof -
  have hokG: "huft_ok ls \<longleftrightarrow> G \<le> 15 \<and> (kraft G ls = 2 ^ G \<or> (kraft G ls < 2 ^ G \<and> G \<le> 1))"
    unfolding huft_ok_def G_def Let_def ..
  have l16: "\<forall>x \<in> set ls. x \<le> 16"
    using l15 by auto
  have lsl: "length ls = unat n"
    using ls by simp
  have Gge: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  have cs: "hb_s_'' t = sa" "hb_d_'' t = d" "hb_e_'' t = e" "hb_t_'' t = 0" "IS_VALID(16 word) t = IS_VALID(16 word) s"
    if "ce t = ce s" for t
  proof -
    have "hb_s_'' (ce t) = hb_s_'' (ce s)" "hb_d_'' (ce t) = hb_d_'' (ce s)" "hb_e_'' (ce t) = hb_e_'' (ce s)"
      "hb_t_'' (ce t) = hb_t_'' (ce s)" "IS_VALID(16 word) (ce t) = IS_VALID(16 word) (ce s)"
      using that by simp_all
    then show "hb_s_'' t = sa" "hb_d_'' t = d" "hb_e_'' t = e" "hb_t_'' t = 0" "IS_VALID(16 word) t = IS_VALID(16 word) s"
      using hs by (simp_all add: ce_def)
  qed
  show ?thesis
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF hb_count_correct[OF ls n(1,2) l16]])
    apply clarsimp
    subgoal premises p for t1
    proof -
      have c: "\<forall>k < 17. aview (hb_c_'' t1) k = count_list ls k" and ce1: "ce t1 = ce s"
        using p by blast+
      have h0: "unat (hb_c_'' t1.[0]) = count_list ls 0"
        using c by (simp add: aview_def)
      have cz: "hb_c_'' t1.[0] = n \<longleftrightarrow> count_list ls 0 = length ls"
        using h0 lsl by (metis word_unat.Rep_inject)
      have allz: "count_list ls 0 = length ls \<longleftrightarrow> G = 0"
      proof
        assume a: "count_list ls 0 = length ls"
        have "\<forall>x \<in> set ls. x = 0"
        proof (rule ccontr)
          assume "\<not> (\<forall>x \<in> set ls. x = 0)"
          then obtain x where "x \<in> set ls" "x \<noteq> 0"
            by blast
          then have "count_list ls 0 < length ls"
            by (induction ls) (auto simp: le_imp_less_Suc count_le_length)
          then show False
            using a by simp
        qed
        then show "G = 0"
          using fold_max_in[of ls 0] unfolding G_def by auto
      next
        assume "G = 0"
        then have "\<forall>x \<in> set ls. x = 0"
          using Gge by auto
        then show "count_list ls 0 = length ls"
          by (induction ls) auto
      qed
      have used1: "unat (huft_used_'' t1) = used" and pv1: "pool_valid t1" and m1: "slv t1 m = of_nat m0"
        using ce_sel[OF ce1] us pv m by simp_all
      have vt1: "IS_VALID(32 word) t1 tp" and vm1: "IS_VALID(32 word) t1 (mptr m)" and hr1: "hb_r_'' t1 = tp"
      proof -
        have "IS_VALID(32 word) (ce t1) = IS_VALID(32 word) (ce s)" "hb_r_'' (ce t1) = hb_r_'' (ce s)"
          using ce1 by simp_all
        then show "IS_VALID(32 word) t1 tp" "IS_VALID(32 word) t1 (mptr m)" "hb_r_'' t1 = tp"
          using vt vm hr by (simp_all add: ce_def)
      qed
      have hzr: "hb_r_'' t = tp" if "zframe t = zframe t1" for t
      proof -
        have "hb_r_'' (zframe t) = hb_r_'' (zframe t1)"
          using that by simp
        then show ?thesis
          using hr1 by (simp add: zframe_def)
      qed
      have hbe1: "hbe t1 = hbe s"
      proof -
        have "hbe (ce t1) = hbe (ce s)"
          using ce1 by simp
        then show ?thesis
          by (simp add: hbe_def ce_def)
      qed
      have hz: "hbe t = hbe s" if "zframe t = zframe t1" for t
      proof -
        have "hbe (zframe t) = hbe (zframe t1)"
          using that by simp
        then have "hbe t = hbe t1"
          by (simp add: hbe_def zframe_def)
        then show ?thesis
          using hbe1 by simp
      qed
      show ?thesis
        apply runs_to_vcg
        subgoal premises z
        proof -
          have Gz: "G = 0"
            using z cz allz by simp
          have z0: "\<forall>x \<in> set ls. x = 0"
            using Gge Gz by auto
          have kz: "kraft G ls = 0"
            unfolding Gz kraft_def using z0 by (induction ls) simp_all
          have hok: "huft_ok ls"
            unfolding hokG using kz Gz by simp
          have bud3: "used + 3 \<le> 0x3FFFF"
            using okb[OF hok] by blast
          show ?thesis
            apply (rule runs_to_weaken[OF hb_zero_correct[OF used1 us(2) pv1 vt1 vm1 tm]])
            subgoal premises w for r t
            proof (cases "r = Result 3")
              case True
              then show ?thesis
                using w bud3 by simp
            next
              case False
              then have w': "r = Result 0" "used + 3 \<le> 0x3FFFF" "slv t m = 1" "unat (huft_used_'' t) = used + 3"
                "unat (heap_w32 t tp) = used + 2" "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 t1 p"
                "\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)"
                "\<forall>x. x \<le> used \<longrightarrow> pool_of t x = pool_of t1 x" "pool_valid t" "zframe t = zframe t1"
                using w by blast+
              have fr: "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p"
                using w'(6) ce_sel(2)[OF ce1] by simp
              have po: "\<forall>x \<le> used. pool_of t x = pool_of s x"
                using w'(8) ce_sel(4)[OF ce1] by simp
              show ?thesis
                apply (intro conjI impI)
                subgoal using hok by simp
                subgoal by (rule hzr[OF w'(10)])
                subgoal by (rule fr)
                apply (rule disjI1)
                using w'(1-5,7,9) Gz po hz[OF w'(10)] by simp
            qed
            done
        qed
        subgoal premises nz
        proof -
          have G0: "0 < G"
            using nz cz allz by simp
          have Gin: "G \<in> set ls"
            using fold_max_in[of ls 0] G0 unfolding G_def by auto
          have G15: "G \<le> 15"
            using Gin l15 by auto
          have cG: "count_list ls G \<noteq> 0"
            using Gin count_list_0_iff[of ls G] by simp
          have ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> count_list ls k \<noteq> 0"
            using G0 G15 cG by (intro exI[of _ G]) simp
          have gG: "(GREATEST k. k \<le> 16 \<and> 1 \<le> k \<and> count_list ls k \<noteq> 0) = G"
          proof (rule Greatest_equality)
            show "G \<le> 16 \<and> 1 \<le> G \<and> count_list ls G \<noteq> 0"
              using G0 G15 cG by simp
            fix k assume "k \<le> 16 \<and> 1 \<le> k \<and> count_list ls k \<noteq> 0"
            then have "k \<in> set ls"
              using count_list_0_iff[of ls k] by simp
            then show "k \<le> G"
              using Gge by blast
          qed
          have PG: "1 \<le> G \<and> count_list ls G \<noteq> 0"
            using G0 cG by simp
          have j0a: "1 \<le> j0 \<and> count_list ls j0 \<noteq> 0"
            unfolding j0_def by (rule LeastI[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0", OF PG])
          have j0b: "j0 \<le> G"
            unfolding j0_def by (rule Least_le[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0", OF PG])
          have j0f: "1 \<le> j0" "j0 \<le> G" "count_list ls j0 \<noteq> 0"
            using j0a j0b by simp_all
          have j0z: "count_list ls t = 0" if "1 \<le> t" "t < j0" for t
          proof (rule ccontr)
            assume "count_list ls t \<noteq> 0"
            then have "j0 \<le> t"
              unfolding j0_def using that(1) by (intro Least_le) simp
            then show False
              using that(2) by simp
          qed
          have Lf: "1 \<le> L" "L \<le> G" "j0 \<le> L" "L \<le> j0 + 8"
            using j0f m(2,3) G0 unfolding L_def by (simp_all add: min_def max_def)
          show ?thesis
            apply (rule runs_to_weaken[OF hb_lens_correct[OF c ex m1 m(2,3) vm1]])
            apply (simp only: gG flip: j0_def L_def)
            subgoal premises q for r t3
            proof -
              have r: "r = Result (of_nat j0, of_nat G)" and f3: "hb_k_'' t3 = of_nat j0" "hb_g_'' t3 = of_nat G"
                "slv t3 m = of_nat L" "hb_l_'' t3 = of_nat L" and le3: "lens_erase t3 = lens_erase t1"
                and hf3: "\<forall>p. p \<noteq> mptr m \<longrightarrow> heap_w32 t3 p = heap_w32 t1 p"
                using q by simp_all
              have e3a: "ll_'' t3 = ll_'' t1" "hb_c_'' t3 = hb_c_'' t1" "huft_used_'' t3 = huft_used_'' t1"
                "pool_valid t3 = pool_valid t1"
                "hb_s_'' t3 = hb_s_'' t1" "hb_d_'' t3 = hb_d_'' t1" "hb_e_'' t3 = hb_e_'' t1" "hb_t_'' t3 = hb_t_'' t1"
                "IS_VALID(16 word) t3 = IS_VALID(16 word) t1"
                "hb_r_'' t3 = hb_r_'' t1" "IS_VALID(32 word) t3 = IS_VALID(32 word) t1"
                using arg_cong[OF le3, of ll_''] arg_cong[OF le3, of hb_c_''] arg_cong[OF le3, of huft_used_'']
                  arg_cong[OF le3, of pool_valid]
                  arg_cong[OF le3, of hb_s_''] arg_cong[OF le3, of hb_d_''] arg_cong[OF le3, of hb_e_'']
                  arg_cong[OF le3, of hb_t_''] arg_cong[OF le3, of "\<lambda>y. IS_VALID(16 word) y"]
                  arg_cong[OF le3, of hb_r_''] arg_cong[OF le3, of "\<lambda>y. IS_VALID(32 word) y"]
                by (simp_all add: lens_erase_def pool_valid_def)
              have e3p: "pool_of t3 = pool_of t1"
                using arg_cong[OF le3, of pool_of] by (simp add: lens_erase_def pool_of_hbupd)
              have e3h: "hbe t3 = hbe t1"
              proof -
                have "hbe (lens_erase t3) = hbe (lens_erase t1)"
                  using le3 by simp
                then show ?thesis
                  by (simp add: hbe_def lens_erase_def)
              qed
              note e3 = e3a e3p e3h
              have hr3: "hb_r_'' t3 = tp"
                using e3a(10) hr1 by simp
              have vr3: "IS_VALID(32 word) t3 (hb_r_'' t3)"
                using e3a(11) hr3 vt1 by simp
              have ls3: "ls = map (\<lambda>i. aview (ll_'' t3) (unat b + i)) [0..<unat n]"
                using ls ce_sel(1)[OF ce1] e3 by simp
              have c3: "\<forall>k < 17. aview (hb_c_'' t3) k = count_list ls k"
                using c e3 by simp
              have st3: "hb_l_'' t3 = of_nat L" "hb_g_'' t3 = of_nat G" "hb_k_'' t3 = of_nat j0"
                using f3 by simp_all
              have us3: "unat (huft_used_'' t3) = used"
                using used1 e3 by simp
              have pv3: "pool_valid t3"
                using pv1 e3 by simp
              have hbe3: "hbe t3 = hbe s"
                using hbe1 e3 by simp
              have pt3: "pool_of t3 = pool_of s"
                using ce_sel(4)[OF ce1] e3 by (simp add: pool_of_hbupd)
              have ut3: "huft_used_'' t3 = huft_used_'' s"
                using ce_sel(3)[OF ce1] e3 by simp
              have sy3: "\<forall>k. unat (hb_s_'' t3) + k < unat n \<longrightarrow>
                  IS_VALID(16 word) t3 (hb_e_'' t3 +\<^sub>p int k) \<and> IS_VALID(16 word) t3 (hb_d_'' t3 +\<^sub>p int k)"
                using sy cs[OF ce1] e3 by simp
              have ht3: "hb_t_'' t3 = 0"
                using cs[OF ce1] e3 by simp
              have G1: "1 \<le> G"
                using G0 by simp
              show ?thesis
              proof (cases "huft_ok ls")
                case hok: True
                have kr: "kraft G ls \<le> 2 ^ G"
                  using hok unfolding hokG by auto
                have few: "(kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L"
                  and bud: "used + tb (length ks) G L \<le> 0x3FFFF"
                  using okb[OF hok] by blast+
                note slv = hb_main_correct[OF ls3 n c3 G1 G15 Gge Gin
                    j0f j0z Lf st3 kr _ sy3 ht3 us3 us(2) pv3 vr3]
                show ?thesis
                  unfolding r
                  apply simp
                  apply (rule runs_to_weaken[OF slv])
                  subgoal by assumption
                  subgoal by assumption
                  subgoal using few unfolding N_def .
                  subgoal using hbe3 G0 pt3 ut3 bud f3 cs[OF ce1] e3 unfolding y_def ks_def N_def by auto
                  subgoal premises p for r t
                  proof -
                    obtain s0 TBL pth used' where
                      P: "r = Result 0 \<or> r = Result 1" "(r = Result 1) = (y \<noteq> 0 \<and> G \<noteq> 1)" "hbe t = hbe t3"
                        "hb_r_'' t = hb_r_'' t3" "\<forall>p. p \<noteq> hb_r_'' t3 \<longrightarrow> heap_w32 t p = heap_w32 t3 p"
                      and Q: "bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0"
                        "brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used'"
                        "\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m" "hb_s_'' s0 = hb_s_'' t3" "hb_d_'' s0 = hb_d_'' t3"
                        "hb_e_'' s0 = hb_e_'' t3" "hb_n_'' s0 = of_nat N" "pool_of s0 = pool_of t3"
                        "huft_used_'' s0 = huft_used_'' t3"
                      using p unfolding y_def ks_def N_def by blast
                    show ?thesis
                      apply (intro conjI impI)
                      subgoal using hok by simp
                      subgoal using P(4) hr3 by simp
                      subgoal using P(5) hr3 hf3 ce_sel(2)[OF ce1] by simp
                      apply (rule disjI2)
                      apply (intro conjI exI[where x = s0] exI[where x = TBL] exI[where x = pth] exI[where x = used'])
                      apply (rule G0)
                      apply (rule P(1))
                      subgoal using P(2) by simp
                      subgoal using P(3) hbe3 by simp
                      subgoal using P(5) f3(3) hr3 tm by simp
                      apply (rule Q(1))
                      apply (rule Q(2))
                      apply (rule Q(3))
                      subgoal using Q(4) cs(1)[OF ce1] e3a(5) by simp
                      subgoal using Q(5) cs(2)[OF ce1] e3a(6) by simp
                      subgoal using Q(6) cs(3)[OF ce1] e3a(7) by simp
                      subgoal using Q(7) by simp
                      subgoal using Q(8) pt3 by simp
                      subgoal using Q(9) ut3 by simp
                      done
                  qed
                  done
              next
                case nok: False
                show ?thesis
                proof (cases "2 ^ G < kraft G ls")
                  case True
                  show ?thesis
                    unfolding r
                    apply simp
                    apply (rule runs_to_weaken[OF hb_main_over[OF ls3 n(3) c3 G1 G15 Gge j0f(1,2) j0z True]])
                    using nok True by auto
                next
                  case False
                  have inc: "kraft G ls < 2 ^ G" "G \<noteq> 1"
                    using False nok G15 G1 unfolding hokG by auto
                  show ?thesis
                  proof (cases "((kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
                      used + 3 \<le> 0x3FFFF \<and> used + tb (length ks) G L \<le> 0x3FFFF")
                    case fb: True
                    have kr: "kraft G ls \<le> 2 ^ G"
                      using inc by simp
                    have few: "(kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L"
                      and bud: "used + tb (length ks) G L \<le> 0x3FFFF"
                      using fb by blast+
                    have y0: "y \<noteq> 0"
                      using inc unfolding y_def by simp
                note slv = hb_main_correct[OF ls3 n c3 G1 G15 Gge Gin
                    j0f j0z Lf st3 kr _ sy3 ht3 us3 us(2) pv3 vr3]
                show ?thesis
                  unfolding r
                  apply simp
                  apply (rule runs_to_weaken[OF slv])
                  subgoal by assumption
                  subgoal by assumption
                  subgoal using few unfolding N_def .
                  subgoal using hbe3 G0 pt3 ut3 bud f3 cs[OF ce1] e3 unfolding y_def ks_def N_def by auto
                  subgoal premises p for r t
                  proof -
                    obtain s0 TBL pth used' where
                      P: "r = Result 0 \<or> r = Result 1" "(r = Result 1) = (y \<noteq> 0 \<and> G \<noteq> 1)" "hbe t = hbe t3"
                        "hb_r_'' t = hb_r_'' t3" "\<forall>p. p \<noteq> hb_r_'' t3 \<longrightarrow> heap_w32 t p = heap_w32 t3 p"
                      and Q: "bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0"
                        "brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used'"
                        "\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m" "hb_s_'' s0 = hb_s_'' t3" "hb_d_'' s0 = hb_d_'' t3"
                        "hb_e_'' s0 = hb_e_'' t3" "hb_n_'' s0 = of_nat N" "pool_of s0 = pool_of t3"
                        "huft_used_'' s0 = huft_used_'' t3"
                      using p unfolding y_def ks_def N_def by blast
                    show ?thesis
                      apply (intro conjI impI)
                      subgoal using P(1,2) y0 inc(2) by auto
                      subgoal using P(4) hr3 by simp
                      subgoal using P(5) hr3 hf3 ce_sel(2)[OF ce1] by simp
                      apply (rule disjI2)
                      apply (intro conjI exI[where x = s0] exI[where x = TBL] exI[where x = pth] exI[where x = used'])
                      apply (rule G0)
                      apply (rule P(1))
                      subgoal using P(2) by simp
                      subgoal using P(3) hbe3 by simp
                      subgoal using P(5) f3(3) hr3 tm by simp
                      apply (rule Q(1))
                      apply (rule Q(2))
                      apply (rule Q(3))
                      subgoal using Q(4) cs(1)[OF ce1] e3a(5) by simp
                      subgoal using Q(5) cs(2)[OF ce1] e3a(6) by simp
                      subgoal using Q(6) cs(3)[OF ce1] e3a(7) by simp
                      subgoal using Q(7) by simp
                      subgoal using Q(8) pt3 by simp
                      subgoal using Q(9) ut3 by simp
                      done
                  qed
                  done
                  next
                    case fb: False
                    show ?thesis
                      unfolding r
                      apply simp
                      apply (rule runs_to_weaken[OF hb_main_safe[OF ls3 n c3 G1 G15 Gge Gin j0f j0z Lf st3 less_imp_le[OF inc(1)] inc sy3 ht3 us3 us(2) pv3 vr3]])
                      using nok fb by auto
                  qed
                qed
              qed
            qed
            done
        qed
        done
    qed
    done
qed



lemma slv_eq_of_nat: "slv y m = of_nat k \<Longrightarrow> heap_w32 y (mptr m) = of_nat k"
  by simp

theorem huft_build_total:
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
  defines "ks \<equiv> hks ls G y" and "N \<equiv> length (syms ls G)"
  assumes okb: "huft_ok ls \<Longrightarrow> ((kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length ks) G L \<le> 0x3FFFF"
  shows "huft_build' b n sa d e tp m \<bullet> s \<lbrace>\<lambda>r t.
    (\<not> huft_ok ls \<longrightarrow> r \<noteq> Result 0) \<and> (kraft G ls \<le> 2 ^ G \<and> ((kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length ks) G L \<le> 0x3FFFF \<longrightarrow>
    hb_r_'' t = tp \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    ((G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s) \<or>
    (0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>s0 TBL pth used'. bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 \<and>
        brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used' \<and>
        (\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m) \<and> hb_s_'' s0 = sa \<and> hb_d_'' s0 = d \<and> hb_e_'' s0 = e \<and>
        hb_n_'' s0 = of_nat N \<and> pool_of s0 = pool_of s \<and> huft_used_'' s0 = huft_used_'' s))))\<rbrace>"
proof -
  let ?s1 = "s\<lparr>hb_n_'' := n, hb_s_'' := sa, hb_d_'' := d, hb_e_'' := e, hb_r_'' := tp, hb_t_'' := 0\<rparr>"
  have ls1: "ls = map (\<lambda>i. aview (ll_'' ?s1) (unat b + i)) [0..<unat n]"
    using ls by simp
  have m1: "slv ?s1 m = of_nat m0"
    using m by simp
  have v1: "IS_VALID(32 word) ?s1 tp" "IS_VALID(32 word) ?s1 (mptr m)" "hb_r_'' ?s1 = tp"
    using vt vm by simp_all
  have sy1: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) ?s1 (e +\<^sub>p int k) \<and> IS_VALID(16 word) ?s1 (d +\<^sub>p int k)"
    using sy by simp
  have us1: "unat (huft_used_'' ?s1) = used"
    using us by simp
  have pv1: "pool_valid ?s1"
    using pv by (simp add: pool_valid_def)
  have hs1: "hb_s_'' ?s1 = sa" "hb_d_'' ?s1 = d" "hb_e_'' ?s1 = e" "hb_t_'' ?s1 = 0"
    by simp_all
  have e1: "hbe ?s1 = hbe s" "pool_of ?s1 = pool_of s" "huft_used_'' ?s1 = huft_used_'' s"
    by (simp_all add: hbe_def pool_of_hbupd)
  note rc = hb_rest_total[OF ls1 n l15 m1 m(2,3) v1(1,2) tm v1(3) sy1 hs1 us1 us(2) pv1]
  show ?thesis
    unfolding huft_build_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF hb_init_correct])
    apply clarsimp
    apply (rule runs_to_weaken[OF rc])
    subgoal using okb unfolding G_def j0_def L_def N_def y_def ks_def by blast
    apply (simp only: e1)
    apply (unfold G_def j0_def L_def y_def ks_def N_def)
    apply (elim conjE)
    apply (rule conjI)
     apply simp
    apply (rule impI)
    apply (thin_tac "\<not> huft_ok ls \<longrightarrow> _")
    apply (erule impE)
     apply simp
    apply (erule_tac P = "hb_r_'' _ = tp" in conjE)
    apply (erule_tac Q = "_ \<or> _" in conjE)
    apply (rule conjI, simp, rule conjI, simp)
    apply (erule_tac P = "fold max ls 0 = 0 \<and> _" in disjE)
     apply (rule disjI1)
     apply (simp add: algebra_simps)
    apply (rule disjI2)
    apply (elim conjE exE)
    apply (intro conjI)
         apply assumption
        apply assumption
       apply (simp only: neq0_conv One_nat_def)
      apply assumption
     apply (rule slv_eq_of_nat, assumption)
    apply (intro exI conjI)
    apply assumption+
    done
qed

theorem huft_build_tabT:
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
  assumes okb: "huft_ok ls \<Longrightarrow> ((kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length (hks ls G y)) G L \<le> 0x3FFFF"
  shows "huft_build' b n sa d e tp m \<bullet> s \<lbrace>\<lambda>r t.
    (\<not> huft_ok ls \<longrightarrow> r \<noteq> Result 0) \<and> (kraft G ls \<le> 2 ^ G \<and> ((kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length (hks ls G y)) G L \<le> 0x3FFFF \<longrightarrow>
    hb_r_'' t = tp \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    ((G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s) \<or>
    (0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
        (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 s) sa d e v) \<and>
        (\<forall>m < length (hks ls G y). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0))) \<and>
     used \<le> unat (huft_used_'' t) \<and> unat (huft_used_'' t) \<le> used + tb (length (hks ls G y)) G L \<and>
     unat (huft_used_'' t) \<le> 0x3FFFF \<and> pool_valid t \<and>
     (\<forall>x \<le> used. pool_of t x = pool_of s x))))\<rbrace>"
proof -
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  have N288: "length (syms ls G) \<le> 288"
    using length_syms_le[of ls G] ls n by simp
  show ?thesis
    apply (rule runs_to_weaken[OF huft_build_total[OF ls n l15 m vt vm tm sy us pv]])
    subgoal using okb unfolding G_def j0_def L_def y_def by blast
    subgoal premises p0 for r t
    proof -
      note pp = p0[folded G_def, folded j0_def, folded L_def, folded y_def]
      show ?thesis
      proof (intro conjI impI)
        show "\<not> huft_ok ls \<Longrightarrow> r \<noteq> Result 0"
          using pp by blast
      next
        assume gt: "kraft G ls \<le> 2 ^ G \<and> ((kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length (hks ls G y)) G L \<le> 0x3FFFF"
        show "hb_r_'' t = tp"
          using pp[THEN conjunct2, rule_format, OF gt] by blast
      next
        assume gt: "kraft G ls \<le> 2 ^ G \<and> ((kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length (hks ls G y)) G L \<le> 0x3FFFF"
        show "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p"
          using pp[THEN conjunct2, rule_format, OF gt] by blast
      next
        assume gt: "kraft G ls \<le> 2 ^ G \<and> ((kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
      used + 3 \<le> 0x3FFFF \<and> used + tb (length (hks ls G y)) G L \<le> 0x3FFFF"
        note p = pp[THEN conjunct2, rule_format, OF gt, THEN conjunct2, THEN conjunct2]
        have hrt: "hb_r_'' t = tp"
          using pp[THEN conjunct2, rule_format, OF gt] by blast
      show "G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s \<or>
    0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
        (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 s) sa d e v) \<and>
        (\<forall>m < length (hks ls G y). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0))) \<and>
     used \<le> unat (huft_used_'' t) \<and> unat (huft_used_'' t) \<le> used + tb (length (hks ls G y)) G L \<and>
     unat (huft_used_'' t) \<le> 0x3FFFF \<and> pool_valid t \<and>
     (\<forall>x \<le> used. pool_of t x = pool_of s x)"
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
        using p False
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
      have dum: "hval (s0\<lparr>hb_p_'' := of_nat (min m (length (syms ls G)))\<rparr>) = (99, 0)"
        if "length (syms ls G) \<le> m" for m
        using that f0(5) by (simp add: hval_def min_def)
      have exV: "\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
          (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 s) sa d e v) \<and>
          (\<forall>m < length (hks ls G y). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0))"
        using tab[folded ut(1)] val dum by blast
      have uu': "used \<le> unat (huft_used_'' t)" "unat (huft_used_'' t) \<le> 0x3FFFF"
        using uu ut by simp_all
      have ub: "unat (huft_used_'' t) \<le> used + tb (length (hks ls G y)) G L"
        using brel_budget[OF br su] ut(1) ps0(2) us(1) unfolding y_def by simp
      show ?thesis
        using G0 rr hb slv exV uu' ut(3) pfx ub by blast
    qed
      qed
    qed
    done
qed

end

end
