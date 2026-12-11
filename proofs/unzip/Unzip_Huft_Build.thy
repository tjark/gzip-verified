theory Unzip_Huft_Build
  imports Unzip_Huft_Tables Huft_Step Huft_Budget
begin

section \<open>The main loop of \<open>huft_build\<close>\<close>

context gzip_all_global_addresses
begin

subsection \<open>The invariant of the main loop\<close>

text \<open>The fields that the main loop of \<open>huft_build\<close> changes.\<close>

definition bframe :: "lifted_globals \<Rightarrow> lifted_globals" where
  "bframe y = y\<lparr>heap_huft_C := undefined, hb_h_'' := 0, hb_w_'' := 0, hb_z_'' := 0, hb_q_'' := 0,
     huft_used_'' := 0, heap_w32 := (heap_w32 y)(hb_r_'' y := 0), hb_u_'' := undefined, hb_x_'' := undefined, hb_i_'' := 0, hb_p_'' := 0,
     hb_k_'' := 0, hb_t_'' := 0\<rparr>"

lemma bframe_upd [simp]:
  "bframe (heap_huft_C_update f y) = bframe y" "bframe (hb_h_''_update f1 y) = bframe y"
  "bframe (hb_w_''_update f2 y) = bframe y" "bframe (hb_z_''_update f3 y) = bframe y"
  "bframe (hb_q_''_update f4 y) = bframe y" "bframe (huft_used_''_update f5 y) = bframe y"
  "bframe (hb_u_''_update f7 y) = bframe y"
  "bframe (hb_x_''_update f8 y) = bframe y" "bframe (hb_i_''_update f9 y) = bframe y"
  "bframe (hb_p_''_update f10 y) = bframe y" "bframe (hb_k_''_update f11 y) = bframe y"
  "bframe (hb_t_''_update f12 y) = bframe y"
  by (simp_all add: bframe_def)

lemma bframe_w32 [simp]: "p = hb_r_'' y \<Longrightarrow> bframe (heap_w32_update (\<lambda>h. h(p := v)) y) = bframe y"
  by (cases y) (simp add: bframe_def fun_eq_iff)

lemma bframe_sel:
  assumes "bframe y = bframe y'"
  shows "hb_l_'' y = hb_l_'' y'" "hb_g_'' y = hb_g_'' y'" "hb_c_'' y = hb_c_'' y'" "hb_n_'' y = hb_n_'' y'"
    "hb_v_'' y = hb_v_'' y'" "hb_s_'' y = hb_s_'' y'" "hb_d_'' y = hb_d_'' y'" "hb_e_'' y = hb_e_'' y'" "heap_w16 y = heap_w16 y'" "IS_VALID(16 word) y = IS_VALID(16 word) y'" "huft_pool_'' y = huft_pool_'' y'"
    "IS_VALID(huft_C) y = IS_VALID(huft_C) y'" "hb_r_'' y = hb_r_'' y'" "IS_VALID(32 word) y = IS_VALID(32 word) y'"
proof -
  have "hb_l_'' (bframe y) = hb_l_'' (bframe y')" "hb_g_'' (bframe y) = hb_g_'' (bframe y')"
    "hb_c_'' (bframe y) = hb_c_'' (bframe y')" "hb_n_'' (bframe y) = hb_n_'' (bframe y')"
    "hb_v_'' (bframe y) = hb_v_'' (bframe y')" "hb_s_'' (bframe y) = hb_s_'' (bframe y')"
    "hb_d_'' (bframe y) = hb_d_'' (bframe y')" "hb_e_'' (bframe y) = hb_e_'' (bframe y')" "heap_w16 (bframe y) = heap_w16 (bframe y')" "IS_VALID(16 word) (bframe y) = IS_VALID(16 word) (bframe y')" "huft_pool_'' (bframe y) = huft_pool_'' (bframe y')"
    "IS_VALID(huft_C) (bframe y) = IS_VALID(huft_C) (bframe y')"
    "hb_r_'' (bframe y) = hb_r_'' (bframe y')" "IS_VALID(32 word) (bframe y) = IS_VALID(32 word) (bframe y')"
    using assms by simp_all
  then show "hb_l_'' y = hb_l_'' y'" "hb_g_'' y = hb_g_'' y'" "hb_c_'' y = hb_c_'' y'" "hb_n_'' y = hb_n_'' y'"
    "hb_v_'' y = hb_v_'' y'" "hb_s_'' y = hb_s_'' y'" "hb_d_'' y = hb_d_'' y'" "hb_e_'' y = hb_e_'' y'" "heap_w16 y = heap_w16 y'" "IS_VALID(16 word) y = IS_VALID(16 word) y'" "huft_pool_'' y = huft_pool_'' y'"
    "IS_VALID(huft_C) y = IS_VALID(huft_C) y'" "hb_r_'' y = hb_r_'' y'" "IS_VALID(32 word) y = IS_VALID(32 word) y'"
    by (simp_all add: bframe_def)
qed

lemma bframe_w32_frame:
  assumes "bframe y = bframe y'" "p \<noteq> hb_r_'' y"
  shows "heap_w32 y p = heap_w32 y' p"
proof -
  have "heap_w32 (bframe y) p = heap_w32 (bframe y') p" "hb_r_'' (bframe y) = hb_r_'' (bframe y')"
    using assms(1) by simp_all
  then show ?thesis
    using assms(2) by (simp add: bframe_def)
qed

lemma bframe_tab_erase:
  assumes "tab_erase y = tab_erase y'" "hb_i_'' y = hb_i_'' y'" "hb_p_'' y = hb_p_'' y'" "hb_k_'' y = hb_k_'' y'"
  shows "bframe y = bframe y'"
proof -
  have "bframe y = bframe (tab_erase y)" "bframe y' = bframe (tab_erase y')"
    by (simp_all add: bframe_def tab_erase_def)
  moreover have "hb_i_'' (tab_erase y) = hb_i_'' (tab_erase y')" "hb_p_'' (tab_erase y) = hb_p_'' (tab_erase y')"
    "hb_k_'' (tab_erase y) = hb_k_'' (tab_erase y')"
    using assms by (simp_all add: tab_erase_def)
  ultimately show ?thesis
    using assms(1) by simp
qed

lemma hval_frame:
  assumes "bframe y = bframe y'"
  shows "hval y = hval (y'\<lparr>hb_p_'' := hb_p_'' y\<rparr>)"
  using bframe_sel[OF assms] by (simp add: hval_def Let_def)

text \<open>The pool up to the allocation mark of the start state \<open>s0\<close> is not touched.\<close>

definition pfr :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "pfr s0 y TBL used \<longleftrightarrow> unat (huft_used_'' s0) \<le> used \<and> (\<forall>T\<in>TBL. unat (huft_used_'' s0) < tu T) \<and>
     (\<forall>x \<le> unat (huft_used_'' s0). pool_of y x = pool_of s0 x) \<and>
     finite TBL \<and> used = unat (huft_used_'' s0) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1) \<and>
     (\<forall>T\<in>TBL. \<forall>T'\<in>TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T') \<and>
     (\<forall>T\<in>TBL. td T + tz T \<le> unat (hb_g_'' s0)) \<and>
     (hb_t_'' y \<noteq> 0 \<longrightarrow> unat (huft_used_'' s0) < unat (hb_t_'' y))"

lemma pool_of_hbupd:
  "pool_of (hb_i_''_update f y) = pool_of y" "pool_of (hb_x_''_update f1 y) = pool_of y"
  "pool_of (hb_p_''_update f2 y) = pool_of y" "pool_of (hb_h_''_update f3 y) = pool_of y"
  "pool_of (hb_w_''_update f4 y) = pool_of y" "pool_of (hb_u_''_update f5 y) = pool_of y"
  "pool_of (hb_q_''_update f6 y) = pool_of y" "pool_of (hb_z_''_update f7 y) = pool_of y"
  "pool_of (hb_n_''_update f8 y) = pool_of y" "pool_of (hb_s_''_update f9 y) = pool_of y"
  "pool_of (hb_d_''_update f10 y) = pool_of y" "pool_of (hb_e_''_update f20 y) = pool_of y" "pool_of (hb_t_''_update f21 y) = pool_of y" "pool_of (hb_k_''_update f11 y) = pool_of y"
  "pool_of (hb_g_''_update f12 y) = pool_of y" "pool_of (hb_l_''_update f13 y) = pool_of y"
  "pool_of (hb_c_''_update f15 y) = pool_of y"
  "pool_of (hb_v_''_update f16 y) = pool_of y" "pool_of (heap_w32_update f17 y) = pool_of y"
  "pool_of (hb_r_''_update f18 y) = pool_of y" "pool_of (huft_used_''_update f19 y) = pool_of y"
  by (simp_all add: pool_of_def fun_eq_iff)

text \<open>\<open>hb_t\<close> (Gzip's \<open>t\<close>) is the header of the last table: allocated, and in no table.\<close>

definition hbt_ok :: "lifted_globals \<Rightarrow> tab set \<Rightarrow> nat \<Rightarrow> bool" where
  "hbt_ok y TBL used \<longleftrightarrow> hb_t_'' y \<noteq> 0 \<and> unat (hb_t_'' y) \<le> used \<and>
     (\<forall>T\<in>TBL. \<not> (tu T \<le> unat (hb_t_'' y) \<and> unat (hb_t_'' y) < tu T + 2 ^ tz T))"

definition bcore :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> tab set \<Rightarrow>
    tab list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "bcore ks G L V N y TBL pth m used \<longleftrightarrow>
     huft_tables.tabs_ok ks G L V (pool_of y) TBL m \<and> huft_tables.shape_ok ks G L TBL \<and>
     huft_tables.paths_ok ks G L TBL m \<and> huft_tables.inhabited ks G TBL \<and> huft_tables.disjoint TBL \<and>
     huft_tables.bounded L TBL \<and> huft_tables.region TBL used \<and> huft_tables.path_ok ks G L pth TBL m \<and>
     huft_tables.closed_ok ks G pth TBL m \<and>
     unat (huft_used_'' y) = used \<and> used \<le> 0x3FFFF \<and> pool_valid y \<and>
     hb_h_'' y = of_nat (length pth - 1) \<and> hb_w_'' y = of_nat ((length pth - 1) * L) \<and>
     (m < length ks \<longrightarrow> hb_i_'' y = of_nat (rv (ks ! m) (code_seq.cv ks G m))) \<and>
     (\<forall>h < length pth. hb_x_'' y.[h] = of_nat (rv (h * L) (tq (pth ! h))) \<and> hb_u_'' y.[h] = of_nat (tu (pth ! h))) \<and>
     hb_p_'' y = of_nat (min m N) \<and> huft_t y = of_nat (tu (pth ! 0)) \<and> tz (pth ! 0) = L \<and>
     hbt_ok y TBL used"

text \<open>Before the tables for code \<open>m\<close> are made.\<close>

definition brel :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow>
    tab set \<Rightarrow> tab list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "brel ks G L V N s0 y TBL pth m used \<longleftrightarrow> bcore ks G L V N y TBL pth m used \<and> bframe y = bframe s0 \<and> pfr s0 y TBL used \<and>
     (m < length ks \<and> ks ! m \<le> (length pth - 1) * L + L \<longrightarrow>
       unat (hb_q_'' y) = tu (last pth) \<and> unat (hb_z_'' y) = 2 ^ tz (last pth))"

text \<open>After the tables for code \<open>m\<close> are made.\<close>

definition trel :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow>
    tab set \<Rightarrow> tab list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "trel ks G L V N s0 y TBL pth m used \<longleftrightarrow> bcore ks G L V N y TBL pth m used \<and> bframe y = bframe s0 \<and> pfr s0 y TBL used \<and>
     m < length ks \<and> ks ! m \<le> td (last pth) + tz (last pth) \<and>
     unat (hb_q_'' y) = tu (last pth) \<and> unat (hb_z_'' y) = 2 ^ tz (last pth)"

text \<open>Before the first code: no table yet.\<close>

definition brel0 :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "brel0 s0 y L used \<longleftrightarrow> hb_h_'' y = - 1 \<and> hb_w_'' y = - of_nat L \<and> hb_i_'' y = 0 \<and> hb_p_'' y = 0 \<and>
     hb_x_'' y.[0] = 0 \<and> unat (huft_used_'' y) = used \<and> used \<le> 0x3FFFF \<and> pool_valid y \<and> bframe y = bframe s0 \<and>
     pfr s0 y {} used \<and> hb_t_'' y = 0"

text \<open>Assumptions on the fixed fields.\<close>

definition bsetup :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bsetup ks G L V N s0 \<longleftrightarrow> huft_tables ks G L \<and> G \<le> 16 \<and> length ks < 2 ^ 16 \<and>
     hb_l_'' s0 = of_nat L \<and> hb_g_'' s0 = of_nat G \<and> hb_n_'' s0 = of_nat N \<and> N \<le> 288 \<and>
     (\<forall>k' < 17. unat (hb_c_'' s0.[k']) \<le> 2 ^ 16) \<and>
     (\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k') \<and>
     (\<forall>j < N. \<not> hb_v_'' s0.[j] < hb_s_'' s0 \<longrightarrow>
        IS_VALID(16 word) s0 (hb_e_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0)) \<and>
        IS_VALID(16 word) s0 (hb_d_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0))) \<and>
     (\<forall>m. V m = hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) \<and>
     ((code_seq.complete ks G \<and> length ks < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
     0 < length ks \<and> ks ! 0 \<le> L \<and> L \<le> ks ! 0 + 8 \<and> L \<le> G \<and> (\<exists>m < length ks. ks ! m = G) \<and>
     code_seq.complete ks G \<and> unat (huft_used_'' s0) + tb (length ks) G L \<le> 0x3FFFF \<and>
     IS_VALID(32 word) s0 (hb_r_'' s0)"

subsection \<open>\<open>huft_entry\<close>\<close>

lemma huft_entry'_correct:
  fixes s :: lifted_globals
  assumes kw: "hb_k_'' s = of_nat k" "hb_w_'' s = of_nat w" "hb_h_'' s = of_nat H" "hb_l_'' s = of_nat L"
      "w = H * L" "1 \<le> L" "w < k" "k \<le> 16" "H \<le> 16"
    and z: "unat (hb_z_'' s) = 2 ^ zb" "k \<le> w + zb" "zb \<le> 16"
    and q: "unat (hb_q_'' s) = q" "q + 2 ^ zb \<le> 0x40000"
    and pv: "pool_valid s"
    and i: "hb_i_'' s = of_nat (rv k c)" "c < 2 ^ k"
    and x0: "hb_x_'' s.[0] = 0"
    and p: "hb_p_'' s < hb_n_'' s \<Longrightarrow> hb_p_'' s < 0x120"
    and g: "hb_p_'' s < hb_n_'' s \<Longrightarrow> \<not> hb_v_'' s.[unat (hb_p_'' s)] < hb_s_'' s \<Longrightarrow>
      IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s)) \<and>
      IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s))"
  defines "p' \<equiv> (if hb_p_'' s < hb_n_'' s then hb_p_'' s + 1 else hb_p_'' s)"
  shows "huft_entry' \<bullet> s \<lbrace>\<lambda>res t. res = Result () \<and>
     (\<exists>e. fst e = fst (hval s) \<and> fst (snd e) = k - w \<and> (hb_p_'' s < hb_n_'' s \<longrightarrow> fst (snd (snd e)) = snd (hval s)) \<and>
       pool_of t = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod 2 ^ (k - w) = rv k c div 2 ^ w)
         then Some e else pool_of s x)) \<and>
     hb_i_'' t = of_nat (incv k c) \<and>
     (\<exists>h'. h' \<le> H \<and> hb_h_'' t = of_nat h' \<and> hb_w_'' t = of_nat (h' * L) \<and> bmatch s (hb_i_'' t) L h' \<and>
        (\<forall>h''. h' < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (hb_i_'' t) L h'')) \<and>
     t = s\<lparr>hb_p_'' := p', heap_huft_C := heap_huft_C t, hb_i_'' := hb_i_'' t, hb_h_'' := hb_h_'' t,
       hb_w_'' := hb_w_'' t\<rparr> \<and>
     pool_valid t\<rbrace>"
proof -
  let ?s1 = "s\<lparr>hb_p_'' := p'\<rparr>"
  have pu: "pool_of ?s1 = pool_of s"
    by (rule pool_of_cong) simp_all
  have pv1: "pool_valid ?s1"
    using pv by (simp add: pool_valid_def)
  have bm: "bmatch ?s1 = bmatch s"
    by (simp add: bmatch_def fun_eq_iff)
  have eh: "entry_head \<bullet> s \<lbrace>\<lambda>r t. \<exists>rr. r = Result rr \<and>
     (\<exists>n' t'. ent_of rr = (fst (hval s), k - w, n', t') \<and> (hb_p_'' s < hb_n_'' s \<longrightarrow> n' = snd (hval s))) \<and>
     t = s\<lparr>hb_p_'' := p'\<rparr>\<rbrace>"
    unfolding p'_def by (rule entry_head_correct[OF kw(1,2,7,8)]) (simp_all add: p g)
  have k1: "hb_k_'' ?s1 = of_nat k" "hb_w_'' ?s1 = of_nat w" "hb_h_'' ?s1 = of_nat H" "hb_l_'' ?s1 = of_nat L"
    using kw by simp_all
  have z1: "unat (hb_z_'' ?s1) = 2 ^ zb" and q1: "unat (hb_q_'' ?s1) = q" and i1: "hb_i_'' ?s1 = of_nat (rv k c)"
    and x1: "hb_x_'' ?s1.[0] = 0"
    using z q i x0 by simp_all
  show ?thesis
    unfolding huft_entry_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF eh])
    apply (clarsimp simp flip: p'_def)
    subgoal premises pr0 for rr
      apply (rule runs_to_weaken[OF entry_tail_correct[OF k1 kw(5-9) z1 z(2,3) q1 q(2) pv1 i1 i(2) x1, of rr]])
      subgoal premises pr for res t
      proof -
        have fr: "t = ?s1\<lparr>heap_huft_C := heap_huft_C t, hb_i_'' := hb_i_'' t, hb_h_'' := hb_h_'' t,
            hb_w_'' := hb_w_'' t\<rparr>"
          using pr[THEN conjunct2] by (elim conjE)
        have tfr: "t = s\<lparr>hb_p_'' := p', heap_huft_C := heap_huft_C t, hb_i_'' := hb_i_'' t, hb_h_'' := hb_h_'' t,
            hb_w_'' := hb_w_'' t\<rparr>"
          by (subst fr) simp
        obtain n' t' where e: "ent_of rr = (fst (hval s), k - w, n', t')" "hb_p_'' s < hb_n_'' s \<longrightarrow> n' = snd (hval s)"
          using pr0 by blast
        have pl: "pool_of t = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod 2 ^ (k - w) = rv k c div 2 ^ w)
            then Some (ent_of rr) else pool_of s x)"
          using pr[THEN conjunct2] unfolding pu by (elim conjE)
        have pl': "pool_of t = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod 2 ^ (k - w) = rv k c div 2 ^ w)
            then Some (fst (hval s), k - w, n', t') else pool_of s x)"
          using pl unfolding e(1) .
        have EX: "\<exists>e. fst e = fst (hval s) \<and> fst (snd e) = k - w \<and> (hb_p_'' s < hb_n_'' s \<longrightarrow> fst (snd (snd e)) = snd (hval s)) \<and>
            pool_of t = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod 2 ^ (k - w) = rv k c div 2 ^ w)
              then Some e else pool_of s x)"
        proof (rule exI[of _ "ent_of rr"], intro conjI)
          show "fst (ent_of rr) = fst (hval s)" "fst (snd (ent_of rr)) = k - w"
            using e(1) by simp_all
          show "hb_p_'' s < hb_n_'' s \<longrightarrow> fst (snd (snd (ent_of rr))) = snd (hval s)"
            using e by simp
        qed (rule pl)
        show ?thesis
          using pr[THEN conjunct2] unfolding pu bm pr[THEN conjunct1] of_nat_mult
          apply (elim conjE)
          apply (intro conjI)
              apply (assumption | rule tfr | use e(2) pl' in blast)+
          done
      qed
      done
    done
qed

subsection \<open>Entering a code\<close>

lemma unat_of_nat_less_2p32: "n < 2 ^ 32 \<Longrightarrow> unat (of_nat n :: 32 word) = n"
  by (simp add: unat_of_nat_eq)

lemma entry_step:
  assumes su: "bsetup ks G L V N s0"
    and tr: "trel ks G L V N s0 s TBL pth m used"
    and hk: "hb_k_'' s = of_nat (ks ! m)"
  shows "huft_entry' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> hb_k_'' t = hb_k_'' s \<and>
    (\<exists>pth'. brel ks G L V N s0 t TBL pth' (Suc m) used)\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and Ml: "length ks < 2 ^ 16"
    and fl: "hb_l_'' s0 = of_nat L" "hb_n_'' s0 = of_nat N" and N: "N \<le> 288"
    and sy: "\<forall>j < N. \<not> hb_v_'' s0.[j] < hb_s_'' s0 \<longrightarrow>
        IS_VALID(16 word) s0 (hb_e_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0)) \<and>
        IS_VALID(16 word) s0 (hb_d_'' s0 +\<^sub>p uint (hb_v_'' s0.[j] - hb_s_'' s0))"
    and Vd: "\<And>m'. V m' = hval (s0\<lparr>hb_p_'' := of_nat (min m' N)\<rparr>)"
    using su unfolding bsetup_def by blast+
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have ok: "hb.tabs_ok (pool_of s) TBL m" and sh: "hb.shape_ok TBL" and pa: "hb.paths_ok TBL m"
    and inh: "hb.inhabited TBL" and dj: "hb.disjoint TBL" and bd: "hb.bounded TBL"
    and rg: "hb.region TBL used" and po: "hb.path_ok pth TBL m" and co: "hb.closed_ok pth TBL m"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and hh: "hb_h_'' s = of_nat (length pth - 1)" and hw: "hb_w_'' s = of_nat ((length pth - 1) * L)"
    and hi: "m < hb.hb_c_sum \<longrightarrow> hb_i_'' s = of_nat (rv (hb.hb_k m) (hb.cv m))"
    and hx: "\<forall>h < length pth. hb_x_'' s.[h] = of_nat (rv (h * L) (tq (pth ! h))) \<and> hb_u_'' s.[h] = of_nat (tu (pth ! h))"
    and hp: "hb_p_'' s = of_nat (min m N)" and htt: "huft_t s = of_nat (tu (pth ! 0))"
    and tz0: "tz (pth ! 0) = L"
    and fr: "bframe s = bframe s0" and pfs: "pfr s0 s TBL used" and m: "m < hb.hb_c_sum"
    and cov: "hb.hb_k m \<le> td (last pth) + tz (last pth)"
    and hq: "unat (hb_q_'' s) = tu (last pth)" and hz: "unat (hb_z_'' s) = 2 ^ tz (last pth)"
    using tr unfolding trel_def bcore_def by blast+
  have hbt: "hbt_ok s TBL used"
    using tr unfolding trel_def bcore_def by blast
  define H where "H = length pth - 1"
  let ?Lt = "last pth"
  have pne: "pth \<noteq> []"
    using po by (simp add: hb.path_ok_def)
  have lp: "length pth = Suc H"
    using pne by (simp add: H_def)
  have tdL: "td ?Lt = H * L" and Lt: "?Lt \<in> TBL"
    using hb.td_last[OF po] by (simp_all add: H_def)
  have ptab: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * L \<and> hb.inQ (h * L) (tq (pth ! h)) m"
    using po m by (simp add: hb.path_ok_def)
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
    using sh Lt unfolding hb.shape_ok_def by blast+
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
  have hval_s: "hval s = V m"
    unfolding Vd hval_frame[OF fr] hp ..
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
      text \<open>The pool after filling.\<close>
      have pf: "pool_of t = hb.fill (pool_of s) ?Lt m e"
      proof (rule ext)
        fix x
        have cnd: "(x < 0x40000 \<and> (\<exists>j < 2 ^ tz ?Lt. x = tu ?Lt + j \<and>
            j mod 2 ^ (hb.hb_k m - H * L) = rv (hb.hb_k m) (hb.cv m) div 2 ^ (H * L))) \<longleftrightarrow>
          (\<exists>j < 2 ^ tz ?Lt. x = tu ?Lt + j \<and> prefix (hb.cv_bits m) (addr ?Lt j))"
        proof -
          have "(\<exists>j < 2 ^ tz ?Lt. x = tu ?Lt + j \<and> j mod 2 ^ (hb.hb_k m - H * L) = rv (hb.hb_k m) (hb.cv m) div 2 ^ (H * L)) \<longleftrightarrow>
            (\<exists>j < 2 ^ tz ?Lt. x = tu ?Lt + j \<and> prefix (hb.cv_bits m) (addr ?Lt j))"
            using hb.fill_match[OF Lin cov] tdL by simp
          moreover have "x < 0x40000" if "\<exists>j < 2 ^ tz ?Lt. x = tu ?Lt + j"
            using that rgL us by auto
          ultimately show ?thesis
            by blast
        qed
        show "pool_of t x = hb.fill (pool_of s) ?Lt m e x"
          unfolding pt hb.fill_def hval_s tdL by (rule if_cong[OF cnd]) simp_all
      qed
      have eok: "hb.ent_ok ?Lt m e"
      proof -
        have n99: "fst (V m) \<le> 16 \<Longrightarrow> fst (snd (snd e)) = snd (V m)"
        proof -
          assume f: "fst (V m) \<le> 16"
          have "m < N"
          proof (rule ccontr)
            assume "\<not> m < N"
            then have "hb_n_'' s \<le> hb_p_'' s"
              using pltn by (simp add: not_less)
            then have "fst (hval s) = 99"
              by (simp add: hval_def)
            then show False
              using f hval_s by simp
          qed
          then show ?thesis
            using ev(3) pltn hval_s by simp
        qed
        show ?thesis
          unfolding hb.ent_ok_def
          using ev(1,2) n99 hval_s tdL by (cases e) auto
      qed
      note fo = hb.fill_ok[OF ok sh pa inh dj bd po co m cov eok]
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
        using bd ptab[OF that] unfolding hb.bounded_def by auto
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
      note bo = hb.backup_ok[OF po co m _ h'H keep drop]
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
      have "brel ks G L V N s0 t TBL pth' (Suc m) used"
        unfolding brel_def bcore_def
      proof (intro conjI)
        show "hb.tabs_ok (pool_of t) TBL (Suc m)"
          unfolding pf by (rule fo(1))
        show "hb.paths_ok TBL (Suc m)"
          by (rule fo(2))
        show "hb.path_ok pth' TBL (Suc m)" "hb.closed_ok pth' TBL (Suc m)"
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
      qed (use sh inh dj bd rg us pvt tf pft hbt_t in simp_all)
      then show ?thesis
        using r tf by blast
    qed
    done
qed

subsection \<open>Making the tables for a code\<close>

lemma tables_step:
  assumes su: "bsetup ks G L V N s0"
    and br: "brel ks G L V N s0 s TBL pth m used"
    and hk: "hb_k_'' s = of_nat (ks ! m)" and m: "m < length ks"
    and aa: "unat a + 1 = code_seq.hb_x ks (ks ! m) - m"
  shows "huft_tables' a \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> hb_k_'' t = hb_k_'' s \<and>
    (\<exists>TBL' pth' used'. trel ks G L V N s0 t TBL' pth' m used')\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and Ml: "length ks < 2 ^ 16"
    and fl: "hb_l_'' s0 = of_nat L" "hb_g_'' s0 = of_nat G"
    and cb: "\<forall>k' < 17. unat (hb_c_'' s0.[k']) \<le> 2 ^ 16"
    and cnt: "\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k'"
    and few: "(code_seq.complete ks G \<and> length ks < 2 ^ Suc L) \<or> G \<le> 2 * L"
    using su unfolding bsetup_def by blast+
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have ok: "hb.tabs_ok (pool_of s) TBL m" and sh: "hb.shape_ok TBL" and pa: "hb.paths_ok TBL m"
    and inh: "hb.inhabited TBL" and dj: "hb.disjoint TBL" and bd: "hb.bounded TBL"
    and rg: "hb.region TBL used" and po: "hb.path_ok pth TBL m" and co: "hb.closed_ok pth TBL m"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and hh: "hb_h_'' s = of_nat (length pth - 1)" and hw: "hb_w_'' s = of_nat ((length pth - 1) * L)"
    and hi: "m < hb.hb_c_sum \<longrightarrow> hb_i_'' s = of_nat (rv (hb.hb_k m) (hb.cv m))"
    and hx: "\<forall>h < length pth. hb_x_'' s.[h] = of_nat (rv (h * L) (tq (pth ! h))) \<and> hb_u_'' s.[h] = of_nat (tu (pth ! h))"
    and hp: "hb_p_'' s = of_nat (min m N)" and htt: "huft_t s = of_nat (tu (pth ! 0))"
    and tz0: "tz (pth ! 0) = L"
    and fr: "bframe s = bframe s0" and pf: "pfr s0 s TBL used"
    and q8: "m < hb.hb_c_sum \<and> hb.hb_k m \<le> (length pth - 1) * L + L \<longrightarrow>
       unat (hb_q_'' s) = tu (last pth) \<and> unat (hb_z_'' s) = 2 ^ tz (last pth)"
    using br unfolding brel_def bcore_def by blast+
  define H where "H = length pth - 1"
  let ?Lt = "last pth"
  have pne: "pth \<noteq> []"
    using po by (simp add: hb.path_ok_def)
  have lp: "length pth = Suc H"
    using pne by (simp add: H_def)
  have tdL: "td ?Lt = H * L" and Lt: "?Lt \<in> TBL"
    using hb.td_last[OF po] by (simp_all add: H_def)
  have ptab: "\<And>h. h < length pth \<Longrightarrow> pth ! h \<in> TBL \<and> td (pth ! h) = h * L \<and> hb.inQ (h * L) (tq (pth ! h)) m"
    using po m by (simp add: hb.path_ok_def)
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
  have tzb: "1 \<le> tz ?Lt" "tz ?Lt \<le> L"
    using sh bd Lt unfolding hb.shape_ok_def hb.bounded_def by blast+
  have rgL: "tu ?Lt + 2 ^ tz ?Lt \<le> Suc used"
    using rg Lt unfolding hb.region_def by blast
  have shL: "hb.hb_k m \<le> td ?Lt + tz ?Lt \<or> tz ?Lt = L"
    using sh Lt Lin unfolding hb.shape_ok_def by blast
  have sel: "hb_l_'' s = of_nat L" "hb_g_'' s = of_nat G" "hb_c_'' s = hb_c_'' s0"
    using bframe_sel[OF fr] fl by simp_all
  have l16: "L \<le> 16"
    by (rule hb.l16)
  define cc where "cc = (\<lambda>k'. if k' < 17 then unat (hb_c_'' s.[k']) else 0)"
  have c1: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' s.[k']) = cc k'" and c2: "\<And>k'. cc k' \<le> 2 ^ 16"
    using cb sel(3) by (simp_all add: cc_def)
  have kle: "int (hb.hb_k m) \<le> (int H + 2) * int L"
  proof (cases "td ?Lt + L < hb.hb_k m")
    case True
    have "hb.hb_k m \<le> td ?Lt + 2 * L"
      by (rule hb.nojump[OF pa po co m True few])
    then have "hb.hb_k m \<le> H * L + 2 * L"
      using tdL by simp
    then have "int (hb.hb_k m) \<le> int (H * L + 2 * L)"
      by (simp only: of_nat_le_iff)
    then show ?thesis
      by (simp add: algebra_simps)
  next
    case False
    then have "hb.hb_k m \<le> H * L + L"
      using tdL by simp
    then have "int (hb.hb_k m) \<le> int (H * L + L)"
      by (simp only: of_nat_le_iff)
    then show ?thesis
      by (simp add: algebra_simps)
  qed
  have ua: "unat a < 2 ^ 16"
    using aa hb.hb_x_le[of "hb.hb_k m"] Ml by simp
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
  have eqi: "(int H + 1) * int L = int (Suc H * L)"
    by (simp add: algebra_simps)
  have par: "unat (hb_u_'' s.[nat (int H)]) + 2 ^ L \<le> used + 1"
    if "int (hb.hb_k m) > (int H + 1) * int L" "0 \<le> int H"
  proof -
    have "Suc H * L < hb.hb_k m"
      using that(1) unfolding eqi of_nat_less_iff .
    then have "td ?Lt + L < hb.hb_k m"
      using tdL by simp
    then have "tz ?Lt = L"
      using shL tzb by auto
    then show ?thesis
      using hu_last rgL by simp
  qed
  have ii: "unat (hb_i_'' s) < 2 ^ nat ((int H + 1) * int L)"
    if "int (hb.hb_k m) > (int H + 1) * int L" "0 \<le> int H"
  proof -
    have "Suc H * L < hb.hb_k m"
      using that(1) unfolding eqi of_nat_less_iff .
    then have "td ?Lt + L < hb.hb_k m"
      using tdL by simp
    then have "rv (hb.hb_k m) (hb.cv m) < 2 ^ (td ?Lt + L)"
      using hb.newtab_first(5)[OF pa po co m _ refl refl] by blast
    then show ?thesis
      using hi'(2) tdL unfolding eqi nat_int by (simp add: algebra_simps)
  qed
  have cpl: "hb.complete" and bud: "unat (huft_used_'' s0) + tb hb.hb_c_sum G L \<le> 0x3FFFF"
    using su unfolding bsetup_def by blast+
  have pfin: "finite TBL" and psum: "used = unat (huft_used_'' s0) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1)"
    and pdist: "\<forall>T\<in>TBL. \<forall>T'\<in>TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
    and ptg: "\<forall>T\<in>TBL. td T + tz T \<le> unat (hb_g_'' s0)"
    using pf unfolding pfr_def by blast+
  have g0: "unat (hb_g_'' s0) = G"
    using fl(2) G16 by (simp add: unat_of_nat_eq)
  define d0 where "d0 = Suc H * L"
  define zb0 where "zb0 = tsize cc d0 (min (G - d0) L) (hb.hb_k m) (unat a)"
  define q0 where "q0 = hb.cv_pos m div 2 ^ (G - d0)"
  define T0n where "T0n = (used + 2, d0, q0, zb0)"
  have NF: "finite (insert T0n TBL) \<and> T0n \<notin> TBL \<and>
      (\<forall>T\<in>insert T0n TBL. \<forall>T'\<in>insert T0n TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T') \<and>
      (\<forall>T\<in>insert T0n TBL. td T + tz T \<le> G) \<and> used + 1 + 2 ^ zb0 \<le> 0x3FFFF" if dk: "d0 < hb.hb_k m"
  proof -
    have deep': "td ?Lt + L < hb.hb_k m"
      using dk tdL by (simp add: d0_def)
    have nj: "hb.hb_k m \<le> td ?Lt + 2 * L"
      by (rule hb.nojump[OF pa po co m deep' few])
    have zbm: "zb0 \<le> max (min (G - d0) L) (hb.hb_k m - d0)"
      unfolding zb0_def using tsize_bounds by blast
    have kd: "hb.hb_k m - d0 \<le> L" "hb.hb_k m - d0 \<le> G - d0"
      using nj tdL km by (simp_all add: d0_def)
    have zbL: "zb0 \<le> L" and zbG: "d0 + zb0 \<le> G"
      using zbm kd dk km by auto
    have inq: "hb.inQ d0 q0 m"
      unfolding hb.inQ_def q0_def using m dk by simp
    have nd: "\<forall>T\<in>TBL. \<not> (td T = d0 \<and> tq T = q0)"
    proof (intro ballI notI)
      fix T assume T: "T \<in> TBL" "td T = d0 \<and> tq T = q0"
      then have iT: "hb.inQ (td T) (tq T) m"
        using inq by simp
      show False
      proof (cases "T \<in> set pth")
        case True
        then obtain h where h: "h < length pth" "T = pth ! h"
          by (auto simp: in_set_conv_nth)
        then have "td T = h * L"
          using ptab by blast
        moreover have "h \<le> H"
          using h lp by simp
        ultimately have "td T \<le> H * L"
          by simp
        then show False
          using T(2) hb.l_pos by (simp add: d0_def)
      next
        case False
        then show False
          using co T(1) iT unfolding hb.closed_ok_def by blast
      qed
    qed
    have nin: "T0n \<notin> TBL"
      using nd by (auto simp: T0n_def)
    have dist': "\<forall>T\<in>insert T0n TBL. \<forall>T'\<in>insert T0n TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
    proof (intro ballI impI)
      fix T T' assume a: "T \<in> insert T0n TBL" "T' \<in> insert T0n TBL" "td T = td T' \<and> tq T = tq T'"
      show "T = T'"
      proof (cases "T = T0n")
        case True
        then show ?thesis
          using a nd by (cases "T' = T0n") (auto simp: T0n_def)
      next
        case False
        then show ?thesis
          using a nd pdist by (cases "T' = T0n") (auto simp: T0n_def)
      qed
    qed
    have tg': "\<forall>T\<in>insert T0n TBL. td T + tz T \<le> G"
      using ptg g0 zbG by (auto simp: T0n_def)
    have bnd: "(\<Sum>T\<in>insert T0n TBL. (2::nat) ^ tz T + 1) \<le> tb hb.hb_c_sum G L"
    proof (rule hb.tab_budget[OF cpl hb.l_pos])
      show "finite (insert T0n TBL)"
        using pfin by simp
      show "\<forall>T\<in>insert T0n TBL. \<forall>T'\<in>insert T0n TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
        by (rule dist')
      show "\<forall>T\<in>insert T0n TBL. L dvd td T"
        using sh unfolding hb.shape_ok_def by (auto simp: T0n_def d0_def)
      show "\<forall>T\<in>insert T0n TBL. tz T \<le> L"
        using bd zbL unfolding hb.bounded_def by (auto simp: T0n_def)
      show "\<forall>T\<in>insert T0n TBL. 0 < td T \<longrightarrow> td T + tz T \<le> G"
        using tg' by blast
      show "\<forall>T\<in>insert T0n TBL. 0 < td T \<longrightarrow> (\<exists>m. hb.inQ (td T) (tq T) m)"
        using inh inq unfolding hb.inhabited_def by (auto simp: T0n_def)
      show "\<forall>T\<in>insert T0n TBL. td T = 0 \<longrightarrow> tq T = 0"
        using bd hb.l_pos unfolding hb.bounded_def by (auto simp: T0n_def d0_def)
    qed
    have "(\<Sum>T\<in>insert T0n TBL. (2::nat) ^ tz T + 1) = (2 ^ zb0 + 1) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1)"
      using pfin nin by (simp add: T0n_def)
    then have "used + 1 + 2 ^ zb0 \<le> 0x3FFFF"
      using bnd psum bud by simp
    then show ?thesis
      using pfin nin dist' tg' by simp
  qed
  have fitf: "used + 1 + 2 ^ tsize cc (nat ((int H + 1) * int L)) (min (G - nat ((int H + 1) * int L)) L) (hb.hb_k m) (unat a)
      \<le> 0x3FFFF" if a: "nat ((int H + 1) * int L) < hb.hb_k m"
  proof -
    have dn: "nat ((int H + 1) * int L) = d0"
      unfolding d0_def by (metis eqi nat_int)
    show ?thesis
      using NF[OF a[unfolded dn]] unfolding dn zb0_def[symmetric] by blast
  qed
  have hbt: "hbt_ok s TBL used"
    using br unfolding brel_def bcore_def by blast
  note tc = huft_tables'_correct[where H = "int H" and L = L and k = "hb.hb_k m" and G = G and cc = cc and used = used
      and a = a, OF _ _ sel(1) hk _ _ hb.l_pos l16 _ kle sel(2) _ G16 c1 c2 us(1) pv par ii ua us(2) fitf]
  show ?thesis
    apply (rule runs_to_weaken[OF tc])
    subgoal using hh by (simp add: H_def)
    subgoal using hw by (simp add: H_def)
    subgoal by simp
    subgoal using H16 by simp
    subgoal using km G16 by simp
    subgoal using km by simp
    apply assumption+
    subgoal by simp
    subgoal using hbt by (simp add: hbt_ok_def)
    subgoal using su bframe_sel[OF fr] unfolding bsetup_def by simp
    subgoal premises pr for r t
    proof -
      define d' where "d' = Suc H * L"
      have dn: "nat ((int H + 1) * int L) = d'"
        unfolding d'_def by (metis eqi nat_int)
      have dtd: "d' = td ?Lt + L"
        using tdL by (simp add: d'_def)
      have hk_t: "hb_k_'' t = hb_k_'' s" if "t = s"
        using that by simp
      show ?thesis
      proof -
        have r0: "r = Result 0" and nd: "\<not> d' < hb.hb_k m \<Longrightarrow> t = s"
          and dn': "d' < hb.hb_k m \<Longrightarrow> newtab s t (int H) L (tsize cc d' (min (G - d') L) (hb.hb_k m) (unat a)) used
             (unat (hb_u_'' s.[nat (int H)]) + unat (hb_i_'' s) div 2 ^ nat (int H * int L))"
          using pr unfolding dn by auto
        show ?thesis
        proof (cases "d' < hb.hb_k m")
          case False
          then have ts: "t = s"
            by (rule nd)
          have cv: "hb.hb_k m \<le> td ?Lt + tz ?Lt"
            using shL False dtd by auto
          have bc: "bcore ks G L V N s TBL pth m used"
            using br unfolding brel_def by blast
          have "hb.hb_k m \<le> (length pth - 1) * L + L"
            using False lp by (simp add: d'_def)
          then have "unat (hb_q_'' s) = tu ?Lt \<and> unat (hb_z_'' s) = 2 ^ tz ?Lt"
            using q8 m by blast
          then have "trel ks G L V N s0 s TBL pth m used"
            unfolding trel_def using bc fr pf m cv by blast
          then show ?thesis
            using r0 ts by blast
        next
          case deep: True
          define zb where "zb = tsize cc d' (min (G - d') L) (hb.hb_k m) (unat a)"
          define q' where "q' = hb.cv_pos m div 2 ^ (G - d')"
          define jp where "jp = rv (hb.hb_k m) (hb.cv m) div 2 ^ td ?Lt"
          define Tn where "Tn = (used + 2, d', q', zb)"
          have deep': "td ?Lt + L < hb.hb_k m"
            using deep dtd by simp
          have H14: "Suc H < 16"
          proof -
            have "Suc H \<le> d'"
              using mult_le_mono2[OF hb.l_pos, of "Suc H"] unfolding d'_def by simp
            then show ?thesis
              using deep km G16 by linarith
          qed
          have nt: "newtab s t (int H) L zb used (tu ?Lt + jp)"
          proof -
            have "unat (hb_u_'' s.[nat (int H)]) + unat (hb_i_'' s) div 2 ^ nat (int H * int L) = tu ?Lt + jp"
              using hu_last hi'(2) tdL by (simp add: jp_def nat_mult_distrib)
            then show ?thesis
              using dn'[OF deep] by (simp add: zb_def)
          qed
          have n1: "hb_h_'' t = word_of_int (int H + 1)" "hb_w_'' t = of_nat (nat ((int H + 1) * int L))"
            "unat (hb_z_'' t) = 2 ^ zb" "unat (hb_q_'' t) = used + 2" "unat (huft_used_'' t) = used + 1 + 2 ^ zb"
            "used + 1 + 2 ^ zb \<le> 0x3FFFF"
            "hb_u_'' t = Arrays.update (hb_u_'' s) (nat (int H + 1)) (of_nat (used + 2))"
            "huft_t t = huft_t s" "hb_x_'' t = Arrays.update (hb_x_'' s) (nat (int H + 1)) (hb_i_'' s)"
            "\<exists>n. pool_of t (tu ?Lt + jp) = Some (16 + zb, L, n, used + 2)"
            "\<forall>x. x \<noteq> used + 1 \<and> x \<noteq> tu ?Lt + jp \<and> x \<noteq> unat (hb_t_'' s) \<longrightarrow> pool_of t x = pool_of s x"
            "tab_erase t = tab_erase s" "pool_valid t" "unat (hb_t_'' t) = used + 1"
            using nt unfolding newtab_def by simp_all
          obtain nn where n10: "pool_of t (tu ?Lt + jp) = Some (16 + zb, L, nn, used + 2)"
            using n1(10) by blast
          have te: "hb_i_'' t = hb_i_'' s" "hb_p_'' t = hb_p_'' s" "hb_k_'' t = hb_k_'' s"
            using arg_cong[OF n1(12), of hb_i_''] arg_cong[OF n1(12), of hb_p_''] arg_cong[OF n1(12), of hb_k_'']
            by (simp_all add: tab_erase_def)
          have frt: "bframe t = bframe s0"
            using bframe_tab_erase[OF n1(12) te] fr by simp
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
          note jp = hb.newtab_ptr[OF pa po co sh bd m deep' refl, folded jp_def dtd]
          note nf = hb.newtab_first[OF pa po co m deep' refl refl, folded dtd q'_def]
          have deep2: "td ?Lt + tz ?Lt < hb.hb_k m"
            using deep' tzb by simp
          have nj: "hb.hb_k m \<le> td ?Lt + 2 * L"
            by (rule hb.nojump[OF pa po co m deep' few])
          note no = hb.newtab_ok[OF ok sh pa inh dj bd rg po co m deep2 nj dtd q'_def
              refl _ zbeq jp, where pl' = "pool_of t" and n = nn, folded Tn_def]
          have a1: "unat a + 1 = hb.hb_x (hb.hb_k m) - m"
            by (rule aa)
          have pl1: "pool_of t (tu T + j) = pool_of s (tu T + j)"
            if "T \<in> TBL" "j < 2 ^ tz T" "tu T + j \<noteq> tu ?Lt + jp" for T j
          proof -
            have "tu T + j \<le> used"
              using rg that(1,2) unfolding hb.region_def by fastforce
            moreover have "tu T + j \<noteq> unat (hb_t_'' s)"
              using hbt that(1,2) unfolding hbt_ok_def by fastforce
            ultimately show ?thesis
              using n1(11) that(3) by simp
          qed
          note no' = no[OF a1 pl1 n10 G16]
          have cover: "hb.hb_k m \<le> d' + zb"
            using no'(10) .
          have lp': "length (pth @ [Tn]) = Suc (Suc H)"
            using lp by simp
          have idx: "nat (int H + 1) = Suc H"
            by simp
          have rvn: "hb_i_'' s = of_nat (rv (Suc H * L) q')"
            using hi'(1) nf(4) dtd tdL by (simp add: d'_def q'_def)
          have pft: "pfr s0 t (insert Tn TBL) (used + 1 + 2 ^ zb)"
          proof -
            have u0: "unat (huft_used_'' s0) \<le> used" "unat (huft_used_'' s0) < tu ?Lt"
              "\<forall>T\<in>TBL. unat (huft_used_'' s0) < tu T"
              "\<forall>x \<le> unat (huft_used_'' s0). pool_of s x = pool_of s0 x"
              using pf Lt unfolding pfr_def by blast+
            have u1: "hb_t_'' s \<noteq> 0 \<longrightarrow> unat (huft_used_'' s0) < unat (hb_t_'' s)"
              using pf unfolding pfr_def by blast
            have "pool_of t x = pool_of s x" if "x \<le> unat (huft_used_'' s0)" for x
            proof -
              have "x \<noteq> used + 1" "x \<noteq> tu ?Lt + jp" "x \<noteq> unat (hb_t_'' s)"
                using that u0(1,2) u1 hbt by (auto simp: hbt_ok_def)
              then show ?thesis
                using n1(11) by blast
            qed
            moreover have TnT: "Tn = T0n"
              unfolding Tn_def T0n_def d'_def d0_def zb_def zb0_def q'_def q0_def ..
            moreover have dk0: "d0 < hb.hb_k m"
              using deep unfolding d'_def d0_def .
            ultimately have pp: "\<forall>x \<le> unat (huft_used_'' s0). pool_of t x = pool_of s0 x"
              using u0(4) by simp
            note NFc = NF[OF dk0, folded TnT]
            have NFt1: "finite (insert Tn TBL)"
              using NFc by (elim conjE) assumption
            have NFt2: "Tn \<notin> TBL"
              using NFc by (elim conjE) assumption
            have NFt3: "\<forall>T\<in>insert Tn TBL. \<forall>T'\<in>insert Tn TBL. td T = td T' \<and> tq T = tq T' \<longrightarrow> T = T'"
              using NFc by (elim conjE) assumption
            have NFt4: "\<forall>T\<in>insert Tn TBL. td T + tz T \<le> G"
              using NFc by (elim conjE) assumption
            note NFt = NFt1 NFt2 NFt3 NFt4
            have sumI: "(\<Sum>T\<in>insert Tn TBL. (2::nat) ^ tz T + 1) = (2 ^ zb + 1) + (\<Sum>T\<in>TBL. (2::nat) ^ tz T + 1)"
              using pfin NFt(2) by (simp add: Tn_def)
            show ?thesis
              unfolding pfr_def
            proof (intro conjI)
              show "used + 1 + 2 ^ zb = unat (huft_used_'' s0) + (\<Sum>T\<in>insert Tn TBL. (2::nat) ^ tz T + 1)"
                using sumI psum by simp
              show "\<forall>T\<in>insert Tn TBL. td T + tz T \<le> unat (hb_g_'' s0)"
                using NFt(4) g0 by simp
            qed (use u0 pp NFt n1(14) in \<open>simp_all add: Tn_def\<close>)
          qed
          have hbt_t: "hbt_ok t (insert Tn TBL) (used + 1 + 2 ^ zb)"
            unfolding hbt_ok_def
          proof (intro conjI ballI)
            show "hb_t_'' t \<noteq> 0"
            proof
              assume "hb_t_'' t = 0"
              then show False
                using n1(14) by simp
            qed
            show "unat (hb_t_'' t) \<le> used + 1 + 2 ^ zb"
              using n1(14) by simp
            fix T assume T: "T \<in> insert Tn TBL"
            show "\<not> (tu T \<le> unat (hb_t_'' t) \<and> unat (hb_t_'' t) < tu T + 2 ^ tz T)"
            proof (cases "T = Tn")
              case True
              then show ?thesis
                using n1(14) by (simp add: Tn_def)
            next
              case False
              then have "T \<in> TBL"
                using T by simp
              then have "tu T + 2 ^ tz T \<le> Suc used"
                using rg unfolding hb.region_def by blast
              then show ?thesis
                using n1(14) by simp
            qed
          qed
          have "trel ks G L V N s0 t (insert Tn TBL) (pth @ [Tn]) m (used + 1 + 2 ^ zb)"
            unfolding trel_def bcore_def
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
            show "unat (hb_q_'' t) = tu (last (pth @ [Tn]))" "unat (hb_z_'' t) = 2 ^ tz (last (pth @ [Tn]))"
              using n1(3,4) by (simp_all add: Tn_def)
            show "hb.hb_k m \<le> td (last (pth @ [Tn])) + tz (last (pth @ [Tn]))"
              using cover by (simp add: Tn_def)
            show "hb_h_'' t = of_nat (length (pth @ [Tn]) - 1)"
              using n1(1) lp by simp
            show "hb_w_'' t = of_nat ((length (pth @ [Tn]) - 1) * L)"
              using n1(2) lp' dn by (simp add: d'_def)
          qed (solves \<open>simp add: no' n1 te hi hp frt m pft hbt_t\<close> | (insert no' n1 te hi hp frt m pft hbt_t, simp))+
          then show ?thesis
            using r0 te by blast
        qed
      qed
    qed
    done
qed

lemma root_step:
  assumes su: "bsetup ks G L V N s0"
    and b0: "brel0 s0 s L used"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and aa: "unat a + 1 = code_seq.hb_x ks (ks ! 0)"
  shows "huft_tables' a \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> hb_k_'' t = hb_k_'' s \<and>
    (\<exists>TBL' pth' used'. trel ks G L V N s0 t TBL' pth' 0 used')\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and Ml: "length ks < 2 ^ 16"
    and fl: "hb_l_'' s0 = of_nat L" "hb_g_'' s0 = of_nat G"
    and cb: "\<forall>k' < 17. unat (hb_c_'' s0.[k']) \<le> 2 ^ 16"
    and cnt: "\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k'"
    and M0: "0 < length ks" and k0: "ks ! 0 \<le> L" and LG: "L \<le> G" and Gk: "\<exists>m < length ks. ks ! m = G"
    and k8: "L \<le> ks ! 0 + 8"
    using su unfolding bsetup_def by blast+
  interpret hb: huft_tables ks G L V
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
  have bud: "unat (huft_used_'' s0) + tb hb.hb_c_sum G L \<le> 0x3FFFF"
    using su unfolding bsetup_def by blast
  have ue: "used = unat (huft_used_'' s0)"
    using pf unfolding pfr_def by simp
  have g0: "unat (hb_g_'' s0) = G"
    using fl(2) G16 by (simp add: unat_of_nat_eq)
  have fitr: "used + 1 + 2 ^ tsize cc (nat ((- 1 + 1) * int L)) (min (G - nat ((- 1 + 1) * int L)) L) (hb.hb_k 0) (unat a)
      \<le> 0x3FFFF" if "nat ((- 1 + 1) * int L) < hb.hb_k 0"
  proof -
    have "tsize cc 0 (min (G - 0) L) (hb.hb_k 0) (unat a) \<le> max (min (G - 0) L) (hb.hb_k 0 - 0)"
      using tsize_bounds by blast
    then have zl: "tsize cc 0 (min (G - 0) L) (hb.hb_k 0) (unat a) \<le> L"
      using k0 by simp
    have "(2::nat) ^ tsize cc 0 (min (G - 0) L) (hb.hb_k 0) (unat a) \<le> 2 ^ L"
      by (rule power_increasing[OF zl]) simp
    moreover have "2 ^ L + 1 \<le> tb hb.hb_c_sum G L"
      by (simp add: tb_def)
    moreover have "nat ((- 1 + 1) * int L) = 0"
      by simp
    ultimately show ?thesis
      using bud ue by (simp only:)
  qed
  note tc = huft_tables'_correct[where H = "-1" and L = L and k = "hb.hb_k 0" and G = G and cc = cc and used = used
      and a = a, OF _ _ sel(1) hk _ _ hb.l_pos hb.l16 _ _ sel(2) _ G16 c1 c2 us(1) pv _ _ ua us(2) fitr]
  show ?thesis
    apply (rule runs_to_weaken[OF tc])
    subgoal using hh by simp
    subgoal using hw by simp
    subgoal by simp
    subgoal by simp
    subgoal using km G16 by simp
    subgoal using k0 by simp
    subgoal using km by simp
    apply assumption+
    subgoal by simp
    subgoal by simp
    subgoal by assumption
    subgoal using ht0 by simp
    subgoal by simp
    subgoal using su bframe_sel[OF fr] unfolding bsetup_def by simp
    subgoal premises pr for r t
    proof -
      define zb where "zb = tsize cc 0 (min G L) (hb.hb_k 0) (unat a)"
      have r0: "r = Result 0" and nt: "newtab s t (- 1) L zb used
          (unat (hb_u_'' s.[nat (- 1)]) + unat (hb_i_'' s) div 2 ^ nat (- 1 * int L))"
        using pr km unfolding zb_def by auto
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
      define T0 where "T0 = (used + 2, 0::nat, 0::nat, L)"
      note ro = hb.root_ok[OF M0 _ k8, of "used + 2", folded T0_def]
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
      have "trel ks G L V N s0 t {T0} [T0] 0 (used + 1 + 2 ^ L)"
        unfolding trel_def bcore_def
      proof (intro conjI)
        show "hb.region {T0} (used + 1 + 2 ^ L)"
          using ro(7) by simp
        show "huft_t t = of_nat (tu ([T0] ! 0))"
          using word_of_unat[OF n1(8)] by (simp add: T0_def)
        show "0 < hb.hb_c_sum \<longrightarrow> hb_i_'' t = of_nat (rv (hb.hb_k 0) (hb.cv 0))"
          using te hi hb.cv_0[OF M0] by simp
        show "\<forall>h < length [T0]. hb_x_'' t.[h] = of_nat (rv (h * L) (tq ([T0] ! h))) \<and>
            hb_u_'' t.[h] = of_nat (tu ([T0] ! h))"
          using n1(7,9) x0 by (simp add: T0_def)
      qed (use ro n1 te hp frt M0 km k0 pft hbt_t in \<open>simp_all add: T0_def\<close>)
      then show ?thesis
        using r0 te by blast
    qed
    done
qed

subsection \<open>One code\<close>

definition binv :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow>
    nat \<Rightarrow> bool" where
  "binv ks G L V N s0 y m \<longleftrightarrow> (m = 0 \<and> (\<exists>used. brel0 s0 y L used)) \<or>
     (\<exists>TBL pth used. brel ks G L V N s0 y TBL pth m used)"

lemma code_step:
  assumes su: "bsetup ks G L V N s0"
    and bi: "binv ks G L V N s0 s m"
    and hk: "hb_k_'' s = of_nat (ks ! m)" and m: "m < length ks"
    and aa: "unat a = code_seq.hb_x ks (ks ! m) - m"
  shows "(do {
      a \<leftarrow> return (a - 1);
      r \<leftarrow> liftE (huft_tables' a);
      unless (r = 0) (throw r);
      liftE (do { ret \<leftarrow> huft_entry'; return a })
    } :: (int, 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (a - 1) \<and> hb_k_'' t = hb_k_'' s \<and> binv ks G L V N s0 t (Suc m)\<rbrace>"
proof -
  have ht: "huft_tables ks G L"
    using su unfolding bsetup_def by blast
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have ml: "m < hb.hb_x (hb.hb_k m)"
    using hb.hb_k_le_iff[OF m, of "hb.hb_k m"] by simp
  have a0: "a \<noteq> 0"
    using aa ml by auto
  have ua: "unat (a - 1) + 1 = hb.hb_x (hb.hb_k m) - m"
    using a0 aa ml by (simp add: unat_minus_one)
  have TS: "huft_tables' (a - 1) \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> hb_k_'' t = hb_k_'' s \<and>
      (\<exists>TBL' pth' used'. trel ks G L V N s0 t TBL' pth' m used')\<rbrace>"
  proof (cases "\<exists>TBL pth used. brel ks G L V N s0 s TBL pth m used")
    case True
    then obtain TBL pth used where br: "brel ks G L V N s0 s TBL pth m used"
      by blast
    show ?thesis
      by (rule tables_step[OF su br hk m ua])
  next
    case False
    then obtain used where m0: "m = 0" and b0: "brel0 s0 s L used"
      using bi unfolding binv_def by blast
    show ?thesis
      using root_step[OF su b0 hk[unfolded m0]] ua m0 by simp
  qed
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF TS])
    subgoal premises p for r t
    proof -
      obtain TBL pth used where tr: "trel ks G L V N s0 t TBL pth m used" and r0: "r = Result 0"
        and kt: "hb_k_'' t = hb_k_'' s"
        using p by blast
      have hk': "hb_k_'' t = of_nat (ks ! m)"
        using kt hk by simp
      show ?thesis
        unfolding r0
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF entry_step[OF su tr hk']])
        using kt unfolding binv_def by auto
    qed
    done
qed

subsection \<open>The codes of one length\<close>

lemma inner_loop:
  assumes su: "bsetup ks G L V N s0"
    and k: "1 \<le> k" "k \<le> G"
    and hk: "hb_k_'' s = of_nat k"
    and bi: "binv ks G L V N s0 s (code_seq.hb_x ks (k - 1))"
    and a0: "unat a0 = code_seq.hb_c ks k"
  shows "(whileLoop (\<lambda>a s. a \<noteq> 0)
      (\<lambda>a. do {
         a \<leftarrow> return (a - 1);
         r \<leftarrow> liftE (huft_tables' a);
         unless (r = 0) (throw r);
         liftE (do { ret \<leftarrow> huft_entry'; return a })
       }) a0 :: (int, 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>v. r = Result v \<and> hb_k_'' t = hb_k_'' s \<and> binv ks G L V N s0 t (code_seq.hb_x ks k)\<rbrace>"
proof -
  have ht: "huft_tables ks G L"
    using su unfolding bsetup_def by blast
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have ltk: "hb.hb_x k = hb.hb_x (k - 1) + hb.hb_c k"
    using hb.hb_x_hb_c[of "k - 1"] k by simp
  define LI where "LI = (\<lambda>(r :: (int option, 32 word) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r \<noteq> Exn e) \<and>
    (\<forall>a. r = Result a \<longrightarrow> hb_k_'' t = hb_k_'' s \<and> unat a \<le> hb.hb_c k \<and>
       binv ks G L V N s0 t (hb.hb_x k - unat a)))"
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
        and bt: "binv ks G L V N s0 t (hb.hb_x k - unat a)"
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
      note cs = code_step[OF su bt[folded m_def] hkt mM aa]
      show ?thesis
        apply (rule runs_to_weaken[OF cs])
        subgoal premises q for r u
        proof -
          have "unat (a - 1) = unat a - 1"
            using a by (simp add: unat_minus_one)
          moreover have "Suc m = hb.hb_x k - (unat a - 1)"
            using ua al mlt ltk by (simp add: m_def)
          ultimately show ?thesis
            using q kt al ua unfolding LI_def by auto
        qed
        done
    qed
    done
qed

subsection \<open>The loop over the code lengths\<close>

lemma binv_frame: "binv ks G L V N s0 y m \<Longrightarrow> bframe y = bframe s0"
  unfolding binv_def brel0_def brel_def by blast

lemma binv_hbk_upd: "binv ks G L V N s0 y m \<Longrightarrow> binv ks G L V N s0 (hb_k_''_update f y) m"
proof -
  have p: "pool_of (hb_k_''_update f y) = pool_of y"
    by (rule pool_of_cong) simp_all
  assume "binv ks G L V N s0 y m"
  then show ?thesis
    unfolding binv_def brel0_def brel_def bcore_def pool_valid_def pfr_def hbt_ok_def p by simp
qed

lemma outer_loop:
  assumes su: "bsetup ks G L V N s0"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and bi: "binv ks G L V N s0 s 0"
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
    \<lbrace>\<lambda>r t. r = Result () \<and> binv ks G L V N s0 t (length ks)\<rbrace>"
proof -
  have ht: "huft_tables ks G L" and G16: "G \<le> 16" and fl: "hb_g_'' s0 = of_nat G"
    and cnt: "\<forall>k'. 1 \<le> k' \<longrightarrow> k' < 17 \<longrightarrow> unat (hb_c_'' s0.[k']) = code_seq.hb_c ks k'"
    and M0: "0 < length ks"
    using su unfolding bsetup_def by blast+
  interpret hb: huft_tables ks G L V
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
    (\<forall>e. r \<noteq> Exn e) \<and>
    (\<forall>v. r = Result v \<longrightarrow> (\<exists>k. hb_k_'' t = of_nat k \<and> hb.hb_k 0 \<le> k \<and> k \<le> Suc G \<and>
       binv ks G L V N s0 t (hb.hb_x (k - 1)))))"
  have sk: "sint (of_nat k :: 32 signed word) = int k" if "k \<le> 17" for k
    using that by (simp add: sint_of_nat_small)
  have cond: "(hb_k_'' t \<le>s hb_g_'' t) \<longleftrightarrow> k \<le> G"
    if "hb_k_'' t = of_nat k" "k \<le> Suc G" "binv ks G L V N s0 t m" for t k m
  proof -
    have "hb_g_'' t = of_nat G"
      using bframe_sel(2)[OF binv_frame[OF that(3)]] fl by simp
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
        and bt: "binv ks G L V N s0 t (hb.hb_x (k - 1))"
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
        and bt: "binv ks G L V N s0 t (hb.hb_x (k - 1))"
        using p unfolding LI_def by blast
      have kG: "k \<le> G"
        using cond[OF kt(1,3) bt] p(1) by simp
      have k1: "1 \<le> k"
        using kt(2) k0 by simp
      have hct: "hb_c_'' t = hb_c_'' s0"
        using bframe_sel(3)[OF binv_frame[OF bt]] .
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
        apply (rule runs_to_weaken[OF inner_loop[OF su k1 kG kt(1) bt a0]])
        subgoal premises q for r u
        proof (cases "r = Exn 3")
          case True
          then show ?thesis
            using q by simp
        next
          case False
          then obtain v where rv: "r = Result v" and ku: "hb_k_'' u = hb_k_'' t"
            and bu: "binv ks G L V N s0 u (hb.hb_x k)"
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
            using ku kt kG binv_hbk_upd[OF bu] apply simp
            using ms2 skt kG by simp_all
        qed
        done
    qed
    done
qed

end

end
