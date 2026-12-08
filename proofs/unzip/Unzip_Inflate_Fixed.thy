theory Unzip_Inflate_Fixed
  imports Unzip_Inflate_Codes
begin

section \<open>Blocks with fixed Huffman codes\<close>

subsection \<open>Filling the code length array\<close>

definition afill :: "32 word['n::finite] \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> 32 word['n]" where
  "afill a lo hi v = fold (\<lambda>k a. Arrays.update a k v) [lo..<hi] a"

lemma afill_same [simp]: "afill a lo lo v = a"
  by (simp add: afill_def)

lemma afill_Suc: "lo \<le> n \<Longrightarrow> afill a lo (Suc n) v = Arrays.update (afill a lo n v) n v"
  by (simp add: afill_def)

lemma aview_afill:
  "hi \<le> CARD('n) \<Longrightarrow>
     aview (afill (a :: 32 word['n::finite]) lo hi v) k = (if lo \<le> k \<and> k < hi then unat v else aview a k)"
proof (induction hi)
  case 0
  then show ?case
    by (simp add: afill_def)
next
  case (Suc hi)
  show ?case
  proof (cases "lo \<le> hi")
    case True
    have "aview (afill a lo (Suc hi) v) = (aview (afill a lo hi v))(hi := unat v)"
      unfolding afill_Suc[OF True] using Suc.prems by (intro aview_update) simp
    then show ?thesis
      using Suc True by auto
  next
    case False
    then show ?thesis
      by (simp add: afill_def)
  qed
qed

context gzip_all_global_addresses
begin

lemma fill_loop:
  fixes lo hi :: int and v :: "32 word" and s :: lifted_globals
  assumes "0 \<le> lo" "lo \<le> hi"
  shows "(whileLoop (\<lambda>i s. i < hi)
      (\<lambda>i. do {
         guard (\<lambda>s. 0 \<le> i);
         modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) v));
         return (i + 1)
       }) lo :: (int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result hi \<and> t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat lo) (nat hi) v) s\<rbrace>"
proof -
  define I where "I = (\<lambda>(i :: int) (t :: lifted_globals). lo \<le> i \<and> i \<le> hi \<and>
    t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat lo) (nat i) v) s)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i :: int, t :: lifted_globals). nat (hi - i))"])
    subgoal by simp
    subgoal unfolding I_def using assms by simp
    subgoal unfolding I_def by auto
    subgoal premises p for i t
    proof -
      have i: "lo \<le> i" "i < hi" "t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat lo) (nat i) v) s"
        using p unfolding I_def by auto
      have n: "nat (i + 1) = Suc (nat i)"
        using i assms by simp
      have f: "Arrays.update (afill (ll_'' s) (nat lo) (nat i) v) (nat i) v = afill (ll_'' s) (nat lo) (nat (i + 1)) v"
        unfolding n using i assms by (simp add: afill_Suc)
      show ?thesis
        apply runs_to_vcg
        using i assms f unfolding I_def by auto
    qed
    done
qed

subsection \<open>Frames\<close>

lemma dec_state_upd:
  "dec_state cs obs i os (ll_''_update f y) = dec_state cs obs i os y"
  "dec_state cs obs i os (huft_m_''_update g y) = dec_state cs obs i os y"
  "dec_state cs obs i os (huft_used_''_update h y) = dec_state cs obs i os y"
  by (simp_all add: dec_state_def dec_ok_def la_def out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def
      src_ok_def bytes_at_def inb_ok_def inb_hist_def eof_ok_def)

lemma dec_state_hbe:
  assumes "hbe t = hbe y"
  shows "dec_state cs obs i os t = dec_state cs obs i os y"
proof -
  have e: "dec_state cs obs i os (hbe x) = dec_state cs obs i os x" for x
    by (simp add: hbe_def dec_state_def dec_ok_def la_def out_ok_def out_raw_def out_hist_def mem_ok_def
        valid_buf_def src_ok_def bytes_at_def inb_ok_def inb_hist_def eof_ok_def)
  show ?thesis
    using e[of t] e[of y] assms by simp
qed

lemma hbe_dst_cap:
  assumes "hbe t = hbe y"
  shows "dst_cap_'' t = dst_cap_'' y"
  using arg_cong[OF assms, of dst_cap_''] by (simp add: hbe_def)

text \<open>Everything but the decoder, the output, the Huffman tables and the code lengths.\<close>

definition ble :: "lifted_globals \<Rightarrow> lifted_globals" where
  "ble y = (hbe (doe y))\<lparr>ll_'' := ARRAY _. 0\<rparr>"

lemma hbe_doe_comm: "hbe (doe y) = doe (hbe y)"
  by (simp add: hbe_def doe_def dec_erase_def out_erase_def)

lemma ble_hbe: "hbe t = hbe y \<Longrightarrow> ble t = ble y"
  by (simp add: ble_def hbe_doe_comm)

lemma ble_doe: "doe t = doe y \<Longrightarrow> ble t = ble y"
  by (simp add: ble_def)

lemma ble_upd [simp]:
  "ble (ll_''_update f y) = ble y" "ble (huft_m_''_update g y) = ble y"
  by (simp_all add: ble_def hbe_def doe_def dec_erase_def out_erase_def)

lemma ble_sel:
  assumes "ble t = ble y"
  shows "dst_cap_'' t = dst_cap_'' y" "pool_valid t = pool_valid y" "inflate_e_'' t = inflate_e_'' y"
    "dst_'' t = dst_'' y"
proof -
  have "dst_cap_'' (ble t) = dst_cap_'' (ble y)" "huft_pool_'' (ble t) = huft_pool_'' (ble y)"
    "\<And>p. IS_VALID(huft_C) (ble t) p = IS_VALID(huft_C) (ble y) p"
    "inflate_e_'' (ble t) = inflate_e_'' (ble y)" "dst_'' (ble t) = dst_'' (ble y)"
    using assms by simp_all
  then have h: "dst_cap_'' t = dst_cap_'' y" "huft_pool_'' t = huft_pool_'' y"
    "\<And>p. IS_VALID(huft_C) t p = IS_VALID(huft_C) y p" "inflate_e_'' t = inflate_e_'' y" "dst_'' t = dst_'' y"
    by (simp_all add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  then show "dst_cap_'' t = dst_cap_'' y" "inflate_e_'' t = inflate_e_'' y" "dst_'' t = dst_'' y"
    by simp_all
  show "pool_valid t = pool_valid y"
    using h by (simp add: pool_valid_def)
qed

lemma pool_of_upd:
  "pool_of (ll_''_update f y) = pool_of y" "pool_of (huft_m_''_update g y) = pool_of y"
  by (simp_all add: pool_of_def fun_eq_iff)

lemma pool_valid_upd:
  "pool_valid (ll_''_update f y) = pool_valid y" "pool_valid (huft_m_''_update g y) = pool_valid y"
  "pool_valid (huft_used_''_update h y) = pool_valid y"
  by (simp_all add: pool_valid_def)

lemma pool_valid_pool_of:
  assumes e: "pool_of t = pool_of u" and v: "pool_valid u"
  shows "pool_valid t"
  unfolding pool_valid_def
proof (intro allI impI)
  fix x :: nat assume x: "x < 0x40000"
  have "pool_of u x \<noteq> None"
    using v x by (simp add: pool_valid_def pool_of_def)
  then have "pool_of t x \<noteq> None"
    using e by simp
  then show "IS_VALID(huft_C) t (huft_pool_'' t +\<^sub>p int x)"
    by (simp add: pool_of_def split: if_splits)
qed

subsection \<open>The fixed codes\<close>

lemma count_rep: "count_list (replicate n x) y = (if x = y then n else 0)"
  by (induction n) auto

lemma fold_max_Max: "fold max xs (m :: nat) = Max (insert m (set xs))"
  using Max.set_eq_fold[of m xs] by simp

lemma fixed_lit_nth:
  "k < 288 \<Longrightarrow> fixed_lit_lens ! k = (if k < 144 then 8 else if k < 256 then 9 else if k < 280 then 7 else 8)"
  by (simp add: fixed_lit_lens_def nth_append del: replicate_numeral) arith

lemma fixed_dist_nth: "k < 30 \<Longrightarrow> fixed_dist_lens ! k = 5"
  by (simp add: fixed_dist_lens_def del: replicate_numeral)

lemma fixed_lit_facts:
  "length fixed_lit_lens = 288" "fold max fixed_lit_lens 0 = 9"
  "(LEAST k. 1 \<le> k \<and> count_list fixed_lit_lens k \<noteq> 0) = 7"
  "kraft 9 fixed_lit_lens = 512" "\<forall>x \<in> set fixed_lit_lens. x \<le> 15"
proof -
  have c: "count_list fixed_lit_lens k = (if k = 8 then 152 else if k = 9 then 112 else if k = 7 then 24 else 0)" for k
    by (simp add: fixed_lit_lens_def count_rep del: replicate_numeral)
  show "length fixed_lit_lens = 288" "kraft 9 fixed_lit_lens = 512" "\<forall>x \<in> set fixed_lit_lens. x \<le> 15"
    by (simp_all add: fixed_lit_lens_def kraft_def sum_list_replicate del: replicate_numeral)
  show "fold max fixed_lit_lens 0 = 9"
    by (simp add: fold_max_Max fixed_lit_lens_def del: replicate_numeral)
  show "(LEAST k. 1 \<le> k \<and> count_list fixed_lit_lens k \<noteq> 0) = 7"
    by (rule Least_equality) (auto simp: c split: if_splits)
qed

lemma fixed_dist_facts:
  "length fixed_dist_lens = 30" "fold max fixed_dist_lens 0 = 5"
  "(LEAST k. 1 \<le> k \<and> count_list fixed_dist_lens k \<noteq> 0) = 5"
  "kraft 5 fixed_dist_lens = 30" "\<forall>x \<in> set fixed_dist_lens. x \<le> 15"
proof -
  have c: "count_list fixed_dist_lens k = (if k = 5 then 30 else 0)" for k
    by (simp add: fixed_dist_lens_def count_rep del: replicate_numeral)
  show "length fixed_dist_lens = 30" "kraft 5 fixed_dist_lens = 30" "\<forall>x \<in> set fixed_dist_lens. x \<le> 15"
    by (simp_all add: fixed_dist_lens_def kraft_def sum_list_replicate del: replicate_numeral)
  show "fold max fixed_dist_lens 0 = 5"
    by (simp add: fold_max_Max fixed_dist_lens_def del: replicate_numeral)
  show "(LEAST k. 1 \<le> k \<and> count_list fixed_dist_lens k \<noteq> 0) = 5"
    by (rule Least_equality) (auto simp: c split: if_splits)
qed

lemma fixed_lit_build:
  fixes y :: lifted_globals
  assumes ll: "\<forall>k < 288. aview (ll_'' y) k = fixed_lit_lens ! k" and hm: "huft_m_'' y = 7"
    and us: "unat (huft_used_'' y) = u" "u + 849 \<le> 0x3FFFF" and pv: "pool_valid y"
    and st: "dec_state cs obs i os y" and dc: "dst_cap_'' y = dcap" and bl: "ble y = B" and ct: "ctabs_ok y"
  shows "huft_build' 0 0x120 0x101 LBp LEp \<bullet> y \<lbrace>\<lambda>r t. (r = Result 0 \<and>
    dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B \<and> huft_m_'' t = 7 \<and>
    (\<exists>V. tab_ok fixed_lit_lens 9 7 V (pool_of t) (unat (huft_t_'' t)) (unat (huft_used_'' t)) \<and>
       (\<forall>v < length fixed_lit_lens. fixed_lit_lens ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> V (idx fixed_lit_lens v) = lit_v v)) \<and>
    unat (huft_used_'' t) \<le> u + 849 \<and> pool_valid t)\<rbrace>"
proof -
  note F = fixed_lit_facts
  have J: "(LEAST k. Suc 0 \<le> k \<and> 0 < count_list fixed_lit_lens k) = 7"
    using F(3) by simp
  have ls: "fixed_lit_lens = map (\<lambda>i. aview (ll_'' y) (unat (0 :: 32 word) + i)) [0..<unat (0x120 :: 32 word)]"
    by (rule nth_equalityI) (simp_all add: F(1) ll)
  have n: "1 \<le> unat (0x120 :: 32 word)" "unat (0 :: 32 word) + unat (0x120 :: 32 word) \<le> 316"
    "unat (0x120 :: 32 word) \<le> 288"
    by simp_all
  have m: "huft_m_'' y = of_nat 7" "1 \<le> (7::nat)" "(7::nat) \<le> 9"
    using hm by simp_all
  have sy: "\<forall>k. unat (0x101 :: 32 word) + k < unat (0x120 :: 32 word) \<longrightarrow>
      IS_VALID(16 word) y (LEp +\<^sub>p int k) \<and> IS_VALID(16 word) y (LBp +\<^sub>p int k)"
  proof (intro allI impI)
    fix k assume "unat (0x101 :: 32 word) + k < unat (0x120 :: 32 word)"
    then have k: "k < 31"
      by simp
    have "tab16 y LBp cplens_v" "tab16 y LEp cplext_v"
      using ct by (simp_all add: ctabs_ok_def)
    then show "IS_VALID(16 word) y (LEp +\<^sub>p int k) \<and> IS_VALID(16 word) y (LBp +\<^sub>p int k)"
      using k tab16_at(2) by simp
  qed
  have us': "unat (huft_used_'' y) = u" "u \<le> 0x3FFFF"
    using us by simp_all
  note hb = huft_build_tab[OF ls n F(5) m sy us' pv]
  have fr: "dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B" if "hbe t = hbe y" for t
    using dec_state_hbe[OF that] hbe_dst_cap[OF that] ble_hbe[OF that] st dc bl by simp
  have sv: "\<And>v. v < 286 \<Longrightarrow> symv (heap_w16 y) 257 LBp LEp v = lit_v v"
    by (rule symv_lit_v[OF ct])
  have tbl: "tb (length (hks fixed_lit_lens 9 0)) 9 7 \<le> 849"
  proof -
    have "length (hks fixed_lit_lens 9 0) \<le> 288"
      unfolding hks_def using length_syms_le[of fixed_lit_lens 9] F(1) by simp
    then have "tb (length (hks fixed_lit_lens 9 0)) 9 7 \<le> tb 288 9 7"
      by (rule tb_mono) simp
    then show ?thesis
      using tb_values(4) by simp
  qed
  show ?thesis
    by (rule runs_to_weaken[OF hb]) (use us tbl sv in \<open>auto simp: F J dest: fr\<close>)
qed

lemma fixed_dist_build:
  fixes y :: lifted_globals
  assumes ll: "\<forall>k < 30. aview (ll_'' y) k = 5" and hm: "huft_m_'' y = 5"
    and us: "unat (huft_used_'' y) = u" "u + 33 \<le> 0x3FFFF" and pv: "pool_valid y"
    and st: "dec_state cs obs i os y" and dc: "dst_cap_'' y = dcap" and pf: "\<forall>x \<le> u. pool_of y x = pl x"
    and bl: "ble y = B" and ct: "ctabs_ok y"
  shows "huft_build' 0 0x1E 0 DBp DEp \<bullet> y \<lbrace>\<lambda>r t. (r = Result 1 \<and>
    dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B \<and> huft_m_'' t = 5 \<and>
    (\<exists>V. tab_ok fixed_dist_lens 5 5 V (pool_of t) (unat (huft_t_'' t)) (unat (huft_used_'' t)) \<and>
       (\<forall>v < length fixed_dist_lens. fixed_dist_lens ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> V (idx fixed_dist_lens v) = dist_v v)) \<and>
    pool_valid t \<and> (\<forall>x \<le> u. pool_of t x = pl x))\<rbrace>"
proof -
  note F = fixed_dist_facts
  have J: "(LEAST k. Suc 0 \<le> k \<and> 0 < count_list fixed_dist_lens k) = 5"
    using F(3) by simp
  have ls: "fixed_dist_lens = map (\<lambda>i. aview (ll_'' y) (unat (0 :: 32 word) + i)) [0..<unat (0x1E :: 32 word)]"
    by (rule nth_equalityI) (simp_all add: F(1) ll fixed_dist_nth)
  have n: "1 \<le> unat (0x1E :: 32 word)" "unat (0 :: 32 word) + unat (0x1E :: 32 word) \<le> 316"
    "unat (0x1E :: 32 word) \<le> 288"
    by simp_all
  have m: "huft_m_'' y = of_nat 5" "1 \<le> (5::nat)" "(5::nat) \<le> 9"
    using hm by simp_all
  have sy: "\<forall>k. unat (0 :: 32 word) + k < unat (0x1E :: 32 word) \<longrightarrow>
      IS_VALID(16 word) y (DEp +\<^sub>p int k) \<and> IS_VALID(16 word) y (DBp +\<^sub>p int k)"
  proof (intro allI impI)
    fix k assume "unat (0 :: 32 word) + k < unat (0x1E :: 32 word)"
    then have k: "k < 30"
      by simp
    have "tab16 y DBp cpdist_v" "tab16 y DEp cpdext_v"
      using ct by (simp_all add: ctabs_ok_def)
    then show "IS_VALID(16 word) y (DEp +\<^sub>p int k) \<and> IS_VALID(16 word) y (DBp +\<^sub>p int k)"
      using k tab16_at(2) by simp
  qed
  have us': "unat (huft_used_'' y) = u" "u \<le> 0x3FFFF"
    using us by simp_all
  note hb = huft_build_tab[OF ls n F(5) m sy us' pv]
  have fr: "dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B" if "hbe t = hbe y" for t
    using dec_state_hbe[OF that] hbe_dst_cap[OF that] ble_hbe[OF that] st dc bl by simp
  have pf': "\<forall>x \<le> u. pool_of t x = pl x" if "\<forall>x \<le> u. pool_of t x = pool_of y x" for t
    using that pf by simp
  have tbd: "tb (length (hks fixed_dist_lens 5 2)) 5 5 = 33"
    by (subst tb_GL) simp_all
  have sv: "\<And>v. v < 30 \<Longrightarrow> symv (heap_w16 y) 0 DBp DEp v = dist_v v"
    by (rule symv_dist_v[OF ct])
  show ?thesis
    by (rule runs_to_weaken[OF hb]) (use us tbd pf sv in \<open>auto simp: F J dest: fr\<close>)
qed

subsection \<open>\<open>inflate_fixed\<close>\<close>

lemma gets_bind_runs:
  "g (f s) \<bullet> s \<lbrace>Q\<rbrace> \<Longrightarrow> (gets f >>= g) \<bullet> s \<lbrace>Q\<rbrace>"
  by runs_to_vcg

lemma ble_sel16:
  assumes "ble t = ble y"
  shows "heap_w16 t = heap_w16 y" "IS_VALID(16 word) t = IS_VALID(16 word) y"
proof -
  have "heap_w16 (ble t) = heap_w16 (ble y)" "IS_VALID(16 word) (ble t) = IS_VALID(16 word) (ble y)"
    using assms by simp_all
  then show "heap_w16 t = heap_w16 y" "IS_VALID(16 word) t = IS_VALID(16 word) y"
    by (simp_all add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
qed

lemma ctabs_ok_ble: "ble t = ble y \<Longrightarrow> ctabs_ok t = ctabs_ok y"
  using ble_sel16 ctabs_ok_cong by blast

theorem inflate_fixed'_correct:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s"
    and sp: "inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i = Some (ts, i')"
    and lz: "lz_decode ts os = Some os'" and room: "length obs + length os' \<le> unat (dst_cap_'' s)"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and eb: "i' + 24 \<le> 8 * length cs"
  shows "inflate_fixed' \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> dec_state cs obs i' os' t \<and> dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> ble t = ble s)\<rbrace>"
  unfolding inflate_fixed'_def
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF fill_loop[where lo = 0 and hi = 144 and v = 8]])
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF fill_loop[where lo = 144 and hi = 256 and v = 9]])
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF fill_loop[where lo = 256 and hi = 280 and v = 7]])
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF fill_loop[where lo = 280 and hi = 288 and v = 8]])
    apply simp
   apply simp
  apply clarsimp
  apply runs_to_vcg
  subgoal premises q for x
  proof -
    have "tab16 s LBp cplens_v"
      using ct by (simp add: ctabs_ok_def)
    from tab16_valid[OF this] q show ?thesis
      by simp
  qed
  subgoal premises q for x
  proof -
    have "tab16 s LEp cplext_v"
      using ct by (simp add: ctabs_ok_def)
    from tab16_valid[OF this] q show ?thesis
      by simp
  qed
  apply (rule runs_to_weaken[OF fixed_lit_build[where u = used and cs = cs and i = i and obs = obs and os = os and dcap = "dst_cap_'' s"
        and B = "ble s"]])
  subgoal by (auto simp: aview_afill fixed_lit_nth)
  subgoal by simp
  subgoal using us by simp
  subgoal using us by simp
  subgoal using pv by (simp add: pool_valid_upd)
  subgoal using st by (simp add: dec_state_upd)
  subgoal by simp
  subgoal by simp
  subgoal using ct by (simp add: ctabs_ok_def tab16_def)
  subgoal premises p for r t1
  proof -
    from p consider (ok) "r = Result 0" "dec_state cs obs i os t1" "dst_cap_'' t1 = dst_cap_'' s"
      "ble t1 = ble s"
      "huft_m_'' t1 = 7"
      "\<exists>V. tab_ok fixed_lit_lens 9 7 V (pool_of t1) (unat (huft_t_'' t1)) (unat (huft_used_'' t1)) \<and>
         (\<forall>v < length fixed_lit_lens. fixed_lit_lens ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> V (idx fixed_lit_lens v) = lit_v v)"
      "unat (huft_used_'' t1) \<le> used + 849" "pool_valid t1"
      by blast
    then show ?thesis
    proof cases
      case ok
      obtain Vl where tl: "tab_ok fixed_lit_lens 9 7 Vl (pool_of t1) (unat (huft_t_'' t1)) (unat (huft_used_'' t1))"
        and vl: "\<forall>v < length fixed_lit_lens. fixed_lit_lens ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx fixed_lit_lens v) = lit_v v"
        using ok(6) by blast
      show ?thesis
        unfolding ok(1)
        apply simp
        apply (rule gets_bind_runs)+
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF fill_loop[where lo = 0 and hi = 30 and v = 5]])
          apply simp
         apply simp
        apply clarsimp
        apply runs_to_vcg
        subgoal premises q for x
        proof -
          have "ctabs_ok t1"
            using ct ctabs_ok_ble[OF ok(4)] by simp
          then have "tab16 t1 DBp cpdist_v"
            by (simp add: ctabs_ok_def)
          from tab16_valid[OF this] q show ?thesis
            by simp
        qed
        subgoal premises q for x
        proof -
          have "ctabs_ok t1"
            using ct ctabs_ok_ble[OF ok(4)] by simp
          then have "tab16 t1 DEp cpdext_v"
            by (simp add: ctabs_ok_def)
          from tab16_valid[OF this] q show ?thesis
            by simp
        qed
        apply (rule runs_to_weaken[OF fixed_dist_build[where u = "unat (huft_used_'' t1)" and cs = cs and i = i and obs = obs and os = os
              and dcap = "dst_cap_'' s" and pl = "pool_of t1" and B = "ble s"]])
        subgoal by (simp add: aview_afill)
        subgoal by simp
        subgoal by simp
        subgoal using ok(7) us by simp
        subgoal using ok(8) by (simp add: pool_valid_upd)
        subgoal using ok(2) by (simp add: dec_state_upd)
        subgoal using ok(3) by simp
        subgoal by (simp add: pool_of_upd)
        subgoal using ok(4) by simp
        subgoal using ct ctabs_ok_ble[OF ok(4)] by (simp add: ctabs_ok_def tab16_def)
        subgoal premises q for r2 t2
        proof -
          from q consider (ok2) "r2 = Result 1" "dec_state cs obs i os t2"
            "dst_cap_'' t2 = dst_cap_'' s" "huft_m_'' t2 = 5" "ble t2 = ble s"
            "\<exists>V. tab_ok fixed_dist_lens 5 5 V (pool_of t2) (unat (huft_t_'' t2)) (unat (huft_used_'' t2)) \<and>
               (\<forall>v < length fixed_dist_lens. fixed_dist_lens ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> V (idx fixed_dist_lens v) = dist_v v)"
            "pool_valid t2" "\<forall>x \<le> unat (huft_used_'' t1). pool_of t2 x = pool_of t1 x"
            by blast
          then show ?thesis
          proof cases
            case ok2
            have tl2: "tab_ok fixed_lit_lens 9 7 Vl (pool_of t2) (unat (huft_t_'' t1)) (unat (huft_used_'' t1))"
              by (rule tab_ok_frame[OF tl ok2(8)])
            have tabs: "ic_tabs fixed_lit_lens fixed_dist_lens 7 5 (huft_t_'' t1) (huft_t_'' t2) (pool_of t2)"
              unfolding ic_tabs_def
            proof (intro conjI disjI1)
              show "\<exists>Gl Vl ul. tab_ok fixed_lit_lens Gl 7 Vl (pool_of t2) (unat (huft_t_'' t1)) ul \<and>
                  (\<forall>v < length fixed_lit_lens. fixed_lit_lens ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx fixed_lit_lens v) = lit_v v)"
                using tl2 vl by blast
              show "\<exists>Gd Vd ud. tab_ok fixed_dist_lens Gd 5 Vd (pool_of t2) (unat (huft_t_'' t2)) ud \<and>
                  (\<forall>v < length fixed_dist_lens. fixed_dist_lens ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx fixed_dist_lens v) = dist_v v)"
                using ok2(6) by blast
            qed
            have room2: "length obs + length os' \<le> unat (dst_cap_'' t2)"
              using room ok2(3) by simp
            note IC = inflate_codes'_correct[OF tabs ok2(2) sp lz room2 _ _ eb, simplified]
            show ?thesis
              unfolding ok2(1)
              apply (simp add: ok(5) ok2(4))
              apply runs_to_vcg
              apply (simp only: ok2(4))
              apply simp
              apply (rule runs_to_weaken[OF IC])
              subgoal premises w for r3 t3
              proof -
                have w1: "r3 = Result 0" "dec_state cs obs i' os' t3" "pool_of t3 = pool_of t2"
                  "dst_cap_'' t3 = dst_cap_'' t2" "doe t3 = doe t2"
                  using w by simp_all
                show ?thesis
                  using w1 ok2(3,5,7) pool_valid_pool_of[OF w1(3) ok2(7)] ble_doe[OF w1(5)] by simp
              qed
              done
          qed
        qed
        done
    qed
  qed
  done

end

end
