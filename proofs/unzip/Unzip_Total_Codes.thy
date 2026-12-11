theory Unzip_Total_Codes
  imports Unzip_Total_Decode Unzip_Huft_Safe
begin

section \<open>\<open>inflate_codes\<close> on any input\<close>

context gzip_all_global_addresses
begin

subsection \<open>Once the input is read past its end, it stays so\<close>

text \<open>
  \<open>eofp f\<close>: \<open>f\<close> never resets \<open>src_eof\<close> (partial correctness). Used for the decoder after reading
  past the end of the input (T6), where the output may be described by a different list.
\<close>

definition eofp :: "('e::default, 'a, lifted_globals) spec_monad \<Rightarrow> bool" where
  "eofp f \<longleftrightarrow> (\<forall>s. src_eof_'' s \<noteq> 0 \<longrightarrow> f \<bullet> s ?\<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>)"

lemma eofpI: "(\<And>s. src_eof_'' s \<noteq> 0 \<Longrightarrow> f \<bullet> s ?\<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>) \<Longrightarrow> eofp f"
  by (simp add: eofp_def)

lemma eofpD: "eofp f \<Longrightarrow> src_eof_'' s \<noteq> 0 \<Longrightarrow> f \<bullet> s ?\<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>"
  by (simp add: eofp_def)

lemma eofp_of_total: "(\<And>s. src_eof_'' s \<noteq> 0 \<Longrightarrow> f \<bullet> s \<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>) \<Longrightarrow> eofp f"
  by (rule eofpI, rule runs_to_partial_of_runs_to)

lemma eofp_return: "eofp (return x)"
  by (rule eofp_of_total) runs_to_vcg

lemma eofp_gets: "eofp (gets g)"
  by (rule eofp_of_total) runs_to_vcg

lemma eofp_throw: "eofp (throw e)"
  by (rule eofp_of_total) runs_to_vcg

lemma eofp_modify: "(\<And>s. src_eof_'' s \<noteq> 0 \<Longrightarrow> src_eof_'' (h s) \<noteq> 0) \<Longrightarrow> eofp (modify h)"
  by (rule eofp_of_total) runs_to_vcg

lemma eofp_unknown: "eofp unknown"
  by (rule eofp_of_total) runs_to_vcg

lemma eofp_gets_the: "eofp (gets_the g)"
  by (rule eofpI, rule runs_to_partial_gets_the) simp

lemma eofp_guard: "eofp (guard g)"
  by (rule eofpI, rule runs_to_partial_weaken[OF runs_to_partial_guard]) simp

lemma eofp_bind:
  assumes "eofp f" "\<And>x. eofp (g x)"
  shows "eofp (f >>= g)"
proof (rule eofpI)
  fix s :: lifted_globals
  assume s: "src_eof_'' s \<noteq> 0"
  show "(f >>= g) \<bullet> s ?\<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>"
    apply (rule runs_to_partial_bind)
    apply (rule runs_to_partial_weaken[OF eofpD[OF assms(1) s]])
    using eofpD[OF assms(2)] by auto
qed

lemma eofp_condition: "eofp f \<Longrightarrow> eofp g \<Longrightarrow> eofp (condition c f g)"
  by (rule eofpI, rule runs_to_partial_condition) (simp_all add: eofpD)

lemma eofp_if: "eofp f \<Longrightarrow> eofp g \<Longrightarrow> eofp (if P then f else g)"
  by simp

lemma eofp_case_prod: "(\<And>x y. eofp (f x y)) \<Longrightarrow> eofp (case p of (x, y) \<Rightarrow> f x y)"
  by (cases p) simp

lemma eofp_whileLoop:
  assumes "\<And>a. eofp (B a)"
  shows "eofp (whileLoop C B a)"
  by (rule eofpI, rule runs_to_partial_whileLoop[where I = "\<lambda>r t. src_eof_'' t \<noteq> 0"])
    (simp_all add: eofpD[OF assms])

lemma eofp_liftE: "eofp f \<Longrightarrow> eofp (liftE f)"
  by (rule eofpI, rule runs_to_partial_liftE', rule runs_to_partial_weaken[OF eofpD]) simp_all

lemma eofp_try: "eofp f \<Longrightarrow> eofp (try f)"
  by (rule eofpI, rule runs_to_partial_try, rule runs_to_partial_weaken[OF eofpD]) simp_all

lemma eofp_finally: "eofp f \<Longrightarrow> eofp (finally f)"
  by (rule eofpI, rule runs_to_partial_finally', rule runs_to_partial_weaken[OF eofpD]) simp_all

lemma eofp_when: "eofp f \<Longrightarrow> eofp (when P f)"
  by (cases P) (simp_all add: eofp_return)

lemma eofp_unless: "eofp f \<Longrightarrow> eofp (unless P f)"
  by (cases P) (simp_all add: eofp_return)

lemmas eofp_intros = eofp_bind eofp_return eofp_gets eofp_unknown eofp_gets_the eofp_throw eofp_modify eofp_guard eofp_condition eofp_if
  eofp_case_prod eofp_whileLoop eofp_liftE eofp_try eofp_finally eofp_when eofp_unless

lemma eofp_mono:
  assumes e: "eofp f" and t: "f \<bullet> s \<lbrace>P\<rbrace>"
  shows "f \<bullet> s \<lbrace>\<lambda>r t. P r t \<and> (src_eof_'' s \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0)\<rbrace>"
proof (cases "src_eof_'' s = 0")
  case True
  show ?thesis
    by (rule runs_to_weaken[OF t]) (simp add: True)
next
  case False
  have "f \<bullet> s ?\<lbrace>\<lambda>r t'. P r t' \<and> src_eof_'' t' \<noteq> 0\<rbrace>"
    by (rule runs_to_partial_conj[OF runs_to_partial_of_runs_to[OF t] eofpD[OF e False]])
  then have "f \<bullet> s \<lbrace>\<lambda>r t'. P r t' \<and> src_eof_'' t' \<noteq> 0\<rbrace>"
    by (rule runs_to_of_runs_to_partial_runs_to'[OF t])
  then show ?thesis
    by (rule runs_to_weaken) simp
qed

lemma eofp_updcrc: "eofp (updcrc' p n)"
  unfolding updcrc'_def by (intro eofp_intros) simp_all

lemma eofp_write_dst: "eofp (write_dst' c)"
  unfolding write_dst'_def by (intro eofp_intros) simp_all

lemma eofp_flush_window: "eofp flush_window'"
  unfolding flush_window'_def by (intro eofp_intros eofp_updcrc eofp_write_dst) simp_all

lemma eofp_fill_inbuf: "eofp (fill_inbuf' e)"
  unfolding fill_inbuf'_def by (intro eofp_intros eofp_flush_window) simp_all

lemma eofp_huft_alloc: "eofp (huft_alloc' n)"
  unfolding huft_alloc'_def by (intro eofp_intros) simp_all

lemma eofp_huft_sort: "eofp (huft_sort' b n x)"
  unfolding huft_sort'_def by (intro eofp_intros) simp_all

lemma eofp_huft_entry: "eofp huft_entry'"
  unfolding huft_entry'_def by (intro eofp_intros eofp_huft_alloc) simp_all

lemma eofp_huft_tables: "eofp (huft_tables' y)"
  unfolding huft_tables'_def by (intro eofp_intros eofp_huft_alloc eofp_huft_entry) simp_all

lemma eofp_huft_build: "eofp (huft_build' b n s0 d e tp m)"
  unfolding huft_build'_def
  by (intro eofp_intros eofp_huft_alloc eofp_huft_sort eofp_huft_tables eofp_huft_entry) simp_all

lemma eofp_stack_w32:
  assumes "\<And>p. eofp (f p)"
  shows "eofp (heap_w32.assume_with_fresh_stack_ptr 1 init f)"
proof (rule eofpI)
  fix s :: lifted_globals
  assume s: "src_eof_'' s \<noteq> 0"
  show "heap_w32.assume_with_fresh_stack_ptr 1 init f \<bullet> s ?\<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>"
    unfolding heap_w32.assume_with_fresh_stack_ptr_def heap_w32.assume_stack_alloc_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF eofpD[OF assms]])
     apply (use s in \<open>simp add: heap_w32.stack_ptr_acquire_def\<close>)
    apply runs_to_vcg
    done
qed

lemma eofp_stack_s32:
  assumes "\<And>p. eofp (f p)"
  shows "eofp (heap_s32.assume_with_fresh_stack_ptr 1 init f)"
proof (rule eofpI)
  fix s :: lifted_globals
  assume s: "src_eof_'' s \<noteq> 0"
  show "heap_s32.assume_with_fresh_stack_ptr 1 init f \<bullet> s ?\<lbrace>\<lambda>r t. src_eof_'' t \<noteq> 0\<rbrace>"
    unfolding heap_s32.assume_with_fresh_stack_ptr_def heap_s32.assume_stack_alloc_def
    apply runs_to_vcg
    apply (rule runs_to_partial_weaken[OF eofpD[OF assms]])
     apply (use s in \<open>simp add: heap_s32.stack_ptr_acquire_def\<close>)
    apply runs_to_vcg
    done
qed

lemma eofp_inflate_codes: "eofp (inflate_codes' tl0 td0 bl0 bd0)"
  unfolding inflate_codes'_def by (intro eofp_intros eofp_fill_inbuf eofp_flush_window) simp_all

lemma eofp_inflate_stored: "eofp inflate_stored'"
  unfolding inflate_stored'_def by (intro eofp_intros eofp_fill_inbuf eofp_flush_window) simp_all

lemma eofp_inflate_fixed: "eofp inflate_fixed'"
  unfolding inflate_fixed'_def by (intro eofp_intros eofp_stack_w32 eofp_stack_s32 eofp_huft_build eofp_inflate_codes) simp_all

lemma eofp_inflate_dynamic: "eofp inflate_dynamic'"
  unfolding inflate_dynamic'_def
  by (intro eofp_intros eofp_stack_w32 eofp_stack_s32 eofp_fill_inbuf eofp_flush_window eofp_huft_build eofp_inflate_codes) simp_all

lemma eofp_dyn_tail: "eofp (dyn_tail tlp tdp blp bdp nl nd)"
  unfolding dyn_tail_def by (intro eofp_intros eofp_huft_build eofp_inflate_codes) simp_all

lemma eofp_blk_dispatch: "eofp (blk_dispatch ty)"
  unfolding blk_dispatch_def by (intro eofp_intros eofp_inflate_stored eofp_inflate_fixed eofp_inflate_dynamic)

subsection \<open>Choosing the output list after reading past the end\<close>

text \<open>
  After the input is read past its end, \<open>fill_inbuf\<close> has flushed the window and \<open>outcnt\<close> is 0,
  while the decoder's window position \<open>w\<close> is unchanged (T6). As nothing is written to \<open>dst\<close>
  any more, the output can be described by a list that matches the window at position 0.
\<close>

lemma out_ok_rechoose:
  assumes o: "out_ok obs os (t\<lparr>outcnt_'' := w\<rparr>)" and e: "src_eof_'' t \<noteq> 0" and c: "outcnt_'' t = 0"
  shows "\<exists>osr. out_ok obs osr t \<and> length osr \<le> length os"
proof -
  have W: "unat w < 32768" and cap: "length obs + length os \<le> out_lim"
    and f1: "fresh_'' t \<noteq> 0 \<longrightarrow> length os = unat w" and f0: "fresh_'' t = 0 \<longrightarrow> 32768 + unat w \<le> length os"
    using o by (simp_all add: out_ok_def out_raw_def)
  show ?thesis
  proof (cases "fresh_'' t = 0")
    case False
    have "out_ok obs [] t"
      using cap c e False by (simp add: out_ok_def out_raw_def out_hist_def)
    then show ?thesis
      by (intro exI[of _ "[]"]) simp
  next
    case True
    define osr where "osr = map (\<lambda>j. heap_w8 t (window_'' t +\<^sub>p int j)) [0..<32768]"
    have l: "length osr = 32768"
      by (simp add: osr_def)
    have le: "length osr \<le> length os"
      using f0 True l by simp
    have h: "out_hist osr t"
      unfolding out_hist_def
    proof (intro allI impI)
      fix k
      assume "k < min 32768 (length osr)"
      then have k: "k < 32768"
        by (simp add: l)
      have "(unat (outcnt_'' t) + 32767 - k) mod 32768 = 32768 - Suc k"
        using k c by simp
      moreover have "[0..<32768] ! (32767 - k) = 32767 - k"
        using k by simp
      moreover have "int (32767 - k) = 32767 - int k"
        using k by simp
      ultimately show "heap_w8 t (window_'' t +\<^sub>p int ((unat (outcnt_'' t) + 32767 - k) mod 32768)) =
          osr ! (length osr - Suc k)"
        using k by (simp add: osr_def l)
    qed
    have "out_ok obs osr t"
      using cap le h c e True l by (simp add: out_ok_def out_raw_def)
    then show ?thesis
      using le by blast
  qed
qed

lemma dec_ok_outcnt [simp]: "dec_ok cs i (t\<lparr>outcnt_'' := c\<rparr>) = dec_ok cs i t"
  by (simp add: dec_ok_def src_ok_def bytes_at_def valid_buf_def fill_end_def inb_ok_def inb_hist_def eof_ok_def
    la_def buf_ok_def)

lemma statel_writeback_eof:
  assumes st: "dec_statel cs obs i os b k w s" and c: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
  shows "\<exists>osr. dec_state cs obs i osr (s\<lparr>bb_'' := b, bk_'' := k\<rparr>) \<and> length osr \<le> length os \<and>
    (src_eof_'' s = 0 \<longrightarrow> osr = os)"
proof (cases "outcnt_'' s = w")
  case True
  have "s\<lparr>outcnt_'' := w, bb_'' := b, bk_'' := k\<rparr> = s\<lparr>bb_'' := b, bk_'' := k\<rparr>"
    using True by (cases s) simp
  then show ?thesis
    using statel_writeback[OF st] by (intro exI[of _ os]) simp
next
  case False
  then have e: "src_eof_'' s \<noteq> 0" and c0: "outcnt_'' s = 0"
    using c by simp_all
  have WB: "dec_state cs obs i os (s\<lparr>outcnt_'' := w, bb_'' := b, bk_'' := k\<rparr>)"
    by (rule statel_writeback[OF st])
  have o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using st by (simp_all add: dec_statel_def)
  obtain osr where r: "out_ok obs osr s" "length osr \<le> length os"
    using out_ok_rechoose[OF o e c0] by blast
  have r': "out_ok obs osr (s\<lparr>bb_'' := b, bk_'' := k\<rparr>)"
    using r(1) by (simp add: out_ok_def out_raw_def out_hist_def Let_def)
  have m': "mem_ok (s\<lparr>bb_'' := b, bk_'' := k\<rparr>)"
    using m by (simp add: mem_ok_def valid_buf_def)
  have eq: "s\<lparr>outcnt_'' := w, bb_'' := b, bk_'' := k\<rparr> = (s\<lparr>bb_'' := b, bk_'' := k\<rparr>)\<lparr>outcnt_'' := w\<rparr>"
    by (cases s) simp
  have d: "dec_ok cs i (s\<lparr>bb_'' := b, bk_'' := k\<rparr>)"
    using WB unfolding eq dec_state_def dec_ok_outcnt by simp
  show ?thesis
    using r' r(2) m' d e by (intro exI[of _ osr]) (simp add: dec_state_def)
qed

subsection \<open>From a table leaf to the specification\<close>

lemma prefix_by_nth':
  assumes "length xs \<le> length ys" "\<forall>k < length xs. ys ! k = xs ! k"
  shows "prefix xs ys"
proof -
  have "take (length xs) ys = xs"
    using assms by (intro nth_equalityI) simp_all
  then show ?thesis
    by (metis prefix_def append_take_drop_id)
qed

lemma hks_real:
  assumes "m < length (syms ls G)"
  shows "hks ls G y ! m = ls ! (syms ls G ! m)" "m < length (hks ls G y)"
  using assms by (simp_all add: hks_def nth_append)

lemma leaf_decode:
  assumes tab: "tab_ok ls G L V pl t0 u" and G1: "1 \<le> G" and m: "m < length (syms ls G)"
  defines "ks \<equiv> hks ls G (2 ^ G - kraft G ls)"
  assumes bits: "\<forall>kk < ks ! m. pbit cs (j + kk) = code_seq.cv_bits ks G m ! kk"
    and bd: "j + ks ! m \<le> 8 * length cs"
  shows "decode_sym ls (bytes_bits cs) j = Some (syms ls G ! m, j + ks ! m)"
proof -
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    using tab unfolding tab_ok_def by blast
  interpret c: code_seq ks G
    unfolding ks_def by (rule hks_code_seq[OF G1])
  have cp: "c.complete"
    using tab_ok_complete[OF tab G1] unfolding ks_def .
  have kr: "kraft G ls \<le> 2 ^ G"
  proof (rule ccontr)
    assume n: "\<not> kraft G ls \<le> 2 ^ G"
    have "c.cv_pos c.hb_c_sum = kraft G ls + (2 ^ G - kraft G ls)"
      unfolding ks_def by (rule hks_cv_pos[OF lsG G1])
    then show False
      using cp n unfolding c.complete_def by simp
  qed
  have km: "ks ! m = ls ! (syms ls G ! m)"
    unfolding ks_def by (rule hks_real(1)[OF m])
  have pre: "prefix (c.cv_bits m) (drop j (bytes_bits cs))"
  proof (rule prefix_by_nth')
    show "length (c.cv_bits m) \<le> length (drop j (bytes_bits cs))"
      using bd by simp
    show "\<forall>kk < length (c.cv_bits m). drop j (bytes_bits cs) ! kk = c.cv_bits m ! kk"
    proof (intro allI impI)
      fix kk assume kk: "kk < length (c.cv_bits m)"
      then have lt: "j + kk < 8 * length cs"
        using bd by simp
      have "drop j (bytes_bits cs) ! kk = bytes_bits cs ! (j + kk)"
        using lt by simp
      also have "\<dots> = pbit cs (j + kk)"
        using lt by (simp add: pbit_def)
      also have "\<dots> = c.cv_bits m ! kk"
        using bits kk by simp
      finally show "drop j (bytes_bits cs) ! kk = c.cv_bits m ! kk" .
    qed
  qed
  show ?thesis
    using code_decode_sym[OF G1 lsG kr m pre[unfolded ks_def]] km unfolding ks_def by simp
qed

subsection \<open>The tables of a block, for any input\<close>

text \<open>
  As \<^const>\<open>ic_tabs\<close>, but with the entries of all codes: real symbols have their values, Gzip's
  dummy codes and the symbols without a meaning (286, 287) are invalid (99). An all-zero distance
  code has Gzip's table of two invalid entries.
\<close>

definition vals_ok :: "nat list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat \<times> nat) \<Rightarrow> bool" where
  "vals_ok ls G V lim vf \<longleftrightarrow> (\<forall>m < length (hks ls G (2 ^ G - kraft G ls)).
     (fst (V m) \<le> 16 \<or> fst (V m) = 99) \<and>
     (fst (V m) \<le> 16 \<longrightarrow> m < length (syms ls G) \<and> syms ls G ! m < lim \<and> V m = vf (syms ls G ! m)))"

definition icT :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> bool" where
  "icT lt dt Ll Ld tz0 tz1 pl \<longleftrightarrow>
     ((\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl pl (unat tz0) ul \<and> 1 \<le> Gl \<and> vals_ok lt Gl Vl 286 lit_v) \<or>
      ((\<forall>x \<in> set lt. x = 0) \<and> Ll = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pl (unat tz0 + j) = Some (99, 1, nn, tt)))) \<and>
     ((\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd pl (unat tz1) ud \<and> 1 \<le> Gd \<and> vals_ok dt Gd Vd 30 dist_v) \<or>
      ((\<forall>x \<in> set dt. x = 0) \<and> Ld = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pl (unat tz1 + j) = Some (99, 1, nn, tt))))"

lemma DEC_code:
  assumes tab: "tab_ok ls G L V (pool_of s) (unat tr) u" and G1: "1 \<le> G" and vo: "vals_ok ls G V lim vf"
    and st: "dec_statel cs obs j os b k w s"
  shows "DEC tr (int L) w b k \<bullet> s \<lbrace>\<lambda>r t. r = Exn (Inl 1) \<or>
     (\<exists>b' e' k' t' sy j1 bb tt. r = Result (b', e', k', t') \<and> sy < lim \<and> j < j1 \<and>
        pool_of s (unat t') = Some (unat e', bb, snd (vf sy), tt) \<and> unat e' = fst (vf sy) \<and>
        dec_statel cs obs j1 os b' k' w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
        (j1 \<le> 8 * length cs \<longrightarrow> decode_sym ls (bytes_bits cs) j = Some (sy, j1)))\<rbrace>"
proof -
  have VV: "\<forall>m < length (hks ls G (2 ^ G - kraft G ls)). fst (V m) \<le> 16 \<or> fst (V m) = 99"
    using vo unfolding vals_ok_def by blast
  interpret c: code_seq "hks ls G (2 ^ G - kraft G ls)" G
    by (rule hks_code_seq[OF G1])
  show ?thesis
    apply (rule runs_to_weaken[OF DEC_total[OF tab G1 VV st]])
    subgoal premises p for r t
      using p
    proof
      assume "r = Exn (Inl 1)"
      then show ?thesis by simp
    next
      assume "\<exists>b' e' k' t' m bb tt. r = Result (b', e', k', t') \<and> m < length (hks ls G (2 ^ G - kraft G ls)) \<and>
        fst (V m) \<le> 16 \<and> unat e' = fst (V m) \<and> pool_of s (unat t') = Some (unat e', bb, snd (V m), tt) \<and>
        (\<forall>kk < hks ls G (2 ^ G - kraft G ls) ! m. pbit cs (j + kk) = code_seq.cv_bits (hks ls G (2 ^ G - kraft G ls)) G m ! kk) \<and>
        dec_statel cs obs (j + hks ls G (2 ^ G - kraft G ls) ! m) os b' k' w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s"
      then obtain b' e' k' t' m bb tt where q: "r = Result (b', e', k', t')" "m < length (hks ls G (2 ^ G - kraft G ls))"
        "fst (V m) \<le> 16" "unat e' = fst (V m)" "pool_of s (unat t') = Some (unat e', bb, snd (V m), tt)"
        "\<forall>kk < hks ls G (2 ^ G - kraft G ls) ! m. pbit cs (j + kk) = code_seq.cv_bits (hks ls G (2 ^ G - kraft G ls)) G m ! kk"
        "dec_statel cs obs (j + hks ls G (2 ^ G - kraft G ls) ! m) os b' k' w t" "dst_cap_'' t = dst_cap_'' s" "doe t = doe s"
        by blast
      have v: "m < length (syms ls G)" "syms ls G ! m < lim" "V m = vf (syms ls G ! m)"
        using vo q(2,3) unfolding vals_ok_def by blast+
      have k1: "1 \<le> hks ls G (2 ^ G - kraft G ls) ! m"
        using c.hb_k_bounds[OF q(2)] by simp
      have dec: "j + hks ls G (2 ^ G - kraft G ls) ! m \<le> 8 * length cs \<Longrightarrow>
          decode_sym ls (bytes_bits cs) j = Some (syms ls G ! m, j + hks ls G (2 ^ G - kraft G ls) ! m)"
        by (rule leaf_decode[OF tab G1 v(1) q(6)])
      show ?thesis
        apply (rule disjI2)
        apply (rule exI[of _ b'])
        apply (rule exI[of _ e'])
        apply (rule exI[of _ k'])
        apply (rule exI[of _ t'])
        apply (rule exI[of _ "syms ls G ! m"])
        apply (rule exI[of _ "j + hks ls G (2 ^ G - kraft G ls) ! m"])
        apply (rule exI[of _ bb])
        apply (rule exI[of _ tt])
        using q v k1 dec by simp
    qed
    done
qed

lemma walk99_zero:
  assumes "\<forall>j < 2. \<exists>nn tt. P (t0 + j) = Some (99, 1, nn, tt)"
  shows "walk99 17 P t0 1 S i"
proof -
  have "sbits S i 1 < 2"
    using bits_nat_less'[of "map S [i..<i + 1]"] by (simp add: sbits_def)
  then obtain nn tt where "P (t0 + sbits S i 1) = Some (99, 1, nn, tt)"
    using assms by blast
  then show ?thesis
    by (simp add: numeral_eq_Suc)
qed

lemma dec_litT:
  assumes tabs: "icT lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os b k w s"
  shows "DEC tz0 (int Ll) w b k \<bullet> s \<lbrace>\<lambda>r t. r = Exn (Inl 1) \<or>
     (\<exists>b' e' k' t' sy j1 bb tt. r = Result (b', e', k', t') \<and> sy < 286 \<and> j < j1 \<and>
        pool_of s (unat t') = Some (unat e', bb, snd (lit_v sy), tt) \<and> unat e' = fst (lit_v sy) \<and>
        dec_statel cs obs j1 os b' k' w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
        (j1 \<le> 8 * length cs \<longrightarrow> decode_sym lt (bytes_bits cs) j = Some (sy, j1)))\<rbrace>"
proof -
  have "(\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl (pool_of s) (unat tz0) ul \<and> 1 \<le> Gl \<and> vals_ok lt Gl Vl 286 lit_v) \<or>
      ((\<forall>x \<in> set lt. x = 0) \<and> Ll = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pool_of s (unat tz0 + j) = Some (99, 1, nn, tt)))"
    using tabs unfolding icT_def by blast
  then show ?thesis
  proof
    assume "\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl (pool_of s) (unat tz0) ul \<and> 1 \<le> Gl \<and> vals_ok lt Gl Vl 286 lit_v"
    then obtain Gl Vl ul where "tab_ok lt Gl Ll Vl (pool_of s) (unat tz0) ul" "1 \<le> Gl" "vals_ok lt Gl Vl 286 lit_v"
      by blast
    then show ?thesis
      by (rule DEC_code[OF _ _ _ st])
  next
    assume z: "(\<forall>x \<in> set lt. x = 0) \<and> Ll = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pool_of s (unat tz0 + j) = Some (99, 1, nn, tt))"
    have w: "walk99 17 (pool_of s) (unat tz0) (nat (int Ll)) (pbit cs) j"
      using walk99_zero[of "pool_of s" "unat tz0"] z by simp
    show ?thesis
      by (rule runs_to_weaken[OF DEC_walk99[OF st _ _ w]]) (use z in simp_all)
  qed
qed

lemma dec_distT:
  assumes tabs: "icT lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os b k w s"
  shows "DEC tz1 (int Ld) w b k \<bullet> s \<lbrace>\<lambda>r t. r = Exn (Inl 1) \<or>
     (\<exists>b' e' k' t' sy j1 bb tt. r = Result (b', e', k', t') \<and> sy < 30 \<and> j < j1 \<and>
        pool_of s (unat t') = Some (unat e', bb, snd (dist_v sy), tt) \<and> unat e' = fst (dist_v sy) \<and>
        dec_statel cs obs j1 os b' k' w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
        (j1 \<le> 8 * length cs \<longrightarrow> decode_sym dt (bytes_bits cs) j = Some (sy, j1)))\<rbrace>"
proof -
  have "(\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of s) (unat tz1) ud \<and> 1 \<le> Gd \<and> vals_ok dt Gd Vd 30 dist_v) \<or>
      ((\<forall>x \<in> set dt. x = 0) \<and> Ld = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pool_of s (unat tz1 + j) = Some (99, 1, nn, tt)))"
    using tabs unfolding icT_def by blast
  then show ?thesis
  proof
    assume "\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of s) (unat tz1) ud \<and> 1 \<le> Gd \<and> vals_ok dt Gd Vd 30 dist_v"
    then obtain Gd Vd ud where "tab_ok dt Gd Ld Vd (pool_of s) (unat tz1) ud" "1 \<le> Gd" "vals_ok dt Gd Vd 30 dist_v"
      by blast
    then show ?thesis
      by (rule DEC_code[OF _ _ _ st])
  next
    assume z: "(\<forall>x \<in> set dt. x = 0) \<and> Ld = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pool_of s (unat tz1 + j) = Some (99, 1, nn, tt))"
    have w: "walk99 17 (pool_of s) (unat tz1) (nat (int Ld)) (pbit cs) j"
      using walk99_zero[of "pool_of s" "unat tz1"] z by simp
    show ?thesis
      by (rule runs_to_weaken[OF DEC_walk99[OF st _ _ w]]) (use z in simp_all)
  qed
qed

subsection \<open>Steps of the specification\<close>

lemma ic_lit_step:
  assumes "decode_sym lt bs j = Some (sy, j1)" "sy < 256" "inflate_codes lt dt bs j1 = Some (ts, i'')"
  shows "inflate_codes lt dt bs j = Some (Lit (of_nat sy) # ts, i'')"
  by (subst inflate_codes.simps) (use assms in simp)

lemma ic_eob_step:
  assumes "decode_sym lt bs j = Some (256, j1)"
  shows "inflate_codes lt dt bs j = Some ([], j1)"
  by (subst inflate_codes.simps) (use assms in simp)

lemma ic_copy_step:
  assumes "decode_sym lt bs j = Some (sy, j1)" "256 < sy" "sy < 286"
    and "get_bits bs j1 (len_extra ! (sy - 257)) = Some (e, j2)" "decode_sym dt bs j2 = Some (d, j3)" "d < 30"
    and "get_bits bs j3 (dist_extra ! d) = Some (e', j4)" "inflate_codes lt dt bs j4 = Some (ts, i'')"
  shows "inflate_codes lt dt bs j = Some (Copy (len_base ! (sy - 257) + e) (dist_base ! d + e') # ts, i'')"
  by (subst inflate_codes.simps) (use assms in simp)

subsection \<open>One code, for any input\<close>

definition ic_postT :: "byte list \<Rightarrow> byte list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow>
    ((int + ulg \<times> 32 word \<times> 32 word) option, ulg \<times> 32 word \<times> 32 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ic_postT obs cs lt dt j os s r t \<longleftrightarrow> r = Exn (Inl 1) \<or>
    (dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
     ((\<exists>b k w j'. r = Exn (Inr (b, k, w)) \<and> dec_statel cs obs j' os b k w t \<and> j < j' \<and>
        (j' \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) j = Some ([], j'))) \<or>
      (\<exists>b k w j' tok os'. r = Result (b, k, w) \<and> dec_statel cs obs j' os' b k w t \<and> j < j' \<and>
        lz_decode [tok] os = Some os' \<and> length os' \<le> length os + 258 \<and>
        (j' \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j' = Some (ts, i'') \<longrightarrow>
           inflate_codes lt dt (bytes_bits cs) j = Some (tok # ts, i''))))))"

lemma ic_stepT:
  assumes tabs: "icT lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os b k w s"
    and room: "length obs + length os + 258 \<le> out_lim" and Ll: "Ll \<le> 16" and Ld: "Ld \<le> 16"
  shows "ic_body0 tz0 tz1 (int Ll) (int Ld) (b, k, w) \<bullet> s \<lbrace>ic_postT obs cs lt dt j os s\<rbrace>"
  unfolding ic_body0_def prod.case
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF dec_litT[OF tabs st]])
  subgoal premises p for r u
  proof -
    from p consider (err) "r = Exn (Inl 1)"
      | (ok) b1 e1 k1 t1 sy j1 bb tt where "r = Result (b1, e1, k1, t1)" "sy < 286" "j < j1"
        "pool_of s (unat t1) = Some (unat e1, bb, snd (lit_v sy), tt)" "unat e1 = fst (lit_v sy)"
        "dec_statel cs obs j1 os b1 k1 w u" "dst_cap_'' u = dst_cap_'' s" "doe u = doe s"
        "j1 \<le> 8 * length cs \<longrightarrow> decode_sym lt (bytes_bits cs) j = Some (sy, j1)"
      by blast
    then show ?thesis
    proof cases
      case err
      then show ?thesis
        by (simp add: ic_postT_def)
    next
      case ok
      have pu: "pool_of u = pool_of s"
        by (rule pool_of_doe[OF ok(8)])
      have pe: "pool_of u (unat t1) = Some (unat e1, bb, snd (lit_v sy), tt)"
        using ok(4) pu by simp
      note pn = pool_entryl[OF pe]
      show ?thesis
      proof (cases "sy < 256")
        case True
        have lv: "lit_v sy = (16, sy)"
          using True by (simp add: lit_v_def)
        have e16: "e1 = 0x10"
          using ok(5) lv by (simp add: word_unat_eq_iff)
        have rm: "length obs + length os < out_lim"
          using room ok(7) by simp
        show ?thesis
          unfolding ok(1)
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
          apply runs_to_vcg
          subgoal
            apply (rule runs_to_weaken[OF LIT_correct[OF ok(6) rm pn(1)]])
            subgoal premises w for r' t
            proof -
              obtain w' where w1: "r' = Result (b1, k1, w')" "dec_statel cs obs j1 (os @ [of_nat sy]) b1 k1 w' t"
                "dst_cap_'' t = dst_cap_'' u" "doe t = doe u"
                using w pn(3) lv by auto
              have lz1: "lz_decode [Lit (of_nat sy)] os = Some (os @ [of_nat sy])"
                by simp
              have sp: "j1 \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j1 = Some (ts, i'') \<longrightarrow>
                  inflate_codes lt dt (bytes_bits cs) j = Some (Lit (of_nat sy) # ts, i''))"
                using ok(9) ic_lit_step True by blast
              have post: "ic_postT obs cs lt dt j os s (Result (b1, k1, w')) t"
                unfolding ic_postT_def
                apply (rule disjI2)
                using w1 ok(3,7,8) lz1 sp
                by (intro conjI disjI2 exI[of _ b1] exI[of _ k1] exI[of _ w'] exI[of _ j1]
                    exI[of _ "Lit (of_nat sy)"] exI[of _ "os @ [of_nat sy]"]) simp_all
              show ?thesis
                unfolding w1(1) using post by simp
            qed
            done
          subgoal using e16 by simp
          subgoal using e16 by simp
          done
      next
        case nlit: False
        show ?thesis
        proof (cases "sy = 256")
          case True
          have lv: "lit_v sy = (15, 256)"
            using True by (simp add: lit_v_def)
          have e15: "e1 = 0xF" "e1 \<noteq> 0x10"
            using ok(5) lv by (simp_all add: word_unat_eq_iff)
          have sp: "j1 \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) j = Some ([], j1)"
            using ok(9) ic_eob_step True by blast
          show ?thesis
            unfolding ok(1)
            apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
            apply runs_to_vcg
            subgoal using e15 by simp
            subgoal using e15 ok(3,6,7,8) sp unfolding ic_postT_def by auto
            subgoal using e15 by simp
            done
        next
          case nE: False
          have sy2: "256 < sy"
            using nlit nE by simp
          define kk where "kk = sy - 257"
          have k29: "kk < 29"
            using ok(2) sy2 by (simp add: kk_def)
          have lv: "lit_v sy = (len_extra ! kk, len_base ! kk)"
            using nlit nE by (simp add: lit_v_def kk_def)
          have lx: "len_extra ! kk \<le> 5"
            by (rule len_extra_le[OF k29])
          have e1v: "unat e1 = len_extra ! kk"
            using ok(5) lv by simp
          have e1n: "e1 \<noteq> 0x10" "e1 \<noteq> 0xF"
            using e1v lx by (auto simp: word_unat_eq_iff)
          have n16: "e1 \<le> 16" and lx16': "e1 < 0x11"
            using e1v lx by (simp_all add: word_le_nat_alt word_less_nat_alt)
          have lx16: "len_extra ! kk \<le> 16"
            using lx by simp
          have pe1: "pool_of s (unat t1) = Some (unat e1, bb, len_base ! kk, tt)"
            using ok(4) lv by simp
          define e where "e = pbits cs j1 (len_extra ! kk)"
          define j2 where "j2 = j1 + len_extra ! kk"
          define LEN where "LEN = len_base ! kk + e"
          have LL: "3 \<le> LEN" "LEN \<le> 258"
          proof -
            have "e < 2 ^ (len_extra ! kk)"
              using pbits_less unfolding e_def by simp
            then show "3 \<le> LEN" "LEN \<le> 258"
              using len_min[OF k29] unfolding LEN_def by simp_all
          qed
          show ?thesis
            unfolding ok(1)
            apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
            apply runs_to_vcg
            subgoal using e1n by simp
            subgoal using e1n by simp
            apply (simp only: e1n simp_thms if_False)
            apply (rule runs_to_weaken[OF NB_full[OF ok(6)[unfolded dec_statel_r, THEN conjunct1] ok(6)[unfolded dec_statel_r, THEN conjunct2] n16]])
            subgoal premises p2 for r2 u2
            proof -
              obtain b2 k2 where q2: "r2 = Result (b2, k2)" "dec_statelr cs obs j1 os b2 k2 w u2" "e1 \<le> k2"
                "dst_cap_'' u2 = dst_cap_'' u" "doe u2 = doe u" "la (max 7 (unat e1 - 1)) k2 u2"
                using p2 by blast
              have pu2: "pool_of u2 = pool_of s"
                using pool_of_doe[OF q2(5)] pu by simp
              have pe2: "pool_of u2 (unat t1) = Some (unat e1, bb, len_base ! kk, tt)"
                using pe1 pu2 by simp
              note pn2 = pool_entryl[OF pe2]
              have ok2: "dec_oklr cs j1 b2 k2 u2"
                using q2(2) by (simp add: dec_statelr_def)
              have bk2: "len_extra ! kk \<le> unat k2"
                using q2(3) e1v by (simp add: word_le_nat_alt)
              have rb: "unat (u32_of_ulg b2 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e1])) = e"
                using read_bitsl[OF ok2 bk2 lx16] e1v unfolding e_def by (simp add: pbits_sbits)
              have nv: "UCAST(16 \<rightarrow> 32) (n_C (hp u2 t1)) + (u32_of_ulg b2 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e1])) = of_nat LEN"
                using pn2(2) rb unfolding LEN_def by (metis of_nat_add word_unat.Rep_inverse)
              have st3: "dec_statel cs obs j2 os (b2 >> unat e1) (k2 - e1) w u2"
                using DUMPBITS_statelr[OF q2(2) q2(3)] la_need_dump[OF q2(6) q2(3)] e1v unfolding j2_def
                by (simp add: dec_statel_r)
              have tabs2: "icT lt dt Ll Ld tz0 tz1 (pool_of u2)"
                using tabs pu2 by simp
              show ?thesis
                unfolding q2(1)
                apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                apply runs_to_vcg
                subgoal using lx16' by simp
                subgoal by (rule pn2(1))
                apply (simp only: nv)
                apply (rule runs_to_weaken[OF dec_distT[OF tabs2 st3]])
                subgoal premises p3 for r3 u3
                proof -
                  from p3 consider (derr) "r3 = Exn (Inl 1)"
                    | (dok) b3 e3 k3 t3 d j3 bb3 tt3 where "r3 = Result (b3, e3, k3, t3)" "d < 30" "j2 < j3"
                      "pool_of u2 (unat t3) = Some (unat e3, bb3, snd (dist_v d), tt3)" "unat e3 = fst (dist_v d)"
                      "dec_statel cs obs j3 os b3 k3 w u3" "dst_cap_'' u3 = dst_cap_'' u2" "doe u3 = doe u2"
                      "j3 \<le> 8 * length cs \<longrightarrow> decode_sym dt (bytes_bits cs) j2 = Some (d, j3)"
                    by blast
                  then show ?thesis
                  proof cases
                    case derr
                    then show ?thesis
                      by (simp add: ic_postT_def)
                  next
                    case dok
                    have dx: "dist_extra ! d \<le> 13"
                      by (rule dist_extra_le[OF dok(2)])
                    have e3v: "unat e3 = dist_extra ! d"
                      using dok(5) by (simp add: dist_v_def)
                    have dx16: "e3 \<le> 16" "dist_extra ! d \<le> 16" "e3 < 0x11"
                      using e3v dx by (simp_all add: word_le_nat_alt word_less_nat_alt)
                    define e' where "e' = pbits cs j3 (dist_extra ! d)"
                    define j4 where "j4 = j3 + dist_extra ! d"
                    define DIST where "DIST = dist_base ! d + e'"
                    have DM: "DIST \<le> 32768"
                    proof -
                      have "e' < 2 ^ (dist_extra ! d)"
                        using pbits_less unfolding e'_def by simp
                      then show ?thesis
                        using dist_max[OF dok(2)] unfolding DIST_def by simp
                    qed
                    have D1: "1 \<le> DIST"
                    proof -
                      have "list_all (\<lambda>d. 1 \<le> dist_base ! d) [0..<30]"
                        by (simp add: dist_base_def upt_conv_Cons)
                      then have "1 \<le> dist_base ! d"
                        using dok(2) by (auto simp: list_all_iff)
                      then show ?thesis
                        unfolding DIST_def by simp
                    qed
                    have spec: "j4 \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j4 = Some (ts, i'') \<longrightarrow>
                        inflate_codes lt dt (bytes_bits cs) j = Some (Copy LEN DIST # ts, i''))"
                    proof (intro impI allI)
                      fix ts i'' assume b4: "j4 \<le> 8 * length cs" and ic: "inflate_codes lt dt (bytes_bits cs) j4 = Some (ts, i'')"
                      have b3: "j3 \<le> 8 * length cs" and b2: "j2 + len_extra ! kk \<le> 8 * length cs \<or> True"
                        using b4 by (simp_all add: j4_def)
                      have b1: "j1 \<le> 8 * length cs" and b2': "j1 + len_extra ! kk \<le> 8 * length cs"
                        using b3 dok(3) by (simp_all add: j2_def)
                      have g1: "get_bits (bytes_bits cs) j1 (len_extra ! (sy - 257)) = Some (e, j2)"
                        using pbits_get_bits[OF b2'] unfolding e_def j2_def kk_def .
                      have g2: "get_bits (bytes_bits cs) j3 (dist_extra ! d) = Some (e', j4)"
                        using pbits_get_bits[of j3 "dist_extra ! d" cs] b4 unfolding e'_def j4_def by simp
                      show "inflate_codes lt dt (bytes_bits cs) j = Some (Copy LEN DIST # ts, i'')"
                        using ic_copy_step[OF ok(9)[rule_format, OF b1] sy2 ok(2) g1 dok(9)[rule_format, OF b3] dok(2) g2 ic]
                        unfolding LEN_def DIST_def kk_def e_def by simp
                    qed
                    have pe3: "pool_of u2 (unat t3) = Some (unat e3, bb3, dist_base ! d, tt3)"
                      using dok(4) by (simp add: dist_v_def)
                    show ?thesis
                      unfolding dok(1)
                      apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF NB_full[OF dok(6)[unfolded dec_statel_r, THEN conjunct1] dok(6)[unfolded dec_statel_r, THEN conjunct2] dx16(1)]])
                      subgoal premises p4 for r4 u4
                      proof -
                        obtain b4 k4 where q4: "r4 = Result (b4, k4)" "dec_statelr cs obs j3 os b4 k4 w u4" "e3 \<le> k4"
                          "dst_cap_'' u4 = dst_cap_'' u3" "doe u4 = doe u3" "la (max 7 (unat e3 - 1)) k4 u4"
                          using p4 by blast
                        have pu4: "pool_of u4 = pool_of s"
                          using pool_of_doe[OF q4(5)] pool_of_doe[OF dok(8)] pu2 by simp
                        have pe4: "pool_of u4 (unat t3) = Some (unat e3, bb3, dist_base ! d, tt3)"
                          using pe3 pu4 pu2 by simp
                        note pn4 = pool_entryl[OF pe4]
                        have ok4: "dec_oklr cs j3 b4 k4 u4"
                          using q4(2) by (simp add: dec_statelr_def)
                        have bk4: "dist_extra ! d \<le> unat k4"
                          using q4(3) e3v by (simp add: word_le_nat_alt)
                        have rb4: "unat (u32_of_ulg b4 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e3])) = e'"
                          using read_bitsl[OF ok4 bk4 dx16(2)] e3v unfolding e'_def by (simp add: pbits_sbits)
                        have st5: "dec_statel cs obs j4 os (b4 >> unat e3) (k4 - e3) w u4"
                          using DUMPBITS_statelr[OF q4(2) q4(3)] la_need_dump[OF q4(6) q4(3)] e3v unfolding j4_def
                          by (simp add: dec_statel_r)
                        have cap4: "dst_cap_'' u4 = dst_cap_'' s" and doe4: "doe u4 = doe s"
                          using q4(4,5) dok(7,8) q2(4,5) ok(7,8) by simp_all
                        have ok5: "out_ok obs os (u4\<lparr>outcnt_'' := w\<rparr>)" and mem5: "mem_ok u4"
                          and dk5: "dec_okl cs j4 (b4 >> unat e3) (k4 - e3) u4"
                          using st5 by (simp_all add: dec_statel_def)
                        let ?W = "unat w"
                        have W: "?W < 32768" and fr1: "fresh_'' u4 \<noteq> 0 \<longrightarrow> length os = ?W"
                          and fr0: "fresh_'' u4 = 0 \<longrightarrow> 32768 + ?W \<le> length os"
                          using ok5 by (simp_all add: out_ok_def)
                        have wb: "(u32_of_ulg b4 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e3])) = of_nat e'"
                          using rb4 by (rule word_of_unat)
                        have dwv: "w - UCAST(16 \<rightarrow> 32) (n_C (hp u4 t3)) - (u32_of_ulg b4 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e3])) =
                            w - of_nat DIST"
                          unfolding wb pn4(2) DIST_def by simp
                        have uD: "unat (of_nat DIST :: 32 word) = DIST"
                          using DM by (simp add: unat_of_nat_eq)
                        have usub: "unat (w - of_nat DIST) = (if DIST \<le> ?W then ?W - DIST else ?W + 4294967296 - DIST)"
                          using unat_sub_if'[of w "of_nat DIST :: 32 word"] unfolding uD by simp
                        have dm: "unat (w - of_nat DIST) mod 32768 = (?W + 32768 - DIST) mod 32768"
                        proof (cases "DIST \<le> ?W")
                          case True
                          have A: "unat (w - of_nat DIST) = ?W - DIST"
                            using usub True by simp
                          have B: "?W + 32768 - DIST = (?W - DIST) + 32768"
                            using True by simp
                          show ?thesis
                            unfolding A B mod_add_self2 ..
                        next
                          case False
                          have A: "unat (w - of_nat DIST) = ?W + 4294967296 - DIST"
                            using usub False by simp
                          have B: "?W + 4294967296 - DIST = (?W + 32768 - DIST) + 131071 * 32768"
                            using False DM by simp
                          show ?thesis
                            unfolding A B mod_mult_self1 ..
                        qed
                        have Dd: "DIST \<le> length os" if nc: "\<not> (fresh_'' u4 \<noteq> 0 \<and> w \<le> w - of_nat DIST)"
                        proof (cases "fresh_'' u4 = 0")
                          case True
                          then show ?thesis
                            using fr0 DM by simp
                        next
                          case False
                          have "\<not> w \<le> w - of_nat DIST"
                            using nc False by simp
                          then have "DIST \<le> ?W"
                            using usub DM by (auto simp: word_le_nat_alt split: if_splits)
                          then show ?thesis
                            using fr1 False by simp
                        qed
                        have uL: "unat (of_nat LEN :: 32 word) = LEN"
                          using LL by (simp add: unat_of_nat_eq)
                        have rm5: "length obs + length os + unat (of_nat LEN :: 32 word) \<le> out_lim"
                          using room cap4 uL LL by simp
                        have n05: "0 < unat (of_nat LEN :: 32 word)"
                          using uL LL by simp
                        have copy_tail: "COPY (w - of_nat DIST) (of_nat LEN) w \<bullet> u4 \<lbrace>\<lambda>r t. \<forall>v. r = Result v \<longrightarrow>
                            ic_postT obs cs lt dt j os s (Result (b4 >> unat e3, k4 - e3, v)) t\<rbrace>"
                          if nc: "\<not> (fresh_'' u4 \<noteq> 0 \<and> w \<le> w - of_nat DIST)"
                        proof -
                          note ca = COPY_correct[OF ok5 mem5 D1 DM Dd[OF nc] dm n05 rm5]
                          show ?thesis
                            apply (rule runs_to_weaken[OF ca])
                            subgoal premises w for r7 t7
                            proof -
                              obtain w'' where w1: "r7 = Result w''"
                                "out_ok obs (lz_copy (unat (of_nat LEN :: 32 word)) DIST os) (t7\<lparr>outcnt_'' := w''\<rparr>)"
                                "mem_ok t7" "out_frame u4 t7"
                                using w by blast
                              have er7: "out_erase t7 = out_erase u4"
                                using w1(4) by (simp add: out_frame_def)
                              have dk7: "dec_okl cs j4 (b4 >> unat e3) (k4 - e3) t7"
                                by (rule dec_okl_out_frame[OF dk5 mem5 w1(4)])
                              have st7: "dec_statel cs obs j4 (lz_copy LEN DIST os) (b4 >> unat e3) (k4 - e3) w'' t7"
                                unfolding dec_statel_def using dk7 w1(2,3) uL by simp
                              have cap7: "dst_cap_'' t7 = dst_cap_'' s"
                                using out_erase_sel(3)[OF er7] cap4 by simp
                              have doe7: "doe t7 = doe s"
                                using doe_out[OF er7] doe4 by simp
                              have lzt: "lz_decode [Copy LEN DIST] os = Some (lz_copy LEN DIST os)"
                                using D1 Dd[OF nc] by simp
                              have jj: "j < j4"
                                using ok(3) dok(3) unfolding j2_def j4_def by simp
                              have post: "ic_postT obs cs lt dt j os s (Result (b4 >> unat e3, k4 - e3, w'')) t7"
                                unfolding ic_postT_def
                                apply (rule disjI2)
                                using st7 cap7 doe7 lzt jj spec LL
                                by (intro conjI disjI2 exI[of _ "b4 >> unat e3"] exI[of _ "k4 - e3"] exI[of _ w''] exI[of _ j4]
                                    exI[of _ "Copy LEN DIST"] exI[of _ "lz_copy LEN DIST os"]) simp_all
                              show ?thesis
                                unfolding w1(1) using post by simp
                            qed
                            done
                        qed
                        show ?thesis
                          unfolding q4(1)
                          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                          apply runs_to_vcg
                          subgoal using dx16 by simp
                          subgoal by (rule pn4(1))
                          apply (simp_all only: dwv)
                          subgoal by (simp add: ic_postT_def)
                          subgoal premises nc by (rule runs_to_weaken[OF copy_tail]) (use nc in auto)
                          subgoal premises nc by (rule runs_to_weaken[OF copy_tail]) (use nc in auto)
                          done
                      qed
                      done
                  qed
                qed
                done
            qed
            done
        qed
      qed
    qed
  qed
  done

lemma statel_eof_pos:
  assumes "dec_statel cs obs j os b k w s" "src_eof_'' s = 0"
  shows "j \<le> 8 * length cs"
proof -
  have ok: "dec_oklr cs j b k s"
    using assms(1) by (simp add: dec_statel_def dec_okl_def)
  have ib: "inb_ok cs ((j + unat k) div 8) s" and md: "(j + unat k) mod 8 = 0"
    using ok by (simp_all add: dec_oklr_def)
  have "(j + unat k) div 8 \<le> length cs"
    using ib assms(2) by (auto simp: inb_ok_def eof_ok_def)
  then have "j + unat k \<le> 8 * length cs"
    using md by (metis div_mult_mod_eq add_0_right mult.commute mult_le_mono2)
  then show ?thesis
    by simp
qed

definition jpos :: "lifted_globals \<Rightarrow> 32 word \<Rightarrow> nat" where
  "jpos t k = 8 * (unat (src_pos_'' t) - (unat (insize_'' t) - unat (inptr_'' t))) - unat k"

lemma statel_jpos:
  assumes st: "dec_statel cs obs j os b k w t" and e0: "src_eof_'' t = 0"
  shows "j = jpos t k"
proof -
  define q where "q = (j + unat k) div 8"
  define m where "m = unat (insize_'' t) - unat (inptr_'' t)"
  have ok: "dec_oklr cs j b k t"
    using st by (simp add: dec_statel_def dec_okl_def)
  have ib: "inb_ok cs q t" and md: "(j + unat k) mod 8 = 0"
    using ok by (simp_all add: dec_oklr_def q_def)
  have sp: "unat (src_pos_'' t) = min (length cs) (q + m)" and pad: "length cs < q + m \<longrightarrow> m = 0"
    and qe: "q \<le> length cs"
    using ib e0 by (auto simp: inb_ok_def eof_ok_def Let_def m_def)
  have "q + m \<le> length cs"
    using pad qe by (cases "length cs < q + m") simp_all
  then have "q = unat (src_pos_'' t) - m"
    using sp by simp
  moreover have "8 * q = j + unat k"
    using md unfolding q_def by (metis div_mult_mod_eq add_0_right mult.commute)
  ultimately show ?thesis
    unfolding jpos_def m_def by simp
qed

subsection \<open>The loop\<close>

lemma ic_body_eof:
  assumes "src_eof_'' s \<noteq> 0"
  shows "ic_body tz0 tz1 bl bd v \<bullet> s \<lbrace>\<lambda>r t. r = Exn (Inl 1)\<rbrace>"
  using assms unfolding ic_body_def by (cases v) (simp, runs_to_vcg, simp)

lemma lz_decode_snoc:
  assumes "lz_decode toks os = Some os1" "lz_decode [tok] os1 = Some os'"
  shows "lz_decode (toks @ [tok]) os = Some os'"
  using assms
proof (induction toks os rule: lz_decode.induct)
  case (3 l d ts out)
  then show ?case by (simp split: if_splits)
qed simp_all

theorem inflate_codes_total:
  assumes tabs: "icT lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_state cs obs i os s"
    and Ll: "Ll \<le> 16" and Ld: "Ld \<le> 16"
    and RL: "8 * length cs < R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
  shows "inflate_codes' tz0 tz1 (int Ll) (int Ld) \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or>
     (\<exists>i' os' toks. dec_state cs obs i' os' t \<and> i < i' \<and> lz_decode toks os = Some os' \<and>
        length obs + length os' + 258 * (R - i') \<le> out_lim \<and>
        (i' \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) i = Some (toks, i')) \<and>
        pool_of t = pool_of s \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s)\<rbrace>"
proof -
  define W where "W = (\<lambda>t (v :: ulg \<times> 32 word \<times> 32 word). case v of (b, k, w) \<Rightarrow>
    \<exists>j os1 toks. dec_statel cs obs j os1 b k w t \<and> i \<le> j \<and> lz_decode toks os = Some os1 \<and>
      length obs + length os1 + 258 * (R - j) \<le> out_lim \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
      (j \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j = Some (ts, i'') \<longrightarrow>
         inflate_codes lt dt (bytes_bits cs) i = Some (toks @ ts, i''))))"
  define E where "E = (\<lambda>t (v :: ulg \<times> 32 word \<times> 32 word). case v of (b, k, w) \<Rightarrow>
    \<exists>j os1 toks. dec_statel cs obs j os1 b k w t \<and> i < j \<and> lz_decode toks os = Some os1 \<and>
      length obs + length os1 + 258 * (R - j) \<le> out_lim \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
      (j \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) i = Some (toks, j)))"
  define LI where "LI = (\<lambda>(r :: ((int + ulg \<times> 32 word \<times> 32 word) option, ulg \<times> 32 word \<times> 32 word) exception_or_result)
      (t :: lifted_globals).
    (\<forall>v. r = Result v \<longrightarrow> W t v) \<and> (\<forall>b k w. r = Exn (Inr (b, k, w)) \<longrightarrow> E t (b, k, w)) \<and>
    (\<forall>x. r = Exn (Inl x) \<longrightarrow> x = 1))"
  define \<mu> where "\<mu> = (\<lambda>(v :: ulg \<times> 32 word \<times> 32 word) (t :: lifted_globals).
    case v of (b, k, w) \<Rightarrow> if src_eof_'' t \<noteq> 0 then 0 else Suc (R - jpos t k))"
  have st0: "dec_statel cs obs i os (bb_'' s) (bk_'' s) (outcnt_'' s) s"
    using st by (simp add: dec_state_statel)
  have L17: "int Ll < 17" "0 \<le> int Ll" "int Ld < 17" "0 \<le> int Ld"
    using Ll Ld by simp_all
  show ?thesis
    unfolding inflate_codes_eq
    apply runs_to_vcg
    subgoal using L17 by simp
    subgoal using L17 by simp
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v, t). \<mu> v t)"])
    subgoal by simp
    subgoal unfolding LI_def W_def using st0 bud
      by (simp, intro exI[of _ i] exI[of _ os] conjI exI[of _ "[]"]) simp_all
    subgoal by simp
    subgoal premises p for e t
    proof (cases e)
      case (Inl x)
      have "x = 1"
        using p Inl unfolding LI_def by simp
      then show ?thesis
        using Inl by simp
    next
      case (Inr v)
      obtain b k w where v: "v = (b, k, w)"
        by (cases v)
      obtain j os1 toks where stl: "dec_statel cs obs j os1 b k w t" and ij: "i < j" and lz: "lz_decode toks os = Some os1"
        and bu: "length obs + length os1 + 258 * (R - j) \<le> out_lim" and cap: "dst_cap_'' t = dst_cap_'' s"
        and de: "doe t = doe s" and sp: "j \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) i = Some (toks, j)"
        using p Inr v unfolding LI_def E_def by blast
      have pt: "pool_of t = pool_of s"
        by (rule pool_of_doe[OF de])
      show ?thesis
        unfolding Inr v
        apply simp
        apply runs_to_vcg
        using statel_writeback[OF stl] ij lz bu cap de pt sp by blast
    qed
    subgoal premises p for v t
    proof -
      obtain b k w where v: "v = (b, k, w)"
        by (cases v)
      obtain j os1 toks where stl: "dec_statel cs obs j os1 b k w t" and ij: "i \<le> j" and lz: "lz_decode toks os = Some os1"
        and bu: "length obs + length os1 + 258 * (R - j) \<le> out_lim" and cap: "dst_cap_'' t = dst_cap_'' s"
        and de: "doe t = doe s"
        and sp: "j \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j = Some (ts, i'') \<longrightarrow>
           inflate_codes lt dt (bytes_bits cs) i = Some (toks @ ts, i''))"
        using p v unfolding LI_def W_def by blast
      show ?thesis
      proof (cases "src_eof_'' t = 0")
        case False
        show ?thesis
          unfolding v by (rule runs_to_weaken[OF ic_body_eof[OF False]]) (simp add: LI_def)
      next
        case e0: True
        have j8: "j \<le> 8 * length cs"
          by (rule statel_eof_pos[OF stl e0])
        have jp: "jpos t k = j"
          using statel_jpos[OF stl e0] by simp
        have room: "length obs + length os1 + 258 \<le> out_lim"
        proof -
          have "1 \<le> R - j"
            using j8 RL by simp
          then have "258 \<le> 258 * (R - j)"
            by simp
          then show ?thesis
            using bu cap by simp
        qed
        have pt: "pool_of t = pool_of s"
          by (rule pool_of_doe[OF de])
        have tabs': "icT lt dt Ll Ld tz0 tz1 (pool_of t)"
          using tabs pt by simp
        note step = ic_stepT[OF tabs' stl room Ll Ld]
        show ?thesis
          unfolding v ic_body_def prod.case
          apply (rule runs_to_eof_skip[OF e0])
          apply (rule runs_to_weaken[OF step])
          subgoal premises q for r u
          proof -
            from q[unfolded ic_postT_def] consider (err) "r = Exn (Inl 1)"
              | (eob) b' k' w' j' where "dst_cap_'' u = dst_cap_'' t" "doe u = doe t" "r = Exn (Inr (b', k', w'))"
                "dec_statel cs obs j' os1 b' k' w' u" "j < j'"
                "j' \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) j = Some ([], j')"
              | (tok) b' k' w' j' tok os' where "dst_cap_'' u = dst_cap_'' t" "doe u = doe t" "r = Result (b', k', w')"
                "dec_statel cs obs j' os' b' k' w' u" "j < j'" "lz_decode [tok] os1 = Some os'" "length os' \<le> length os1 + 258"
                "j' \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j' = Some (ts, i'') \<longrightarrow>
                   inflate_codes lt dt (bytes_bits cs) j = Some (tok # ts, i''))"
              by blast
            then show ?thesis
            proof cases
              case err
              then show ?thesis
                unfolding LI_def by simp
            next
              case eob
              have "E u (b', k', w')"
                unfolding E_def prod.case
                apply (rule exI[of _ j'])
                apply (rule exI[of _ os1])
                apply (rule exI[of _ toks])
                using eob ij lz bu cap de sp by (auto intro: diff_le_mono2 order.trans[OF _ bu])
              then show ?thesis
                unfolding LI_def using eob(3) by simp
            next
              case tok
              have lz': "lz_decode (toks @ [tok]) os = Some os'"
                by (rule lz_decode_snoc[OF lz tok(6)])
              have bu': "length obs + length os' + 258 * (R - j') \<le> out_lim"
              proof -
                have "1 \<le> R - j"
                  using j8 RL by simp
                then have "258 + 258 * (R - j') \<le> 258 * (R - j)"
                  using tok(5) by (simp add: diff_mult_distrib2)
                then show ?thesis
                  using bu tok(7) by simp
              qed
              have sp': "j' \<le> 8 * length cs \<longrightarrow> (\<forall>ts i''. inflate_codes lt dt (bytes_bits cs) j' = Some (ts, i'') \<longrightarrow>
                  inflate_codes lt dt (bytes_bits cs) i = Some ((toks @ [tok]) @ ts, i''))"
                using tok(8) sp j8 by auto
              have Wu: "W u (b', k', w')"
                unfolding W_def prod.case
                apply (rule exI[of _ j'])
                apply (rule exI[of _ os'])
                apply (rule exI[of _ "toks @ [tok]"])
                using tok ij lz' bu' cap de sp' by simp
              have mu: "\<mu> (b', k', w') u < \<mu> (b, k, w) t"
              proof (cases "src_eof_'' u = 0")
                case True
                have "jpos u k' = j'"
                  using statel_jpos[OF tok(4) True] by simp
                then show ?thesis
                  unfolding \<mu>_def using True e0 jp tok(5) j8 RL by simp
              next
                case False
                then show ?thesis
                  unfolding \<mu>_def using e0 by simp
              qed
              show ?thesis
                unfolding LI_def using tok(3) Wu mu by simp
            qed
          qed
          done
      qed
    qed
    done
qed

section \<open>Stored blocks on any input\<close>

lemma read16p:
  assumes "dec_statelr cs obs j os b k w t" "16 \<le> k"
  shows "unat (b AND 0xFFFF) = pbits cs j 16"
proof -
  have bo: "buf_ok cs j (unat k) (unat b)"
    using assms(1) by (simp add: dec_statelr_def dec_oklr_def)
  have le: "16 \<le> unat k"
    using assms(2) by (simp add: word_le_nat_alt)
  have "unat b mod 2 ^ 16 = pbits cs j 16"
    using pbits_mod[OF le] bo by (simp add: buf_ok_def)
  then show ?thesis
    by (simp add: unat_and_FFFF)
qed

lemma read_bytep:
  assumes "dec_statelr cs obs j os b k w t" "8 \<le> k"
  shows "UCAST(addr_bitsize \<rightarrow> 8) b = of_nat (pbits cs j 8)"
proof -
  have bo: "buf_ok cs j (unat k) (unat b)"
    using assms(1) by (simp add: dec_statelr_def dec_oklr_def)
  have le: "8 \<le> unat k"
    using assms(2) by (simp add: word_le_nat_alt)
  have "unat b mod 2 ^ 8 = pbits cs j 8"
    using pbits_mod[OF le] bo by (simp add: buf_ok_def)
  then show ?thesis
    by (simp add: ucast8_of_nat)
qed

theorem stored_total:
  assumes st: "dec_state cs obs i os s" and i8: "i \<le> 8 * length cs + 8" and RL: "8 * length cs + 2 ^ 20 \<le> R"
    and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
  shows "inflate_stored' \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or> (\<exists>xs i'. dec_state cs obs i' (os @ xs) t \<and> i < i' \<and>
    length obs + length (os @ xs) + 258 * (R - i') \<le> out_lim \<and> doe t = doe s \<and>
    (i' \<le> 8 * length cs \<longrightarrow> inflate_stored (bytes_bits cs) i = Some (map Lit xs, i')))\<rbrace>"
proof -
  let ?p = "(i + 7) div 8 * 8" and ?bs = "bytes_bits cs"
  define n where "n = pbits cs ?p 16"
  define xs where "xs = map (\<lambda>k. of_nat (pbits cs (?p + 32 + 8 * k) 8) :: byte) [0..<n]"
  define i' where "i' = ?p + 32 + 8 * n"
  have n: "n < 65536"
    using pbits_less[of cs ?p 16] unfolding n_def by simp
  have ii: "i < i'"
    unfolding i'_def by simp
  have i'R: "i' \<le> R"
  proof -
    have "?p \<le> i + 7"
      by simp
    then show ?thesis
      using i8 RL n unfolding i'_def by simp
  qed
  have room: "length obs + length os + n \<le> out_lim"
  proof -
    have "n \<le> 258 * (R - i)"
      using ii i'R unfolding i'_def by simp
    then show ?thesis
      using bud by simp
  qed
  have bu': "length obs + length (os @ xs) + 258 * (R - i') \<le> out_lim"
  proof -
    have "n + 258 * (R - i') \<le> 258 * (R - i)"
      using ii i'R unfolding i'_def by (simp add: diff_mult_distrib2)
    then show ?thesis
      using bud unfolding xs_def by simp
  qed
  have tk: "take m (drop q ?bs) = map (pbit cs) [q..<q + m]" if "q + m \<le> 8 * length cs" for q m
    using that by (intro nth_equalityI) (simp_all add: pbit_def)
  have spec: "i' \<le> 8 * length cs \<longrightarrow> inflate_stored ?bs i = Some (map Lit xs, i')"
    if nn: "pbits cs (?p + 16) 16 = 65535 - n"
  proof
    assume b: "i' \<le> 8 * length cs"
    have g1: "get_bits ?bs ?p 16 = Some (n, ?p + 16)"
      using pbits_get_bits[of ?p 16 cs] b unfolding n_def i'_def by simp
    have g2: "get_bits ?bs (?p + 16) 16 = Some (pbits cs (?p + 16) 16, ?p + 32)"
      using pbits_get_bits[of "?p + 16" 16 cs] b unfolding i'_def by simp
    have g3: "get_bytes ?bs (?p + 32) n = Some (xs, ?p + 32 + 8 * n)"
    proof -
      have "of_nat (bits_nat (take 8 (drop (?p + 32 + 8 * k) ?bs))) = (of_nat (pbits cs (?p + 32 + 8 * k) 8) :: byte)"
        if "k < n" for k
      proof -
        have "?p + 32 + 8 * k + 8 \<le> 8 * length cs"
          using that b unfolding i'_def by simp
        then show ?thesis
          using tk[of "?p + 32 + 8 * k" 8] by (simp add: pbits_def)
      qed
      then show ?thesis
        using b unfolding get_bytes_def xs_def i'_def by simp
    qed
    show "inflate_stored ?bs i = Some (map Lit xs, i')"
      unfolding inflate_stored_def using g1 g2 g3 nn unfolding i'_def by simp
  qed
  have stl: "dec_statel cs obs i os (bb_'' s) (bk_'' s) (outcnt_'' s) s"
    using st by (simp add: dec_state_statel)
  have d: "dec_ok cs i s"
    using st by (simp add: dec_state_def)
  have p: "i + unat (bk_'' s AND 7) = ?p"
  proof -
    have "unat (bk_'' s AND 7) = unat (bk_'' s) mod 8"
      using unat_and_mask_mod[of "bk_'' s" 3] by (simp add: mask_def)
    moreover have "(i + unat (bk_'' s)) mod 8 = 0"
      using d by (simp add: dec_ok_def la_def)
    ultimately show ?thesis
      using round_up_byte by simp
  qed
  have le7: "bk_'' s AND 7 \<le> bk_'' s"
    by (rule word_and_le2)
  have st0: "dec_statel cs obs ?p os (bb_'' s >> unat (bk_'' s AND 7)) (bk_'' s - (bk_'' s AND 7)) (outcnt_'' s) s"
    using DUMPBITS_statel[OF stl le7] p by simp
  note st0' = st0[unfolded dec_statel_r]
  have len_bs: "length ?bs = 8 * length cs"
    by (rule length_bytes_bits)
  have nx: "length xs = n"
    unfolding xs_def by simp
  have b7: "bk_'' s AND 7 < ulg_width"
  proof -
    have "unat (bk_'' s AND 7) < 8"
      using unat_and_mask_mod[of "bk_'' s" 3] by (simp add: mask_def)
    then show ?thesis
      by (simp add: word_less_nat_alt)
  qed
  define I where "I = (\<lambda>(b :: ulg, k :: 32 word, m :: 32 word, w :: 32 word) t. \<exists>j \<le> n. unat m = n - j \<and>
      dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b k w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s)"
  show ?thesis
    unfolding inflate_stored'_def
    apply (simp only: put_slide_bind)
    apply runs_to_vcg
    subgoal by (rule b7)
    apply (rule runs_to_weaken[OF NEEDBITS_full[OF st0'[THEN conjunct1] st0'[THEN conjunct2]]], simp)
    apply clarsimp
    subgoal premises p0 for t b' k'
    proof -
      from p0 have s1: "dec_statelr cs obs ?p os b' k' (outcnt_'' s) t" and s1l: "la 15 k' t" and s1k: "0x10 \<le> k'"
        and c1: "dst_cap_'' t = dst_cap_'' s" and d1: "doe t = doe s"
        by simp_all
      have v1: "unat (b' AND 0xFFFF) = n"
        using read16p[OF s1 s1k] unfolding n_def .
      have st2: "dec_statel cs obs (?p + 16) os (b' >> 16) (k' - 0x10) (outcnt_'' s) t"
      proof -
        have "la (max 7 (unat (0x10 :: 32 word) - 1)) k' t"
          using s1l by simp
        then have "la 7 (k' - 0x10) t"
          by (rule la_need_dump[OF _ s1k]) simp
        then show ?thesis
          using DUMPBITS_statelr[OF s1 s1k] by (simp add: dec_statel_r)
      qed
      note st2' = st2[unfolded dec_statel_r]
      show ?thesis
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF NEEDBITS_full[OF st2'[THEN conjunct1] st2'[THEN conjunct2]]], simp)
        apply clarsimp
        subgoal premises p1 for t2 b2 k2
        proof -
          from p1 have s3: "dec_statelr cs obs (?p + 16) os b2 k2 (outcnt_'' s) t2" and s3l: "la 15 k2 t2"
            and s3k: "0x10 \<le> k2"
            and c2: "dst_cap_'' t2 = dst_cap_'' s" and d2: "doe t2 = doe s"
            using c1 d1 by simp_all
          have v3: "unat (b2 AND 0xFFFF) = pbits cs (?p + 16) 16"
            using read16p[OF s3 s3k] .
          have st4: "dec_statel cs obs (?p + 32) os (b2 >> 16) (k2 - 0x10) (outcnt_'' s) t2"
          proof -
            have "la (max 7 (unat (0x10 :: 32 word) - 1)) k2 t2"
              using s3l by simp
            then have "la 7 (k2 - 0x10) t2"
              by (rule la_need_dump[OF _ s3k]) simp
            then show ?thesis
              using DUMPBITS_statelr[OF s3 s3k] by (simp add: dec_statel_r add.assoc)
          qed
          show ?thesis
            apply runs_to_vcg
            subgoal premises eqp
            proof -
            have "unat (UCAST(addr_bitsize \<rightarrow> 32) (b' AND 0xFFFF)) = unat (UCAST(addr_bitsize \<rightarrow> 32) (NOT b2 AND 0xFFFF))"
              using eqp by simp
            then have m0: "unat (NOT b2 AND 0xFFFF) = n"
              using v1 by simp
            have nn: "pbits cs (?p + 16) 16 = 65535 - n"
              using m0 v3 unat_not_and_FFFF[of b2] pbits_less[of cs "?p + 16" 16] by simp
            note spec' = spec[OF nn]
            show ?thesis
            apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((b, k, m, w), t). unat m)"])
            subgoal by simp
            subgoal
              unfolding I_def using st4 c2 d2 m0 by (auto intro!: exI[of _ 0])
            apply (simp only: split_paired_all prod.case)
            subgoal premises pe for b k m w t
            proof -
              obtain j where j: "j \<le> n" "unat m = n - j"
                and sj: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b k w t"
                and cj: "dst_cap_'' t = dst_cap_'' s" and dj: "doe t = doe s"
                using pe unfolding I_def by auto
              have jn: "j = n"
                using j pe by simp
              have tx: "take n xs = xs"
                using nx by simp
              have fin: "dec_state cs obs i' (os @ xs) (t\<lparr>outcnt_'' := w, bb_'' := b, bk_'' := k\<rparr>)"
                using statel_writeback[OF sj] jn tx unfolding i'_def by simp
              show ?thesis
                using fin dj ii bu' spec' by (simp add: runs_to_iff) blast
            qed
            apply (simp only: split_paired_all prod.case)
            subgoal premises pb for b k m w t
            proof -
              obtain j where j: "j \<le> n" "unat m = n - j"
                and sj: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b k w t"
                and cj: "dst_cap_'' t = dst_cap_'' s" and dj: "doe t = doe s"
                using pb unfolding I_def by auto
              have m0': "m \<noteq> 0"
                using pb by simp
              have jn: "j < n"
                using j m0' by (simp add: unat_eq_zero[symmetric])
              have roomj: "length obs + length (os @ take j xs) < out_lim"
                using room jn nx cj by simp
              have um: "unat (m - 1) = n - Suc j"
              proof -
                have "unat (m - 1) = unat m - 1"
                  using m0' by (simp add: unat_minus_one)
                then show ?thesis
                  using j by simp
              qed
              show ?thesis
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF NEEDBITS_full[OF sj[unfolded dec_statel_r, THEN conjunct1]
                    sj[unfolded dec_statel_r, THEN conjunct2]]], simp)
                apply clarsimp
                subgoal premises pn for t3 b3 k3
                proof -
                  from pn have s5: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b3 k3 w t3"
                    and k8: "8 \<le> k3" and c3: "dst_cap_'' t3 = dst_cap_'' s" and d3: "doe t3 = doe s"
                    using cj dj by (simp_all add: dec_statel_r)
                  have byte: "UCAST(addr_bitsize \<rightarrow> 8) b3 = xs ! j"
                  proof -
                    have "UCAST(addr_bitsize \<rightarrow> 8) b3 = of_nat (pbits cs (?p + 32 + 8 * j) 8)"
                      using read_bytep[OF s5[unfolded dec_statel_r, THEN conjunct1] k8] .
                    then show ?thesis
                      using jn unfolding xs_def by simp
                  qed
                  have room3: "length obs + length (os @ take j xs) < out_lim"
                    using roomj c3 cj by simp
                  show ?thesis
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF put_slide_full[OF s5 room3]])
                    apply clarsimp
                    subgoal premises pw for w4 t4
                    proof -
                      from pw have s6: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs @ [UCAST(addr_bitsize \<rightarrow> 8) b3]) b3 k3 w4 t4"
                        and c4: "dst_cap_'' t4 = dst_cap_'' s" and d4: "doe t4 = doe s"
                        using c3 d3 by simp_all
                      have "dec_statel cs obs (?p + 32 + 8 * j + unat (8 :: 32 word)) (os @ take j xs @ [UCAST(addr_bitsize \<rightarrow> 8) b3])
                              (b3 >> unat (8 :: 32 word)) (k3 - 8) w4 t4"
                        using DUMPBITS_statel[OF s6 k8] .
                      then have s7: "dec_statel cs obs (?p + 32 + 8 * Suc j) (os @ take (Suc j) xs) (b3 >> 8) (k3 - 8) w4 t4"
                        using byte jn nx by (simp add: take_Suc_conv_app_nth add.assoc)
                      have "unat (m - 1) < unat m"
                        using um j jn by simp
                      then show ?thesis
                        unfolding I_def using s7 c4 d4 um jn by (auto intro!: exI[of _ "Suc j"])
                    qed
                    done
                qed
                done
            qed
            done
            qed
            done
        qed
        done
    qed
    done
qed

section \<open>The values of all codes\<close>

lemma symv_lit_99:
  assumes ct: "ctabs_ok s" and v: "286 \<le> v" "v < 288"
  shows "fst (symv (heap_w16 s) 257 LBp LEp v) = 99"
proof -
  have uv: "unat (of_nat v :: 32 word) = v"
    using v by (simp add: unat_of_nat_eq)
  have lt: "\<not> (of_nat v :: 32 word) < 257"
    using uv v by (simp add: word_less_nat_alt)
  have ud: "uint ((of_nat v :: 32 word) - 257) = int (v - 257)"
  proof -
    have "unat ((of_nat v :: 32 word) - 257) = v - 257"
      using v uv by (simp add: unat_sub word_le_nat_alt)
    then show ?thesis
      unfolding uint_nat by simp
  qed
  have i31: "v - 257 < 31"
    using v by simp
  have tl: "tab16 s LEp cplext_v"
    using ct by (simp add: ctabs_ok_def)
  have c99: "cplext_v ! (v - 257) = 99"
  proof -
    have "v - 257 = 29 \<or> v - 257 = 30"
      using v by linarith
    then show ?thesis
      by (auto simp: cplext_v_def)
  qed
  have ue: "unat (UCAST(16 \<rightarrow> 8) (heap_w16 s (LEp +\<^sub>p int (v - 257)))) = 99"
    using tab16_at(1)[OF tl, of "v - 257"] i31 c99 by (simp add: unat_ucast)
  show ?thesis
    using lt ud ue by (simp add: symv_def Let_def)
qed

lemma vals_ok_symv:
  assumes G1: "1 \<le> G" and lsG: "\<forall>x \<in> set ls. x \<le> G"
    and sv: "\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv h sa d e v"
    and dm: "\<forall>m < length (hks ls G (2 ^ G - kraft G ls)). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0)"
    and ok: "\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> (v < lim \<longrightarrow> symv h sa d e v = vf v) \<and>
      (lim \<le> v \<longrightarrow> fst (symv h sa d e v) = 99)"
    and vf16: "\<forall>v < lim. fst (vf v) \<le> 16"
  shows "vals_ok ls G V lim vf"
  unfolding vals_ok_def
proof (intro allI impI conjI)
  fix m assume m: "m < length (hks ls G (2 ^ G - kraft G ls))"
  show "fst (V m) \<le> 16 \<or> fst (V m) = 99"
  proof (cases "m < length (syms ls G)")
    case True
    note p = syms_props[OF True]
    have im: "idx ls (syms ls G ! m) = m"
      by (rule idx_syms[OF True])
    have Vm: "V m = symv h sa d e (syms ls G ! m)"
      using sv p im by force
    show ?thesis
      using ok p vf16 Vm by (cases "syms ls G ! m < lim") force+
  next
    case False
    then show ?thesis
      using dm m by simp
  qed
  assume f: "fst (V m) \<le> 16"
  show mN: "m < length (syms ls G)"
  proof (rule ccontr)
    assume "\<not> m < length (syms ls G)"
    then show False
      using dm m f by simp
  qed
  note p = syms_props[OF mN]
  have im: "idx ls (syms ls G ! m) = m"
    by (rule idx_syms[OF mN])
  have Vm: "V m = symv h sa d e (syms ls G ! m)"
    using sv p im by force
  show sl: "syms ls G ! m < lim"
  proof (rule ccontr)
    assume "\<not> syms ls G ! m < lim"
    then have "fst (symv h sa d e (syms ls G ! m)) = 99"
      using ok p by force
    then show False
      using f Vm by simp
  qed
  show "V m = vf (syms ls G ! m)"
    using Vm ok p sl by force
qed

subsection \<open>Stack slots of a block on any input\<close>

lemma stack4_wrapT:
  fixes s :: lifted_globals
  assumes B: "\<And>y tlp tdp blp bdp. same_valid (heap_typing y) (heap_typing s) \<Longrightarrow>
      y\<lparr>heap_w32 := heap_w32 s, heap_typing := heap_typing s\<rparr> = s \<Longrightarrow>
      IS_VALID(32 word) y tlp \<Longrightarrow> IS_VALID(32 word) y tdp \<Longrightarrow> IS_VALID(32 word) y (mptr blp) \<Longrightarrow>
      IS_VALID(32 word) y (mptr bdp) \<Longrightarrow> tlp \<noteq> tdp \<Longrightarrow> tlp \<noteq> mptr blp \<Longrightarrow> tdp \<noteq> mptr blp \<Longrightarrow>
      tlp \<noteq> mptr bdp \<Longrightarrow> tdp \<noteq> mptr bdp \<Longrightarrow> mptr blp \<noteq> mptr bdp \<Longrightarrow>
      body tlp tdp blp bdp \<bullet> y \<lbrace>\<lambda>r u. r \<noteq> Result 0 \<or> (Q r u \<and> ble u = ble y \<and>
        (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 u p = heap_w32 y p))\<rbrace>"
    and Qrel: "\<And>r u u'. Q r u \<Longrightarrow> same_valid (heap_typing u') (heap_typing u) \<Longrightarrow>
      u'\<lparr>heap_w32 := heap_w32 u, heap_typing := heap_typing u\<rparr> = u \<Longrightarrow> Q r u'"
  shows "heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV)
     (\<lambda>tlp. heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>s. UNIV)
       (\<lambda>tdp. heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>sa. UNIV)
         (\<lambda>blp. heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>sb. UNIV)
           (\<lambda>bdp. body tlp tdp blp bdp)))) \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or> (Q r t \<and> ble t = ble s \<and>
             (\<forall>p. IS_VALID(32 word) s p \<longrightarrow> heap_w32 t p = heap_w32 s p))\<rbrace>"
  apply (rule w32.runs_to_with_fresh_stack_ptr(1))
  apply (rule w32.runs_to_with_fresh_stack_ptr(1))
  apply (rule sw32.runs_to_with_fresh_stack_ptr(1))
  apply (rule sw32.runs_to_with_fresh_stack_ptr(1))
  subgoal premises A for d1 tlp vs1 d2 tdp vs2 d3 blp vs3 d4 bdp vs4
  proof -
    have a1: "(tlp, d1) \<in> stack_allocs 1 \<S> TYPE(32 word) (heap_typing s)"
      and a2: "(tdp, d2) \<in> stack_allocs 1 \<S> TYPE(32 word) d1"
      and a3: "(blp, d3) \<in> stack_allocs 1 \<S> TYPE(32 signed word) d2"
      and a4: "(bdp, d4) \<in> stack_allocs 1 \<S> TYPE(32 signed word) d3"
      using A by simp_all
    have nbs: "typ_uinfo_t TYPE(32 signed word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
      using typ_ne_sb(2) by (simp add: typ_s32)
    have sv: "same_valid d4 (heap_typing s)"
      using acqs32_sv[OF a4] acqs32_sv[OF a3] acq32_sv[OF a2] acq32_sv[OF a1] by (blast intro: same_valid_trans)
    have v1: "ptr_valid d1 tlp"
      by (rule acq_valid_new[OF a1 typ_ne_sb(2)])
    have v2: "ptr_valid d2 tdp" "ptr_valid d2 tlp"
      by (rule acq_valid_new[OF a2 typ_ne_sb(2)]) (rule acq_valid_old[OF a2 typ_ne_sb(2) v1])
    have v3: "ptr_valid d3 blp" "ptr_valid d3 tdp" "ptr_valid d3 tlp"
      by (rule acq_valid_new[OF a3 nbs]) (rule acq_valid_old[OF a3 typ_ne_sb(2) v2(1)], rule acq_valid_old[OF a3 typ_ne_sb(2) v2(2)])
    have v4: "ptr_valid d4 bdp" "ptr_valid d4 blp" "ptr_valid d4 tdp" "ptr_valid d4 tlp"
      by (rule acq_valid_new[OF a4 nbs]) (rule acq_valid_old[OF a4 nbs v3(1)], rule acq_valid_old[OF a4 typ_ne_sb(2) v3(2)],
          rule acq_valid_old[OF a4 typ_ne_sb(2) v3(3)])
    have v4m: "ptr_valid d4 (mptr bdp)" "ptr_valid d4 (mptr blp)"
      by (subst valid_mptr, rule v4(1)) (subst valid_mptr, rule v4(2))
    have ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr blp" "tdp \<noteq> mptr blp" "tlp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp"
      "mptr blp \<noteq> mptr bdp"
      using acq_new_ne[OF a2 typ_ne_sb(2) v1] acqs32_ne32[OF a3 v2(2)] acqs32_ne32[OF a3 v2(1)]
        acqs32_ne32[OF a4 v3(3)] acqs32_ne32[OF a4 v3(2)] acqs32_nes32[OF a4 v3(1)]
      by simp_all
    define A4 where "A4 = heap_s32.stack_ptr_acquire 1 vs4 bdp d4 (heap_s32.stack_ptr_acquire 1 vs3 blp d3
      (heap_w32.stack_ptr_acquire 1 vs2 tdp d2 (heap_w32.stack_ptr_acquire 1 vs1 tlp d1 s)))"
    have hA: "heap_typing A4 = d4"
      by (simp add: A4_def)
    have eA: "A4\<lparr>heap_w32 := heap_w32 s, heap_typing := heap_typing s\<rparr> = s"
      by (simp add: A4_def)
    have svA: "same_valid (heap_typing A4) (heap_typing s)"
      using sv hA by simp
    note TA = stk_transport[OF svA eA]
    have body: "body tlp tdp blp bdp \<bullet> A4 \<lbrace>\<lambda>r u. r \<noteq> Result 0 \<or> (Q r u \<and> ble u = ble A4 \<and>
        (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 u p = heap_w32 A4 p))\<rbrace>"
      by (rule B[OF svA eA]) (use v4 v4m hA ne in simp_all)
    have old: "p \<noteq> tlp \<and> p \<noteq> tdp \<and> p \<noteq> mptr blp \<and> p \<noteq> mptr bdp" if vp: "ptr_valid (heap_typing s) p" for p
    proof -
      have "ptr_valid d1 p" "ptr_valid d2 p" "ptr_valid d3 p"
        using acq_valid_old[OF a1 typ_ne_sb(2) vp] acq_valid_old[OF a2 typ_ne_sb(2)] acq_valid_old[OF a3 typ_ne_sb(2)]
        by blast+
      then show ?thesis
        using acq_new_ne[OF a1 typ_ne_sb(2) vp] acq_new_ne[OF a2 typ_ne_sb(2)] acqs32_ne32[OF a3] acqs32_ne32[OF a4]
        by blast
    qed
    show ?thesis
      apply (rule runs_to_weaken[OF body[unfolded A4_def]])
      subgoal premises P0 for r u
      proof (cases "r = Result 0")
        case False
        then show ?thesis
          by simp
      next
        case True
        then have P: "Q r u \<and> ble u = ble A4 \<and>
          (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 u p = heap_w32 A4 p)"
          using P0 by (simp add: A4_def)
        have P': "Q r u" "ble u = ble A4"
          "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 u p = heap_w32 A4 p"
          using P by simp_all
        have hu: "heap_typing u = d4"
          using ble_sel(3)[OF P'(2)] hA by simp
        define F where "F = heap_w32.stack_ptr_release 1 tlp (heap_w32.stack_ptr_release 1 tdp
          (heap_s32.stack_ptr_release 1 blp (heap_s32.stack_ptr_release 1 bdp u)))"
        have hF: "heap_typing F = heap_typing s"
          using rel_typing[OF a1] rel_typing[OF a2] rel_typing[OF a3] rel_typing[OF a4] hu by (simp add: F_def)
        have eF: "F\<lparr>heap_w32 := heap_w32 u, heap_typing := heap_typing u\<rparr> = u"
          by (simp add: F_def)
        have svF: "same_valid (heap_typing F) (heap_typing u)"
          using sv hF hu by (simp add: same_valid_sym)
        note TF = stk_transport[OF svF eF]
        have "ble F = ble s"
          using TF(5) P'(2) TA(5) hF by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
        moreover have "Q r F"
          by (rule Qrel[OF P'(1) svF eF])
        moreover have "\<forall>p. IS_VALID(32 word) s p \<longrightarrow> heap_w32 F p = heap_w32 s p"
        proof (intro allI impI)
          fix p assume "IS_VALID(32 word) s p"
          then have "p \<noteq> tlp \<and> p \<noteq> tdp \<and> p \<noteq> mptr blp \<and> p \<noteq> mptr bdp"
            by (intro old) simp
          then show "heap_w32 F p = heap_w32 s p"
            using P'(3) by (simp add: F_def A4_def)
        qed
        ultimately show ?thesis
          using True unfolding F_def by simp
      qed
      done
  qed
  done

section \<open>Fixed blocks on any input\<close>

lemma fixed_lit_buildT:
  fixes y :: lifted_globals
  assumes ll: "\<forall>k < 288. aview (ll_'' y) k = fixed_lit_lens ! k" and slv: "slv y m = 7"
    and us: "unat (huft_used_'' y) = u" "u + 849 \<le> 0x3FFFF" and pv: "pool_valid y"
    and st: "dec_state cs obs i os y" and dc: "dst_cap_'' y = dcap" and bl: "ble y = B" and ct: "ctabs_ok y"
    and vt: "IS_VALID(32 word) y tp" and vm: "IS_VALID(32 word) y (mptr m)" and tm: "tp \<noteq> mptr m"
  shows "huft_build' 0 0x120 0x101 LBp LEp tp m \<bullet> y \<lbrace>\<lambda>r t. (r = Result 0 \<and>
    dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B \<and> slv t m = 7 \<and>
    (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p) \<and>
    (\<exists>V. tab_ok fixed_lit_lens 9 7 V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
       vals_ok fixed_lit_lens 9 V 286 lit_v) \<and>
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
  have m: "slv y m = of_nat 7" "1 \<le> (7::nat)" "(7::nat) \<le> 9"
    using slv by simp_all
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
  note hb = huft_build_tabT[OF ls n F(5) m vt vm tm sy us' pv]
  have fr: "dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B" if "hbe t = hbe y" for t
    using dec_state_hbe[OF that] hbe_dst_cap[OF that] ble_hbe[OF that] st dc bl by simp
  have hok: "huft_ok fixed_lit_lens"
    by (simp add: huft_ok_def F)
  have vo: "vals_ok fixed_lit_lens 9 V 286 lit_v"
    if "\<forall>v < length fixed_lit_lens. fixed_lit_lens ! v \<noteq> 0 \<longrightarrow> V (idx fixed_lit_lens v) = symv (heap_w16 y) 257 LBp LEp v"
       "\<forall>m < length (hks fixed_lit_lens 9 (2 ^ 9 - kraft 9 fixed_lit_lens)). length (syms fixed_lit_lens 9) \<le> m \<longrightarrow> V m = (99, 0)"
    for V
  proof (rule vals_ok_symv[OF _ _ that])
    show "\<forall>x \<in> set fixed_lit_lens. x \<le> 9"
      using fold_max_ge[of _ fixed_lit_lens 0] F(2) by auto
    show "\<forall>v < length fixed_lit_lens. fixed_lit_lens ! v \<noteq> 0 \<longrightarrow> (v < 286 \<longrightarrow> symv (heap_w16 y) 257 LBp LEp v = lit_v v) \<and>
        (286 \<le> v \<longrightarrow> fst (symv (heap_w16 y) 257 LBp LEp v) = 99)"
      using symv_lit_v[OF ct] symv_lit_99[OF ct] F(1) by auto
    show "\<forall>v < 286. fst (lit_v v) \<le> 16"
    proof (intro allI impI)
      fix v :: nat assume v: "v < 286"
      show "fst (lit_v v) \<le> 16"
      proof (cases "v < 257")
        case False
        then have "len_extra ! (v - 257) \<le> 5"
          using v by (intro len_extra_le) simp
        then show ?thesis
          using False by (simp add: lit_v_def)
      qed (simp add: lit_v_def)
    qed
  qed simp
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
    by (rule runs_to_weaken[OF hb]) (use us tbl hok vo in \<open>auto simp: F J dest: fr\<close>)
qed

lemma fixed_dist_buildT:
  fixes y :: lifted_globals
  assumes ll: "\<forall>k < 30. aview (ll_'' y) k = 5" and slv: "slv y m = 5"
    and us: "unat (huft_used_'' y) = u" "u + 33 \<le> 0x3FFFF" and pv: "pool_valid y"
    and st: "dec_state cs obs i os y" and dc: "dst_cap_'' y = dcap" and pf: "\<forall>x \<le> u. pool_of y x = pl x"
    and bl: "ble y = B" and ct: "ctabs_ok y"
    and vt: "IS_VALID(32 word) y tp" and vm: "IS_VALID(32 word) y (mptr m)" and tm: "tp \<noteq> mptr m"
  shows "huft_build' 0 0x1E 0 DBp DEp tp m \<bullet> y \<lbrace>\<lambda>r t. (r = Result 1 \<and>
    dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B \<and> slv t m = 5 \<and>
    (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p) \<and>
    (\<exists>V. tab_ok fixed_dist_lens 5 5 V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
       vals_ok fixed_dist_lens 5 V 30 dist_v) \<and>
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
  have m: "slv y m = of_nat 5" "1 \<le> (5::nat)" "(5::nat) \<le> 9"
    using slv by simp_all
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
  note hb = huft_build_tabT[OF ls n F(5) m vt vm tm sy us' pv]
  have fr: "dec_state cs obs i os t \<and> dst_cap_'' t = dcap \<and> ble t = B" if "hbe t = hbe y" for t
    using dec_state_hbe[OF that] hbe_dst_cap[OF that] ble_hbe[OF that] st dc bl by simp
  have pf': "\<forall>x \<le> u. pool_of t x = pl x" if "\<forall>x \<le> u. pool_of t x = pool_of y x" for t
    using that pf by simp
  have tbd: "tb (length (hks fixed_dist_lens 5 2)) 5 5 = 33"
    by (subst tb_GL) simp_all
  have vo: "vals_ok fixed_dist_lens 5 V 30 dist_v"
    if "\<forall>v < length fixed_dist_lens. fixed_dist_lens ! v \<noteq> 0 \<longrightarrow> V (idx fixed_dist_lens v) = symv (heap_w16 y) 0 DBp DEp v"
       "\<forall>m < length (hks fixed_dist_lens 5 (2 ^ 5 - kraft 5 fixed_dist_lens)). length (syms fixed_dist_lens 5) \<le> m \<longrightarrow> V m = (99, 0)"
    for V
  proof (rule vals_ok_symv[OF _ _ that])
    show "\<forall>x \<in> set fixed_dist_lens. x \<le> 5"
      using fold_max_ge[of _ fixed_dist_lens 0] F(2) by auto
    show "\<forall>v < length fixed_dist_lens. fixed_dist_lens ! v \<noteq> 0 \<longrightarrow> (v < 30 \<longrightarrow> symv (heap_w16 y) 0 DBp DEp v = dist_v v) \<and>
        (30 \<le> v \<longrightarrow> fst (symv (heap_w16 y) 0 DBp DEp v) = 99)"
      using symv_dist_v[OF ct] F(1) by auto
    show "\<forall>v < 30. fst (dist_v v) \<le> 16"
    proof (intro allI impI)
      fix v :: nat assume "v < 30"
      then have "dist_extra ! v \<le> 13"
        by (rule dist_extra_le)
      then show "fst (dist_v v) \<le> 16"
        by (simp add: dist_v_def)
    qed
  qed simp
  show ?thesis
    by (rule runs_to_weaken[OF hb]) (use us tbd pf vo in \<open>auto simp: F J huft_ok_def dest: fr\<close>)
qed

lemma fixed_body_total:
  fixes y :: lifted_globals
  assumes st: "dec_state cs obs i os y"
    and us: "unat (huft_used_'' y) = used" "used \<le> 4000" and pv: "pool_valid y" and ct: "ctabs_ok y"
    and RL: "8 * length cs < R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
    and v: "IS_VALID(32 word) y tlp" "IS_VALID(32 word) y tdp" "IS_VALID(32 word) y (mptr blp)" "IS_VALID(32 word) y (mptr bdp)"
    and ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr blp" "tdp \<noteq> mptr blp" "tlp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp" "mptr blp \<noteq> mptr bdp"
  shows "fixed_body tlp tdp blp bdp \<bullet> y \<lbrace>\<lambda>r u. r \<noteq> Result 0 \<or>
    ((\<exists>i' os' toks. dec_state cs obs i' os' u \<and> i < i' \<and> lz_decode toks os = Some os' \<and>
       length obs + length os' + 258 * (R - i') \<le> out_lim \<and>
       (i' \<le> 8 * length cs \<longrightarrow> inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i = Some (toks, i')) \<and>
       dst_cap_'' u = dst_cap_'' y \<and> pool_valid u) \<and> ble u = ble y \<and>
     (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 u p = heap_w32 y p))\<rbrace>"
  unfolding fixed_body_def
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
    have "tab16 y LBp cplens_v"
      using ct by (simp add: ctabs_ok_def)
    from tab16_valid[OF this] q show ?thesis
      by simp
  qed
  subgoal premises q for x
  proof -
    have "tab16 y LEp cplext_v"
      using ct by (simp add: ctabs_ok_def)
    from tab16_valid[OF this] q show ?thesis
      by simp
  qed
  apply (rule runs_to_weaken[OF fixed_lit_buildT[where u = used and cs = cs and i = i and obs = obs and os = os and dcap = "dst_cap_'' y"
        and B = "ble y"]])
  subgoal by (auto simp: aview_afill fixed_lit_nth)
  subgoal by simp
  subgoal using us by simp
  subgoal using us by simp
  subgoal using pv by (simp add: pool_valid_upd)
  subgoal using st by (simp add: dec_state_upd)
  subgoal by simp
  subgoal by simp
  subgoal using ct by (simp add: ctabs_ok_def tab16_def)
  subgoal using v(1) by simp
  subgoal using v(3) by simp
  subgoal using ne(2) .
  subgoal premises p for r t1
  proof -
    from p obtain Vl where ok: "r = Result 0" "dec_state cs obs i os t1" "dst_cap_'' t1 = dst_cap_'' y"
      "ble t1 = ble y" "slv t1 blp = 7"
      "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> heap_w32 t1 p = heap_w32 y p"
      "unat (huft_used_'' t1) \<le> used + 849" "pool_valid t1"
      and tl: "tab_ok fixed_lit_lens 9 7 Vl (pool_of t1) (unat (heap_w32 t1 tlp)) (unat (huft_used_'' t1))"
      and vl: "vals_ok fixed_lit_lens 9 Vl 286 lit_v"
      by auto
    have ht1: "heap_typing t1 = heap_typing y"
      using ble_sel(3)[OF ok(4)] by simp
    show ?thesis
      unfolding ok(1)
      apply simp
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
      apply (rule runs_to_weaken[OF fixed_dist_buildT[where u = "unat (huft_used_'' t1)" and cs = cs and i = i and obs = obs and os = os
            and dcap = "dst_cap_'' y" and pl = "pool_of t1" and B = "ble y"]])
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
      subgoal using v(2) ht1 by simp
      subgoal using v(4) ht1 by simp
      subgoal using ne(5) .
      subgoal premises q for r2 t2
      proof -
        from q obtain Vd where ok2: "r2 = Result 1" "dec_state cs obs i os t2"
          "dst_cap_'' t2 = dst_cap_'' y" "slv t2 bdp = 5" "ble t2 = ble y"
          "\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow>
             heap_w32 t2 p = heap_w32 (heap_w32_update (\<lambda>h. h(mptr bdp := 5)) (ll_''_update (\<lambda>_. afill (ll_'' t1) 0 30 5) t1)) p"
          "pool_valid t2" "\<forall>x \<le> unat (huft_used_'' t1). pool_of t2 x = pool_of t1 x"
          and td: "tab_ok fixed_dist_lens 5 5 Vd (pool_of t2) (unat (heap_w32 t2 tdp)) (unat (huft_used_'' t2))"
          and vd: "vals_ok fixed_dist_lens 5 Vd 30 dist_v"
          by auto
        have g: "heap_w32 t2 tlp = heap_w32 t1 tlp" "heap_w32 t2 (mptr blp) = heap_w32 t1 (mptr blp)"
          using ok2(6) ne by simp_all
        have gl: "sint (heap_w32 t2 (mptr blp)) = 7" "sint (heap_w32 t2 (mptr bdp)) = 5"
          using hm_sint[of t1 blp 7] hm_sint[of t2 bdp 5] ok(5) ok2(4) g(2) by simp_all
        have tl2: "tab_ok fixed_lit_lens 9 7 Vl (pool_of t2) (unat (heap_w32 t2 tlp)) (unat (huft_used_'' t1))"
          using tab_ok_frame[OF tl ok2(8)] g(1) by simp
        have tabs: "icT fixed_lit_lens fixed_dist_lens 7 5 (heap_w32 t2 tlp) (heap_w32 t2 tdp) (pool_of t2)"
          unfolding icT_def
        proof (intro conjI disjI1)
          show "\<exists>Gl Vl ul. tab_ok fixed_lit_lens Gl 7 Vl (pool_of t2) (unat (heap_w32 t2 tlp)) ul \<and> 1 \<le> Gl \<and>
              vals_ok fixed_lit_lens Gl Vl 286 lit_v"
            by (rule exI[of _ 9], rule exI[of _ Vl], rule exI[of _ "unat (huft_used_'' t1)"]) (use tl2 vl in simp)
          show "\<exists>Gd Vd ud. tab_ok fixed_dist_lens Gd 5 Vd (pool_of t2) (unat (heap_w32 t2 tdp)) ud \<and> 1 \<le> Gd \<and>
              vals_ok fixed_dist_lens Gd Vd 30 dist_v"
            by (intro exI[of _ 5] exI[of _ Vd] exI[of _ "unat (huft_used_'' t2)"]) (use td vd in simp)
        qed
        have bud2: "length obs + length os + 258 * (R - i) \<le> out_lim"
          using bud by simp
        note IC = inflate_codes_total[OF tabs ok2(2) _ _ RL bud2, simplified]
        show ?thesis
          unfolding ok2(1)
          apply simp
          apply (rule gets_bind_runs)+
          apply (simp only: gl)
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF IC])
          subgoal premises w for r3 t3
          proof (cases "r3 = Result 0")
            case False
            then show ?thesis
              by (cases r3) auto
          next
            case True
            obtain i' os' toks where w1: "dec_state cs obs i' os' t3" "i < i'" "lz_decode toks os = Some os'"
              "length obs + length os' + 258 * (R - i') \<le> out_lim"
              "i' \<le> 8 * length cs \<longrightarrow> inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i = Some (toks, i')"
              "pool_of t3 = pool_of t2" "dst_cap_'' t3 = dst_cap_'' t2" "doe t3 = doe t2"
              using w True by blast
            have h3: "heap_w32 t3 = heap_w32 t2"
              using arg_cong[OF w1(8), of heap_w32] by (simp add: doe_def dec_erase_def out_erase_def)
            have fr3: "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t3 p = heap_w32 y p"
              using h3 ok2(6) ok(6) by simp
            show ?thesis
              using True w1 ok2(3,5,7) pool_valid_pool_of[OF w1(6) ok2(7)] ble_doe[OF w1(8)] fr3
              by simp blast
          qed
          done
      qed
      done
  qed
  done

theorem inflate_fixed_total:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and RL: "8 * length cs < R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
  shows "inflate_fixed' \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or>
    ((\<exists>i' os' toks. dec_state cs obs i' os' t \<and> i < i' \<and> lz_decode toks os = Some os' \<and>
       length obs + length os' + 258 * (R - i') \<le> out_lim \<and>
       (i' \<le> 8 * length cs \<longrightarrow> inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i = Some (toks, i')) \<and>
       dst_cap_'' t = dst_cap_'' s \<and> pool_valid t) \<and> ble t = ble s \<and>
     (\<forall>p. IS_VALID(32 word) s p \<longrightarrow> heap_w32 t p = heap_w32 s p))\<rbrace>"
  unfolding inflate_fixed_eq
  apply (rule stack4_wrapT)
  subgoal premises Y for y tlp tdp blp bdp
  proof -
    note TY = stk_transport[OF Y(1) Y(2)]
    have sy: "dec_state cs obs i os y" "unat (huft_used_'' y) = used" "pool_valid y" "ctabs_ok y"
      "dst_cap_'' y = dst_cap_'' s"
      using TY st us pv ct by simp_all
    show ?thesis
      by (rule runs_to_weaken[OF fixed_body_total[OF sy(1) sy(2) us(2) sy(3,4) RL bud Y(3-12)]])
        (use sy(5) in simp)
  qed
  subgoal premises Q for r u u'
    using Q(1) stk_transport[OF Q(2) Q(3)] by simp
  done

end

end
