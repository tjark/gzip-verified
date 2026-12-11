theory Unzip_Read_Lengths
  imports Unzip_Inflate_Fixed
begin

section \<open>Reading the code lengths of a dynamic block\<close>

lemma read_lens_SomeE:
  assumes sp: "read_lens bt n bs i l acc = Some (lens, i')" and lt: "length acc < n"
  obtains (lit) sy j where "decode_sym bt bs i = Some (sy, j)" "sy < 16"
      "read_lens bt n bs j sy (acc @ [sy]) = Some (lens, i')"
  | (rep) j r j' where "decode_sym bt bs i = Some (16, j)" "get_bits bs j 2 = Some (r, j')"
      "length acc + (3 + r) \<le> n" "read_lens bt n bs j' l (acc @ replicate (3 + r) l) = Some (lens, i')"
  | (z3) j r j' where "decode_sym bt bs i = Some (17, j)" "get_bits bs j 3 = Some (r, j')"
      "length acc + (3 + r) \<le> n" "read_lens bt n bs j' 0 (acc @ replicate (3 + r) 0) = Some (lens, i')"
  | (z7) sy j r j' where "decode_sym bt bs i = Some (sy, j)" "18 \<le> sy" "get_bits bs j 7 = Some (r, j')"
      "length acc + (11 + r) \<le> n" "read_lens bt n bs j' 0 (acc @ replicate (11 + r) 0) = Some (lens, i')"
proof -
  have nl: "\<not> n \<le> length acc"
    using lt by simp
  obtain sy j where d1: "decode_sym bt bs i = Some (sy, j)"
    using sp nl by (subst (asm) read_lens.simps) (auto simp: bind_eq_Some_conv split: if_splits)
  show ?thesis
  proof (cases "sy < 16")
    case True
    then show ?thesis
      using sp nl d1 lit by (subst (asm) read_lens.simps) (auto simp: bind_eq_Some_conv split: if_splits)
  next
    case F1: False
    show ?thesis
    proof (cases "sy = 16")
      case True
      then show ?thesis
        using sp nl d1 rep by (subst (asm) read_lens.simps) (auto simp: bind_eq_Some_conv split: if_splits)
    next
      case F2: False
      show ?thesis
      proof (cases "sy = 17")
        case True
        then show ?thesis
          using sp nl d1 z3 by (subst (asm) read_lens.simps) (auto simp: bind_eq_Some_conv split: if_splits)
      next
        case False
        then show ?thesis
          using sp nl d1 F1 F2 z7 by (subst (asm) read_lens.simps) (auto simp: bind_eq_Some_conv split: if_splits)
      qed
    qed
  qed
qed

lemma read_lens_done: "read_lens bt n bs i l acc = Some (lens, i') \<Longrightarrow> n \<le> length acc \<Longrightarrow> lens = acc \<and> i' = i"
  by (subst (asm) read_lens.simps) simp

lemma get_bits_pbits:
  assumes "get_bits (bytes_bits cs) j w = Some (r, j')"
  shows "r = pbits cs j w" "j' = j + w"
proof -
  have "j + w \<le> 8 * length cs"
    using assms by (simp add: get_bits_def split: if_splits)
  then show "r = pbits cs j w" "j' = j + w"
    using assms pbits_get_bits[of j w cs] by simp_all
qed

context gzip_all_global_addresses
begin

subsection \<open>Frames\<close>

definition lerase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "lerase y = (dec_erase y)\<lparr>ll_'' := ARRAY _. 0, heap_w32 := undefined\<rparr>"

lemma lerase_ll [simp]: "lerase (ll_''_update f y) = lerase y"
  by (simp add: lerase_def dec_erase_def)

lemma lerase_dec: "dec_erase t = dec_erase s \<Longrightarrow> lerase t = lerase s"
  by (simp add: lerase_def)

lemma lerase_sel:
  assumes "lerase t = lerase s"
  shows "pool_of t = pool_of s" "dst_cap_'' t = dst_cap_'' s" "huft_used_'' t = huft_used_'' s"
    "pool_valid t = pool_valid s"
proof -
  have "heap_huft_C (lerase t) = heap_huft_C (lerase s)" "huft_pool_'' (lerase t) = huft_pool_'' (lerase s)"
    "\<And>p. IS_VALID(huft_C) (lerase t) p = IS_VALID(huft_C) (lerase s) p"
    "dst_cap_'' (lerase t) = dst_cap_'' (lerase s)" "huft_used_'' (lerase t) = huft_used_'' (lerase s)"
    using assms by simp_all
  then have h: "heap_huft_C t = heap_huft_C s" "huft_pool_'' t = huft_pool_'' s"
    "\<And>p. IS_VALID(huft_C) t p = IS_VALID(huft_C) s p"
    "dst_cap_'' t = dst_cap_'' s" "huft_used_'' t = huft_used_'' s"
    by (simp_all add: lerase_def dec_erase_def)
  then show "pool_of t = pool_of s"
    by (simp add: pool_of_def fun_eq_iff)
  show "dst_cap_'' t = dst_cap_'' s" "huft_used_'' t = huft_used_'' s"
    using h by simp_all
  show "pool_valid t = pool_valid s"
    using h by (simp add: pool_valid_def)
qed

text \<open>\<open>lerase\<close> modulo the output fields, which reading past the end of the input changes (T6).\<close>

definition loerase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "loerase y = (dec_erase (oerase y))\<lparr>ll_'' := ARRAY _. 0, heap_w32 := undefined\<rparr>"

lemma loerase_ll [simp]: "loerase (ll_''_update f y) = loerase y"
  by (simp add: loerase_def dec_erase_def oerase_def)

lemma loerase_dec: "dec_erase (oerase t) = dec_erase (oerase s) \<Longrightarrow> loerase t = loerase s"
  by (simp add: loerase_def)

lemma loerase_sel:
  assumes "loerase t = loerase s"
  shows "pool_of t = pool_of s" "dst_cap_'' t = dst_cap_'' s" "huft_used_'' t = huft_used_'' s"
    "pool_valid t = pool_valid s"
proof -
  have "heap_huft_C (loerase t) = heap_huft_C (loerase s)" "huft_pool_'' (loerase t) = huft_pool_'' (loerase s)"
    "\<And>p. IS_VALID(huft_C) (loerase t) p = IS_VALID(huft_C) (loerase s) p"
    "dst_cap_'' (loerase t) = dst_cap_'' (loerase s)" "huft_used_'' (loerase t) = huft_used_'' (loerase s)"
    using assms by simp_all
  then have h: "heap_huft_C t = heap_huft_C s" "huft_pool_'' t = huft_pool_'' s"
    "\<And>p. IS_VALID(huft_C) t p = IS_VALID(huft_C) s p"
    "dst_cap_'' t = dst_cap_'' s" "huft_used_'' t = huft_used_'' s"
    by (simp_all add: loerase_def dec_erase_def oerase_def)
  then show "pool_of t = pool_of s"
    by (simp add: pool_of_def fun_eq_iff)
  show "dst_cap_'' t = dst_cap_'' s" "huft_used_'' t = huft_used_'' s"
    using h by simp_all
  show "pool_valid t = pool_valid s"
    using h by (simp add: pool_valid_def)
qed

lemma loerase_trans: "loerase t = loerase u \<Longrightarrow> loerase u = loerase s \<Longrightarrow> loerase t = loerase s"
  by simp

lemma loerase_w32: "dec_erase (oerase (t\<lparr>heap_w32 := h\<rparr>)) = dec_erase (oerase s) \<Longrightarrow> loerase t = loerase s"
proof -
  assume "dec_erase (oerase (t\<lparr>heap_w32 := h\<rparr>)) = dec_erase (oerase s)"
  then have "loerase (t\<lparr>heap_w32 := h\<rparr>) = loerase s"
    by (rule loerase_dec)
  then show ?thesis
    by (simp add: loerase_def dec_erase_def oerase_def)
qed

subsection \<open>Locals on the stack in the code length loop\<close>

text \<open>Partial correctness: \<open>f\<close> does not change the stack slot \<open>q\<close>.\<close>

definition wst :: "32 word ptr \<Rightarrow> ('e::default, 'a, lifted_globals) spec_monad \<Rightarrow> bool" where
  "wst q f \<longleftrightarrow> (\<forall>s. f \<bullet> s ?\<lbrace>\<lambda>r t. heap_w32 t q = heap_w32 s q\<rbrace>)"

lemma wstI: "(\<And>s. f \<bullet> s ?\<lbrace>\<lambda>r t. heap_w32 t q = heap_w32 s q\<rbrace>) \<Longrightarrow> wst q f"
  by (simp add: wst_def)

lemma wstD: "wst q f \<Longrightarrow> heap_w32 s q = v \<Longrightarrow> f \<bullet> s ?\<lbrace>\<lambda>r t. heap_w32 t q = v\<rbrace>"
  unfolding wst_def by (erule allE[of _ s]) simp

lemma wst_of_total: "(\<And>s. f \<bullet> s \<lbrace>\<lambda>r t. heap_w32 t q = heap_w32 s q\<rbrace>) \<Longrightarrow> wst q f"
  by (rule wstI, rule runs_to_partial_of_runs_to)

lemma wst_return: "wst q (return x)"
  by (rule wst_of_total) runs_to_vcg

lemma wst_gets: "wst q (gets g)"
  by (rule wst_of_total) runs_to_vcg

lemma wst_throw: "wst q (throw e)"
  by (rule wst_of_total) runs_to_vcg

lemma wst_modify: "(\<And>s. heap_w32 (h s) q = heap_w32 s q) \<Longrightarrow> wst q (modify h)"
  by (rule wst_of_total) runs_to_vcg

lemma wst_unknown: "wst q unknown"
  by (rule wst_of_total) runs_to_vcg

lemma wst_gets_the: "wst q (gets_the g)"
  by (rule wstI, rule runs_to_partial_gets_the) simp

lemma wst_guard: "wst q (guard g)"
  by (rule wstI, rule runs_to_partial_weaken[OF runs_to_partial_guard]) simp

lemma wst_bind:
  assumes "wst q f" "\<And>x. wst q (g x)"
  shows "wst q (f >>= g)"
proof (rule wstI)
  fix s :: lifted_globals
  show "(f >>= g) \<bullet> s ?\<lbrace>\<lambda>r t. heap_w32 t q = heap_w32 s q\<rbrace>"
    apply (rule runs_to_partial_bind)
    apply (rule runs_to_partial_weaken[OF wstD[OF assms(1) refl]])
    using wstD[OF assms(2)] by auto
qed

lemma wst_condition: "wst q f \<Longrightarrow> wst q g \<Longrightarrow> wst q (condition c f g)"
  by (rule wstI, rule runs_to_partial_condition) (simp_all add: wstD)

lemma wst_if: "wst q f \<Longrightarrow> wst q g \<Longrightarrow> wst q (if P then f else g)"
  by simp

lemma wst_case_prod: "(\<And>x y. wst q (f x y)) \<Longrightarrow> wst q (case p of (x, y) \<Rightarrow> f x y)"
  by (cases p) simp

lemma wst_whileLoop:
  assumes "\<And>a. wst q (B a)"
  shows "wst q (whileLoop C B a)"
proof (rule wstI)
  fix s :: lifted_globals
  show "whileLoop C B a \<bullet> s ?\<lbrace>\<lambda>r t. heap_w32 t q = heap_w32 s q\<rbrace>"
    by (rule runs_to_partial_whileLoop[where I = "\<lambda>r t. heap_w32 t q = heap_w32 s q"])
      (simp_all add: wstD[OF assms])
qed

lemma wst_liftE: "wst q f \<Longrightarrow> wst q (liftE f)"
  by (rule wstI, rule runs_to_partial_liftE', rule runs_to_partial_weaken[OF wstD]) simp_all

lemma wst_try: "wst q f \<Longrightarrow> wst q (try f)"
  by (rule wstI, rule runs_to_partial_try, rule runs_to_partial_weaken[OF wstD]) simp_all

lemma wst_finally: "wst q f \<Longrightarrow> wst q (finally f)"
  by (rule wstI, rule runs_to_partial_finally', rule runs_to_partial_weaken[OF wstD]) simp_all

lemma wst_when: "wst q f \<Longrightarrow> wst q (when P f)"
  by (cases P) (simp_all add: wst_return)

lemma wst_unless: "wst q f \<Longrightarrow> wst q (unless P f)"
  by (cases P) (simp_all add: wst_return)

lemmas wst_intros = wst_bind wst_return wst_gets wst_gets_the wst_unknown wst_throw wst_modify wst_guard wst_condition wst_if
  wst_case_prod wst_whileLoop wst_liftE wst_try wst_finally wst_when wst_unless

lemma wst_updcrc: "wst q (updcrc' p n)"
  unfolding updcrc'_def by (intro wst_intros) simp_all

lemma wst_write_dst: "wst q (write_dst' c)"
  unfolding write_dst'_def by (intro wst_intros) simp_all

lemma wst_flush_window: "wst q flush_window'"
  unfolding flush_window'_def by (intro wst_intros wst_updcrc wst_write_dst) simp_all

lemma wst_fill_inbuf: "wst q (fill_inbuf' e)"
  unfolding fill_inbuf'_def by (intro wst_intros wst_flush_window) simp_all

text \<open>\<open>NEEDBITS(bl)\<close> with \<open>bl\<close> on the stack: the bound is read in each iteration.\<close>

definition NBs :: "32 word ptr \<Rightarrow> 32 word \<Rightarrow> ulg \<times> 32 word \<Rightarrow> (ulg \<times> 32 word, lifted_globals) res_monad" where
  "NBs q w bk = whileLoop (\<lambda>(b, k) s. k < heap_w32 s q)
      (\<lambda>(b, k).
          do {
            b \<leftarrow>
              condition (\<lambda>s. inptr_'' s < insize_'' s)
                (do {
                   guard (\<lambda>s. k < ulg_width);
                   guard (\<lambda>s. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (inptr_'' s)));
                   b \<leftarrow> gets (\<lambda>s. b || (UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (inbuf_'' s +\<^sub>p uint (inptr_'' s))) << unat k));
                   modify (inptr_''_update (\<lambda>a. a + 1));
                   return b
                 })
                (do {
                   modify (outcnt_''_update (\<lambda>old. w));
                   r \<leftarrow> fill_inbuf' 0;
                   guard (\<lambda>_. k < ulg_width);
                   return (b || (UCAST(8 \<rightarrow> addr_bitsize) (SCAST(32 signed \<rightarrow> 8) (word_of_int r)) << unat k))
                 });
            return (b, k + 8)
          })
      bk"

lemma NBs_NB:
  assumes v: "heap_w32 s q = n"
  shows "NBs q w bk \<bullet> s \<lbrace>Q\<rbrace> \<longleftrightarrow> NB n w bk \<bullet> s \<lbrace>Q\<rbrace>"
proof -
  have wb: "wst q (case x of (b, k) \<Rightarrow> do {
            b \<leftarrow>
              condition (\<lambda>s. inptr_'' s < insize_'' s)
                (do {
                   guard (\<lambda>s. k < ulg_width);
                   guard (\<lambda>s. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (inptr_'' s)));
                   b \<leftarrow> gets (\<lambda>s. b || (UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (inbuf_'' s +\<^sub>p uint (inptr_'' s))) << unat k));
                   modify (inptr_''_update (\<lambda>a. a + 1));
                   return b
                 })
                (do {
                   modify (outcnt_''_update (\<lambda>old. w));
                   r \<leftarrow> fill_inbuf' 0;
                   guard (\<lambda>_. k < ulg_width);
                   return (b || (UCAST(8 \<rightarrow> addr_bitsize) (SCAST(32 signed \<rightarrow> 8) (word_of_int r)) << unat k))
                 });
            return (b, k + 8)
          })" for x :: "ulg \<times> 32 word"
    by (intro wst_intros wst_fill_inbuf) simp_all
  have "run (NBs q w bk) s = run (NB n w bk) s"
    unfolding NBs_def NB_def
    apply (rule run_whileLoop_invariant_cong[where I = "\<lambda>r t. heap_w32 t q = n"])
    subgoal using v by simp
    subgoal for r t using wstD[OF wb] by simp
    subgoal by (simp add: case_prod_unfold)
    subgoal by simp
    done
  then show ?thesis
    by (simp add: runs_to.rep_eq)
qed

subsection \<open>\<open>NEEDBITS\<close> with the window position kept in \<open>outcnt\<close>\<close>

text \<open>\<open>NEEDBITS(n)\<close> without the guard on the shift distance (as in \<open>inflate_dynamic\<close>).\<close>

definition NBU :: "32 word \<Rightarrow> 32 word \<Rightarrow> ulg \<times> 32 word \<Rightarrow> (ulg \<times> 32 word, lifted_globals) res_monad" where
  "NBU n w bk = whileLoop (\<lambda>(b, k) s. k < n)
      (\<lambda>(b, k).
          do {
            b \<leftarrow>
              condition (\<lambda>s. inptr_'' s < insize_'' s)
                (do {
                   guard (\<lambda>s. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (inptr_'' s)));
                   b \<leftarrow> gets (\<lambda>s. b || (UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (inbuf_'' s +\<^sub>p uint (inptr_'' s))) << unat k));
                   modify (inptr_''_update (\<lambda>a. a + 1));
                   return b
                 })
                (do {
                   modify (outcnt_''_update (\<lambda>old. w));
                   r \<leftarrow> fill_inbuf' 0;
                   return (b || (UCAST(8 \<rightarrow> addr_bitsize) (SCAST(32 signed \<rightarrow> 8) (word_of_int r)) << unat k))
                 });
            return (b, k + 8)
          })
      bk"

lemma dec_erase_split: "dec_erase x = (dec_erase (x\<lparr>outcnt_'' := 0\<rparr>))\<lparr>outcnt_'' := outcnt_'' x\<rparr>"
  by (subst dec_erase_outcnt[symmetric]) simp

lemma dec_framel_erase:
  assumes "dec_framel s t" "outcnt_'' t = outcnt_'' s"
  shows "dec_erase t = dec_erase s"
proof -
  have "dec_erase (t\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (s\<lparr>outcnt_'' := 0\<rparr>)"
    using assms(1) by (simp add: dec_framel_def)
  then show ?thesis
    using dec_erase_split[of t] dec_erase_split[of s] assms(2) by simp
qed

lemma framel_statel:
  assumes st: "dec_statel cs obs i os b k w s" and fr: "dec_framel s t" and ok: "dec_okl cs i b' k' t"
  shows "dec_statel cs obs i os b' k' w t"
proof -
  have o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using st by (simp_all add: dec_statel_def)
  show ?thesis
    unfolding dec_statel_def using ok dec_framel_out_ok[OF o m fr] dec_framel_mem_ok[OF m fr] by simp
qed

lemma framel_statelr:
  assumes st: "dec_statelr cs obs i os b k w s" and fr: "dec_framel s t" and ok: "dec_oklr cs i b' k' t"
  shows "dec_statelr cs obs i os b' k' w t"
proof -
  have o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using st by (simp_all add: dec_statelr_def)
  show ?thesis
    unfolding dec_statelr_def using ok dec_framel_out_ok[OF o m fr] dec_framel_mem_ok[OF m fr] by simp
qed

lemma framef_statelr:
  assumes st: "dec_statelr cs obs i os b k w s" and ff: "dec_framef s t"
    and r: "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok t" and ok: "dec_oklr cs i b' k' t"
  shows "dec_statelr cs obs i os b' k' w t"
proof -
  have o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)"
    using st by (simp add: dec_statelr_def)
  have e: "dec_erase (oerase t) = dec_erase (oerase s)"
    using ff by (simp add: dec_framef_def)
  have "out_ok obs os (t\<lparr>outcnt_'' := w\<rparr>)"
    using r o dec_framef_sel(7)[OF e] by (simp add: out_ok_def)
  then show ?thesis
    unfolding dec_statelr_def using ok m by simp
qed

lemma NBU_dyn:
  assumes st: "dec_statelr cs obs i os b k w s" and l: "la L k s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and n: "n \<le> 16"
  shows "NBU n w (b, k) \<bullet> s \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_statelr cs obs i os b' k' w t \<and>
    la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and> dec_erase (oerase t) = dec_erase (oerase s) \<and>
    (src_eof_'' t = 0 \<longrightarrow> outcnt_'' t = w \<and> dec_erase t = dec_erase s) \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)\<rbrace>"
proof -
  have d: "dec_oklr cs i b k s" and o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using st by (simp_all add: dec_statelr_def)
  have r: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)"
    using o by (simp add: out_ok_def)
  show ?thesis
    unfolding NBU_def
    apply (rule runs_to_weaken[OF NEEDBITS_loop[OF d l n r m]])
    subgoal premises p for r t
    proof -
      obtain b' k' where q: "r = Result (b', k')" "dec_oklr cs i b' k' t" "n \<le> k'" "dec_framef s t"
        "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" "mem_ok t"
        "src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
        "la (max L (unat n - 1)) k' t" "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0"
        using p by blast
      have g: "outcnt_'' t = w \<and> dec_erase t = dec_erase s" if E: "src_eof_'' t = 0"
      proof -
        have fr: "dec_framel s t" and oc': "outcnt_'' s = w \<longrightarrow> outcnt_'' t = w"
          using q(7) E by simp_all
        have "src_eof_'' s = 0"
          using fr E by (auto simp: dec_framel_def)
        then have ot: "outcnt_'' t = w"
          using oc oc' by simp
        then show ?thesis
          using dec_framel_erase[OF fr] oc \<open>src_eof_'' s = 0\<close> by simp
      qed
      have e: "dec_erase (oerase t) = dec_erase (oerase s)"
        using q(4) by (simp add: dec_framef_def)
      show ?thesis
        using q g e framef_statelr[OF st q(4) q(5) q(6) q(2)] oc by blast
    qed
    done
qed

lemma NB_dyn:
  assumes st: "dec_statelr cs obs i os b k w s" and l: "la L k s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and n: "n \<le> 16"
  shows "NB n w (b, k) \<bullet> s \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_statelr cs obs i os b' k' w t \<and>
    la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and> dec_erase (oerase t) = dec_erase (oerase s) \<and>
    (src_eof_'' t = 0 \<longrightarrow> outcnt_'' t = w \<and> dec_erase t = dec_erase s) \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)\<rbrace>"
proof -
  have d: "dec_oklr cs i b k s" and o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using st by (simp_all add: dec_statelr_def)
  have r: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)"
    using o by (simp add: out_ok_def)
  show ?thesis
    unfolding NB_def
    apply (rule runs_to_weaken[OF NEEDBITS_loopg[OF d l n r m]])
    subgoal premises p for r t
    proof -
      obtain b' k' where q: "r = Result (b', k')" "dec_oklr cs i b' k' t" "n \<le> k'" "dec_framef s t"
        "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" "mem_ok t"
        "src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
        "la (max L (unat n - 1)) k' t" "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0"
        using p by blast
      have g: "outcnt_'' t = w \<and> dec_erase t = dec_erase s" if E: "src_eof_'' t = 0"
      proof -
        have fr: "dec_framel s t" and oc': "outcnt_'' s = w \<longrightarrow> outcnt_'' t = w"
          using q(7) E by simp_all
        have "src_eof_'' s = 0"
          using fr E by (auto simp: dec_framel_def)
        then have ot: "outcnt_'' t = w"
          using oc oc' by simp
        then show ?thesis
          using dec_framel_erase[OF fr] oc \<open>src_eof_'' s = 0\<close> by simp
      qed
      have e: "dec_erase (oerase t) = dec_erase (oerase s)"
        using q(4) by (simp add: dec_framef_def)
      show ?thesis
        using q g e framef_statelr[OF st q(4) q(5) q(6) q(2)] oc by blast
    qed
    done
qed

text \<open>Reading a field of \<open>W\<close> bits: the value, and the state after \<open>DUMPBITS(W)\<close>.\<close>

lemma NBU_field:
  assumes st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and W: "unat W \<le> 16" and M: "M = mask (unat W)"
    and gb: "get_bits (bytes_bits cs) j (unat W) = Some (r, j')"
  shows "NBU W w (b, k) \<bullet> s \<lbrace>\<lambda>res t. \<exists>b' k'. res = Result (b', k') \<and> (u32_of_ulg b' AND M :: 32 word) = of_nat r \<and> r < 2 ^ unat W \<and>
    dec_statel cs obs j' os (b' >> unat W) (k' - W) w t \<and> dec_erase (oerase t) = dec_erase (oerase s) \<and>
    (src_eof_'' t = 0 \<longrightarrow> outcnt_'' t = w \<and> dec_erase t = dec_erase s) \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)\<rbrace>"
proof -
  have rv: "r = pbits cs j (unat W)" "j' = j + unat W"
    using get_bits_pbits[OF gb] by simp_all
  have rl: "r < 2 ^ unat W"
    unfolding rv(1) pbits_def using bits_nat_less'[of "map (pbit cs) [j..<j + unat W]"] by simp
  have Wl: "W \<le> 16"
    using W by (simp add: word_le_nat_alt)
  show ?thesis
    apply (rule runs_to_weaken[OF NBU_dyn[OF st[unfolded dec_statel_r, THEN conjunct1]
          st[unfolded dec_statel_r, THEN conjunct2] oc Wl]])
    subgoal premises p for res t
    proof -
      obtain b' k' where q: "res = Result (b', k')" "dec_statelr cs obs j os b' k' w t" "W \<le> k'"
        "dec_erase (oerase t) = dec_erase (oerase s)"
        "src_eof_'' t = 0 \<longrightarrow> outcnt_'' t = w \<and> dec_erase t = dec_erase s" "la (max 7 (unat W - 1)) k' t" "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0"
        using p by blast
      have bo: "buf_ok cs j (unat k') (unat b')"
        using q(2) by (simp add: dec_statelr_def dec_oklr_def)
      have mv: "unat (u32_of_ulg b' AND M :: 32 word) = r"
      proof -
        have "unat (u32_of_ulg b' AND M :: 32 word) = unat (u32_of_ulg b' :: 32 word) mod 2 ^ unat W"
          unfolding M by (rule unat_and_mask_mod)
        moreover have "unat (u32_of_ulg b' :: 32 word) mod 2 ^ unat W = unat b' mod 2 ^ unat W"
          using W by (intro unat_u32_of_ulg_mod) simp
        moreover have "unat b' mod 2 ^ unat W = pbits cs j (unat W)"
          using bo pbits_mod[of "unat W" "unat k'" cs j] q(3) by (simp add: buf_ok_def word_le_nat_alt)
        ultimately show ?thesis
          using rv by simp
      qed
      have mw: "u32_of_ulg b' AND M = (of_nat r :: 32 word)"
        using mv by (metis word_unat.Rep_inverse)
      have sd: "dec_statel cs obs j' os (b' >> unat W) (k' - W) w t"
        using DUMPBITS_statelr[OF q(2) q(3)] la_need_dump[OF q(6) q(3)] rv(2) by (simp add: dec_statel_r)
      show ?thesis
        using q mw rl sd by blast
    qed
    done
qed

subsection \<open>The bit length code\<close>

definition bl_tab :: "nat list \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> bool" where
  "bl_tab bt L tlb pl \<longleftrightarrow> (\<exists>G V u. tab_ok bt G L V pl (unat tlb) u \<and> G \<le> L \<and>
     (\<forall>v < length bt. bt ! v \<noteq> 0 \<longrightarrow> V (idx bt v) = (16, v)))"

lemma symv_bl:
  assumes "v < 19"
  shows "symv h 19 d e v = (16, v)"
proof -
  have uv: "unat (of_nat v :: 32 word) = v"
    using assms by (simp add: unat_of_nat_eq)
  have lt: "(of_nat v :: 32 word) < 19" "(of_nat v :: 32 word) < 0x100"
    using uv assms by (simp_all add: word_less_nat_alt)
  have u16: "unat (UCAST(32 \<rightarrow> 16) (of_nat v :: 32 word)) = v"
    using assms by (simp add: unat_ucast unat_of_nat_eq)
  show ?thesis
    using lt u16 by (simp add: symv_def Let_def)
qed

lemma bl_lookup:
  assumes tab: "bl_tab bt L tlb pl" and len: "length bt = 19"
    and dec: "decode_sym bt (bytes_bits cs) j = Some (sy, j1)"
  shows "\<exists>tt. pl (unat tlb + sbits (pbit cs) j L) = Some (16, bt ! sy, sy, tt)"
    "j1 = j + bt ! sy" "sy < 19" "2 \<le> unat tlb" "bt ! sy \<le> L" "L \<le> bt ! sy + 8"
proof -
  obtain G V u where t: "tab_ok bt G L V pl (unat tlb) u" and GL: "G \<le> L"
    and vv: "\<forall>v < length bt. bt ! v \<noteq> 0 \<longrightarrow> V (idx bt v) = (16, v)"
    using tab unfolding bl_tab_def by blast
  obtain TBL T0 where ht: "huft_tables (hks bt G (2 ^ G - kraft G bt)) G L"
    and ok: "huft_tables.tabs_ok (hks bt G (2 ^ G - kraft G bt)) G L V pl TBL (length (hks bt G (2 ^ G - kraft G bt)))"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L" "tu T0 = unat tlb"
    and lsG: "\<forall>x \<in> set bt. x \<le> G" and rg: "\<forall>T \<in> TBL. 2 \<le> tu T \<and> tu T + 2 ^ tz T \<le> Suc u"
    and sh: "huft_tables.shape_ok (hks bt G (2 ^ G - kraft G bt)) G L TBL"
    using t unfolding tab_ok_def by blast
  obtain rest where s1: "sy < length bt" "bt ! sy \<noteq> 0" and i': "j1 = j + bt ! sy"
    by (rule decode_symE[OF dec])
  have sv: "V (idx bt sy) = (16, sy)"
    using vv s1 by simp
  have e: "fst (V (idx bt sy)) \<le> 16"
    using sv by simp
  obtain tt where r: "pl (tu T0 + sbits (pbit cs) j L) = Some (fst (V (idx bt sy)), bt ! sy, snd (V (idx bt sy)), tt)"
    using tables_decode_root[OF ht ok T0(1-4) lsG GL dec e] by blast
  show "\<exists>tt. pl (unat tlb + sbits (pbit cs) j L) = Some (16, bt ! sy, sy, tt)"
    using r sv T0(5) by auto
  show "j1 = j + bt ! sy"
    by (rule i')
  show "sy < 19"
    using s1 len by simp
  show "2 \<le> unat tlb"
    using rg T0 by auto
  show "bt ! sy \<le> L"
    using lsG s1 GL nth_mem[OF s1(1)] by fastforce
  show "L \<le> bt ! sy + 8"
    by (rule tables_root_la[OF ht sh T0(1-4) lsG dec])
qed

subsection \<open>Decoding one code length code\<close>

definition RLD :: "32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 word ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow>
    (int, ulg \<times> 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "RLD tlp blp tdp m w b k = do {
     (b, k) \<leftarrow> liftE (NBs (mptr blp) w (b, k));
     modify (heap_w32_update (\<lambda>a. a(tdp := a tlp + (u32_of_ulg b && m))));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (heap_w32 s tdp)));
     j \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (b_C (hp s (heap_w32 s tdp))));
     liftE (do {
       guard (\<lambda>s. j < ulg_width);
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (heap_w32 s tdp)))
     });
     b \<leftarrow> return (shiftr b (unat j));
     k \<leftarrow> return (k - j);
     condition (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (e_C (hp s (heap_w32 s tdp))) = 0x63) (throw 2) skip;
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (heap_w32 s tdp)));
     j \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (n_C (hp s (heap_w32 s tdp))));
     return (b, j, k)
   }"

lemma RLD_bind:
  "do {
     (b, k) \<leftarrow> liftE (NBs (mptr blp) w (b, k));
     modify (heap_w32_update (\<lambda>a. a(tdp := a tlp + (u32_of_ulg b && m))));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (heap_w32 s tdp)));
     j \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (b_C (hp s (heap_w32 s tdp))));
     liftE (do {
       guard (\<lambda>s. j < ulg_width);
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (heap_w32 s tdp)))
     });
     b \<leftarrow> return (shiftr b (unat j));
     k \<leftarrow> return (k - j);
     condition (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (e_C (hp s (heap_w32 s tdp))) = 0x63) (throw 2) skip;
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (heap_w32 s tdp)));
     j \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (n_C (hp s (heap_w32 s tdp))));
     f b j k
   } = do { (b, j, k) \<leftarrow> RLD tlp blp tdp m w b k; f b j k }"
  by (simp add: RLD_def bind_assoc case_prod_unfold)

lemma dec_statel_w32 [simp]: "dec_statel cs obs i os b k w (heap_w32_update f y) = dec_statel cs obs i os b k w y"
  by (simp add: dec_statel_def dec_okl_def dec_oklr_def la_def out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def
      src_ok_def bytes_at_def inb_ok_def inb_hist_def eof_ok_def dst_hold_def)

text \<open>The stack slots of the code length loop: the table \<open>tl\<close>, its lookup bits \<open>bl\<close>, and the
  temporary \<open>td\<close>, which the loop overwrites.\<close>

definition rl_slots :: "32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 word ptr \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rl_slots tlp blp tdp tlb bl s \<longleftrightarrow> heap_w32 s tlp = tlb \<and> heap_w32 s (mptr blp) = word_of_int bl \<and>
     tdp \<noteq> tlp \<and> tdp \<noteq> mptr blp"

lemma RLD_correct:
  assumes tabs: "bl_tab bt (nat bl) tlb (pool_of s)" "length bt = 19" and b: "0 \<le> bl" "bl \<le> 16"
    and st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and dec: "decode_sym bt (bytes_bits cs) j = Some (sy, j1)"
    and sl: "rl_slots tlp blp tdp tlb bl s" and m: "m = UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])"
  shows "RLD tlp blp tdp m w b k \<bullet> s \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', of_nat sy, k') \<and> dec_statel cs obs j1 os b' k' w t \<and>
    (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s) \<and>
    (\<forall>p. p \<noteq> tdp \<longrightarrow> heap_w32 t p = heap_w32 s p)\<rbrace>"
proof -
  obtain tt where pe: "pool_of s (unat tlb + sbits (pbit cs) j (nat bl)) = Some (16, bt ! sy, sy, tt)"
    and j1: "j1 = j + bt ! sy" and sy: "sy < 19" and t2: "2 \<le> unat tlb" and bL: "bt ! sy \<le> nat bl"
    and bl8: "nat bl \<le> bt ! sy + 8"
    using bl_lookup[OF tabs dec] by blast
  have lw: "unat (word_of_int bl :: 32 word) = nat bl"
    using b by (intro unat_word_of_int_small) simp_all
  have wl: "word_of_int bl \<le> (16 :: 32 word)"
    using lw b by (simp add: word_le_nat_alt)
  have l16: "nat bl \<le> 16"
    using b by simp
  have hb: "heap_w32 s (mptr blp) = word_of_int bl" and htl: "heap_w32 s tlp = tlb" and ne: "tdp \<noteq> tlp" "tdp \<noteq> mptr blp"
    using sl by (simp_all add: rl_slots_def)
  show ?thesis
    unfolding RLD_def
    apply runs_to_vcg
    apply (subst NBs_NB[OF hb])
    apply (rule runs_to_weaken[OF NB_dyn[OF st[unfolded dec_statel_r, THEN conjunct1]
          st[unfolded dec_statel_r, THEN conjunct2] oc wl]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
    subgoal premises p for r u b1 k1
    proof -
      have st1: "dec_statelr cs obs j os b1 k1 w u" and bk1: "nat bl \<le> unat k1" and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0"
        and e1: "dec_erase (oerase u) = dec_erase (oerase s)" and la1: "la (max 7 (nat bl - 1)) k1 u"
        using p lw by (simp_all add: word_le_nat_alt)
      have pu: "pool_of u = pool_of s"
        by (rule pool_of_oerase[OF e1])
      have hu: "heap_w32 u = heap_w32 s"
        using arg_cong[OF e1, of heap_w32] by (simp add: dec_erase_def oerase_def)
      have ok1: "dec_oklr cs j b1 k1 u"
        using st1 by (simp add: dec_statelr_def)
      define I0 where "I0 = unat tlb + sbits (pbit cs) j (nat bl)"
      have pa0: "pool_of u I0 = Some (16, bt ! sy, sy, tt)"
        using pe pu by (simp add: I0_def)
      have lt: "I0 < 0x40000"
        using pool_ofD(1)[OF pa0] .
      have rb: "unat (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])) = sbits (pbit cs) j (nat bl)"
        by (rule read_bitsl[OF ok1 bk1 l16])
      have uT: "unat (tlb + (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl]))) = I0"
        using lt rb by (simp add: I0_def unat_add_lem[THEN iffD1])
      have T0: "tlb + (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])) = of_nat I0"
        using uT by (metis word_unat.Rep_inverse)
      have ui: "uint (of_nat I0 :: 32 word) = int I0"
        using lt by (simp add: uint_nat unat_of_nat_eq)
      let ?h = "heap_huft_C u (huft_pool_'' u +\<^sub>p int I0)"
      have pv: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int I0)"
        by (rule pool_ofD(2)[OF pa0])
      have hb: "unat (b_C ?h) = bt ! sy" and he: "unat (e_C ?h) = 16" and hn: "unat (n_C ?h) = sy"
        using pool_ofD(3,4,5)[OF pa0] by simp_all
      have hb': "UCAST(8 \<rightarrow> 32) (b_C ?h) = of_nat (bt ! sy)"
        by (rule word_of_unat) (simp add: hb unat_ucast8)
      have hb32: "(of_nat (bt ! sy) :: 32 word) < ulg_width"
        using bL l16 by (simp add: word_less_nat_alt unat_of_nat_eq)
      have he': "uint (e_C ?h) = 16"
        using he by (simp add: uint_nat)
      have hn': "UCAST(16 \<rightarrow> 32) (n_C ?h) = of_nat sy"
        by (rule word_of_unat) (simp add: hn unat_ucast16)
      have ub: "unat (of_nat (bt ! sy) :: 32 word) = bt ! sy"
        using bL l16 by (simp add: unat_of_nat_eq)
      have bk1': "(of_nat (bt ! sy) :: 32 word) \<le> k1"
        using bL bk1 ub by (simp add: word_le_nat_alt)
      have st2: "dec_statel cs obs j1 os (b1 >> bt ! sy) (k1 - of_nat (bt ! sy)) w u"
      proof -
        have "la (max 7 (unat (word_of_int bl :: 32 word) - 1)) k1 u"
          using la1 lw by simp
        then have "la 7 (k1 - of_nat (bt ! sy)) u"
          by (rule la_need_dump[OF _ bk1']) (use lw ub bl8 in simp)
        then show ?thesis
          using DUMPBITS_statelr[OF st1 bk1'] ub j1 by (simp add: dec_statel_r)
      qed
      have tdv: "heap_w32 u tlp + (u32_of_ulg b1 AND m) = of_nat I0"
        using T0 hu htl m by simp
      have he'': "UCAST(8 \<rightarrow> 32 signed) (e_C ?h) \<noteq> 0x63"
      proof -
        have "unat (UCAST(8 \<rightarrow> 32 signed) (e_C ?h)) = 16"
          using he by (simp add: unat_ucast_up_simp)
        then show ?thesis
          by auto
      qed
      have fr: "dec_erase (oerase (u\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
        using e1 by (simp add: hu[symmetric])
      show ?thesis
        apply runs_to_vcg
        apply (simp_all add: tdv ui)
        using pv hb' hb32 he'' hn' ub st2 o1 fr hu ne by auto
    qed
    done
qed

subsection \<open>Repeating a code length\<close>

lemma dec_statel_ll [simp]: "dec_statel cs obs i os b k w (ll_''_update f y) = dec_statel cs obs i os b k w y"
  by (simp add: dec_statel_def dec_okl_def dec_oklr_def la_def out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def
      src_ok_def bytes_at_def inb_ok_def inb_hist_def eof_ok_def)

lemma rep_loop:
  fixes i0 :: int and j0 x :: "32 word" and s :: lifted_globals
  assumes i0: "0 \<le> i0" and b: "nat i0 + unat j0 \<le> 316"
  shows "(whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
      (\<lambda>(i, j). do {
         guard (\<lambda>s. i < 316);
         guard (\<lambda>s. 0 \<le> i);
         modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) x));
         return (i + 1, j - 1)
       }) (i0, j0) :: (int \<times> 32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (i0 + int (unat j0), 0) \<and> t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat i0) (nat i0 + unat j0) x) s\<rbrace>"
proof -
  define I where "I = (\<lambda>(v :: int \<times> 32 word) (t :: lifted_globals). i0 \<le> fst v \<and>
    nat (fst v) + unat (snd v) = nat i0 + unat j0 \<and>
    t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat i0) (nat (fst v)) x) s)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(v :: int \<times> 32 word, t :: lifted_globals). unat (snd v))"])
    subgoal by simp
    subgoal unfolding I_def by simp
    subgoal premises p for v t
    proof -
      obtain i j where v: "v = (i, j)"
        by (cases v)
      have j0: "j = 0" and il: "i0 \<le> i" and iv: "nat i = nat i0 + unat j0"
        and t: "t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat i0) (nat i) x) s"
        using p unfolding I_def v by simp_all
      have "i = i0 + int (unat j0)"
        using iv il i0 by linarith
      then show ?thesis
        using j0 t iv unfolding v by simp
    qed
    subgoal premises p for v t
    proof -
      obtain i j where v: "v = (i, j)"
        by (cases v)
      have j0: "j \<noteq> 0" and il: "i0 \<le> i" and iv: "nat i + unat j = nat i0 + unat j0"
        and t: "t = ll_''_update (\<lambda>_. afill (ll_'' s) (nat i0) (nat i) x) s"
        using p unfolding I_def v by simp_all
      have uj: "0 < unat j"
        using j0 by (simp add: unat_gt_0)
      have i316: "nat i < 316"
        using iv uj b by linarith
      have lt: "i < 316" "0 \<le> i"
        using i316 il i0 by linarith+
      have ui: "nat (i + 1) = Suc (nat i)"
        using lt by simp
      have uj': "unat (j - 1) = unat j - 1"
        using j0 by (simp add: unat_minus_one)
      have f: "Arrays.update (afill (ll_'' s) (nat i0) (nat i) x) (nat i) x = afill (ll_'' s) (nat i0) (nat (i + 1)) x"
        unfolding ui using il i0 by (simp add: afill_Suc)
      show ?thesis
        unfolding v
        apply simp
        apply runs_to_vcg
        using lt il iv ui uj' uj f t unfolding I_def by auto
    qed
    done
qed

lemma rep_branch:
  fixes s :: lifted_globals and n W C M x R :: "32 word" and i :: int
  assumes st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and W: "unat W \<le> 16" "Wn = unat W" and M: "M = mask (unat W)" and C: "unat C + 2 ^ unat W \<le> 139"
    and gb: "get_bits (bytes_bits cs) j (unat W) = Some (r, j')"
    and i0: "0 \<le> i" and room: "nat i + (unat C + r) \<le> unat n" and n316: "unat n \<le> 316"
  shows "(do {
       (b, k) \<leftarrow> liftE (NBU W w (b, k));
       j \<leftarrow> return (C + (u32_of_ulg b && M));
       when (n < word_of_int i + j) (throw 1);
       liftE (do {
         (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
           (\<lambda>(i, j). do {
              guard (\<lambda>s. i < 316);
              guard (\<lambda>s. 0 \<le> i);
              modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) x));
              return (i + 1, j - 1)
            }) (i, j);
         return (shiftr b Wn, i, k - W, R)
       })
     } :: (int, ulg \<times> int \<times> 32 word \<times> 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>res t. \<exists>b' k'. res = Result (b', i + int (unat C + r), k', R) \<and>
      dec_statel cs obs j' os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> loerase t = loerase s \<and>
      ll_'' t = afill (ll_'' s) (nat i) (nat i + (unat C + r)) x\<rbrace>"
proof -
  have r139: "r < 139"
  proof -
    have "r < 2 ^ unat W"
      using get_bits_pbits[OF gb] pbits_def bits_nat_less'[of "map (pbit cs) [j..<j + unat W]"] by simp
    then show ?thesis
      using C by linarith
  qed
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF NBU_field[OF st oc W(1) M gb]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
    subgoal premises p for res u b1 k1
    proof -
      have mw: "u32_of_ulg b1 AND M = (of_nat r :: 32 word)" and st1: "dec_statel cs obs j' os (b1 >> unat W) (k1 - W) w u"
        and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" and e1: "dec_erase (oerase u) = dec_erase (oerase s)"
        using p by simp_all
      have cw: "C + (u32_of_ulg b1 AND M) = of_nat (unat C + r)"
        unfolding mw by simp
      have cw2: "C + of_nat r = (of_nat (unat C + r) :: 32 word)"
        by simp
      have uw: "unat (of_nat (unat C + r) :: 32 word) = unat C + r"
        by (rule unat_of_nat_eq) (use r139 C in simp)
      have ucr: "unat (C + of_nat r :: 32 word) = unat C + r"
        unfolding cw2 by (rule uw)
      have nlt: "\<not> n < word_of_int i + (C + of_nat r)"
      proof -
        have wi: "(word_of_int i :: 32 word) = of_nat (nat i)"
          using i0 by simp
        have "unat (of_nat (nat i) :: 32 word) = nat i"
          by (rule unat_of_nat_eq) (use room n316 in simp)
        then have "unat (of_nat (nat i) + (C + of_nat r) :: 32 word) = nat i + (unat C + r)"
          using ucr room n316 by (subst unat_add_lem[THEN iffD1]) simp_all
        then show ?thesis
          unfolding wi using room by (simp add: word_less_nat_alt)
      qed
      have b316: "nat i + unat (C + of_nat r :: 32 word) \<le> 316"
        unfolding ucr using room n316 by simp
      have llu: "ll_'' u = ll_'' s"
        using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
      show ?thesis
        apply (simp only: cw)?
        apply runs_to_vcg
        subgoal using nlt by simp
        apply (rule runs_to_weaken[OF rep_loop[OF i0 b316]])
        apply (elim conjE)
        apply hypsubst
        apply (simp only: case_exception_or_result_Result prod.case ucr)
        apply runs_to_vcg
          apply (insert st1 o1 loerase_dec[OF e1] llu W(2))
          apply simp_all
        done
    qed
    done
qed

subsection \<open>One step\<close>

definition rl_body :: "32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 word ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow>
    ulg \<times> int \<times> 32 word \<times> 32 word \<Rightarrow> (int, ulg \<times> int \<times> 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "rl_body tlp blp tdp m n w = (\<lambda>(b, i, k, l). do {
     (b, j, k) \<leftarrow> RLD tlp blp tdp m w b k;
     condition (\<lambda>s. j < 0x10)
       (liftE (do {
          guard (\<lambda>s. i < 316);
          guard (\<lambda>s. 0 \<le> i);
          modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) j));
          return (b, i + 1, k, j)
        }))
       (condition (\<lambda>s. j = 0x10)
          (do {
             (b, k) \<leftarrow> liftE (NBU 2 w (b, k));
             j \<leftarrow> return (3 + (u32_of_ulg b && 3));
             when (n < word_of_int i + j) (throw 1);
             liftE (do {
               (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
                 (\<lambda>(i, j). do {
                    guard (\<lambda>s. i < 316);
                    guard (\<lambda>s. 0 \<le> i);
                    modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) l));
                    return (i + 1, j - 1)
                  }) (i, j);
               return (shiftr b 2, i, k - 2, l)
             })
           })
          (condition (\<lambda>s. j = 0x11)
             (do {
                (b, k) \<leftarrow> liftE (NBU 3 w (b, k));
                j \<leftarrow> return (3 + (u32_of_ulg b && 7));
                when (n < word_of_int i + j) (throw 1);
                liftE (do {
                  (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
                    (\<lambda>(i, j). do {
                       guard (\<lambda>s. i < 316);
                       guard (\<lambda>s. 0 \<le> i);
                       modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) 0));
                       return (i + 1, j - 1)
                     }) (i, j);
                  return (shiftr b 3, i, k - 3, 0)
                })
              })
             (do {
                (b, k) \<leftarrow> liftE (NBU 7 w (b, k));
                j \<leftarrow> return (0xB + (u32_of_ulg b && 0x7F));
                when (n < word_of_int i + j) (throw 1);
                liftE (do {
                  (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
                    (\<lambda>(i, j). do {
                       guard (\<lambda>s. i < 316);
                       guard (\<lambda>s. 0 \<le> i);
                       modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) 0));
                       return (i + 1, j - 1)
                     }) (i, j);
                  return (shiftr b 7, i, k - 7, 0)
                })
              })))
   })"

lemma wst_rl_body: "q \<noteq> tdp \<Longrightarrow> wst q (rl_body tlp blp tdp m n w x)"
  unfolding rl_body_def RLD_def NBs_def NBU_def
  by (intro wst_intros wst_fill_inbuf) simp_all

lemma wst_frame:
  assumes "\<And>q. P q \<Longrightarrow> wst q f"
  shows "f \<bullet> s ?\<lbrace>\<lambda>r t. \<forall>q. P q \<longrightarrow> heap_w32 t q = heap_w32 s q\<rbrace>"
  by (rule runs_to_partial_all) (rule wstD[OF assms refl])

definition rlq :: "byte list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> 32 word \<Rightarrow>
    lifted_globals \<Rightarrow> (int option, ulg \<times> int \<times> 32 word \<times> 32 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rlq obs bt N cs os lens i' acc w s r t \<longleftrightarrow> loerase t = loerase s \<and> (\<exists>b2 i2 k2 l2 j2 acc2. r = Result (b2, i2, k2, l2) \<and>
     dec_statel cs obs j2 os b2 k2 w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> read_lens bt N (bytes_bits cs) j2 (unat l2) acc2 = Some (lens, i') \<and>
     0 \<le> i2 \<and> nat i2 = length acc2 \<and> length acc < length acc2 \<and> length acc2 \<le> N \<and>
     (\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k) \<and> unat l2 < 16)"

lemma aview_rep:
  assumes la: "\<forall>k < length acc. aview a k = acc ! k" and lt: "length acc + m \<le> 316"
  shows "\<forall>k < length (acc @ replicate m (unat x)).
    aview (afill (a :: 32 word[316]) (length acc) (length acc + m) x) k = (acc @ replicate m (unat x)) ! k"
proof (intro allI impI)
  fix k assume k: "k < length (acc @ replicate m (unat x))"
  have av: "aview (afill a (length acc) (length acc + m) x) k =
      (if length acc \<le> k \<and> k < length acc + m then unat x else aview a k)"
    by (rule aview_afill) (use lt in simp)
  show "aview (afill a (length acc) (length acc + m) x) k = (acc @ replicate m (unat x)) ! k"
    using k la unfolding av by (auto simp: nth_append)
qed

lemma rep_case:
  fixes s :: lifted_globals and n W C M x :: "32 word" and i :: int
  assumes st: "dec_statel cs obs j1 os b1 k1 w u" and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" and lu: "loerase u = loerase s"
    and llu: "ll_'' u = ll_'' s"
    and W: "unat W \<le> 16" "Wn = unat W" and M: "M = mask (unat W)" and C: "unat C + 2 ^ unat W \<le> 139"
    and gb: "get_bits (bytes_bits cs) j1 (unat W) = Some (r, j')"
    and i0: "0 \<le> i" and ia: "nat i = length acc" and room: "length acc + (unat C + r) \<le> unat n"
    and n316: "unat n \<le> 316" and la: "\<forall>k < length acc. aview (ll_'' s) k = acc ! k"
    and sp: "read_lens bt (unat n) (bytes_bits cs) j' (unat x) (acc @ replicate (unat C + r) (unat x)) = Some (lens, i')"
    and x16: "unat x < 16" and C1: "1 \<le> unat C"
  shows "(do {
       (b, k) \<leftarrow> liftE (NBU W w (b1, k1));
       j \<leftarrow> return (C + (u32_of_ulg b && M));
       when (n < word_of_int i + j) (throw 1);
       liftE (do {
         (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
           (\<lambda>(i, j). do {
              guard (\<lambda>s. i < 316);
              guard (\<lambda>s. 0 \<le> i);
              modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) x));
              return (i + 1, j - 1)
            }) (i, j);
         return (shiftr b Wn, i, k - W, x)
       })
     } :: (int, ulg \<times> int \<times> 32 word \<times> 32 word, lifted_globals) exn_monad) \<bullet> u
    \<lbrace>rlq obs bt (unat n) cs os lens i' acc w s\<rbrace>"
proof -
  have room': "nat i + (unat C + r) \<le> unat n"
    using room ia by simp
  have ni0: "nat (i + int m) = length acc + m" for m
    using i0 ia by simp
  note ni = ni0[of "unat C + r"]
  show ?thesis
    apply (rule runs_to_weaken[OF rep_branch[OF st o1 W M C gb i0 room' n316]])
    subgoal premises q for res t
    proof -
      obtain b' k' where q1: "res = Result (b', i + int (unat C + r), k', x)" "dec_statel cs obs j' os b' k' w t"
        "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" "loerase t = loerase u" "ll_'' t = afill (ll_'' u) (nat i) (nat i + (unat C + r)) x"
        using q by blast
      have av: "\<forall>k < length (acc @ replicate (unat C + r) (unat x)). aview (ll_'' t) k = (acc @ replicate (unat C + r) (unat x)) ! k"
        using aview_rep[OF la, of "unat C + r" x] room n316 q1(5) llu ia by simp
      show ?thesis
        unfolding rlq_def
        apply (rule conjI)
        subgoal using q1(4) lu by simp
        apply (rule exI[of _ b'])
        apply (rule exI[of _ "i + int (unat C + r)"])
        apply (rule exI[of _ k'])
        apply (rule exI[of _ x])
        apply (rule exI[of _ j'])
        apply (rule exI[of _ "acc @ replicate (unat C + r) (unat x)"])
        using q1 sp i0 ia room av x16 C1 ni by simp
    qed
    done
qed

lemma rl_step:
  fixes s :: lifted_globals and n tlb l :: "32 word" and bl i :: int
  assumes tabs: "bl_tab bt (nat bl) tlb (pool_of s)" "length bt = 19" and b: "0 \<le> bl" "bl \<le> 16"
    and st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and sp: "read_lens bt (unat n) (bytes_bits cs) j (unat l) acc = Some (lens, i')"
    and i0: "0 \<le> i" and ia: "nat i = length acc" and lt: "length acc < unat n" and n316: "unat n \<le> 316"
    and la: "\<forall>k < length acc. aview (ll_'' s) k = acc ! k" and l16: "unat l < 16"
    and sl: "rl_slots tlp blp tdp tlb bl s" and mm: "m = UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])"
  shows "rl_body tlp blp tdp m n w (b, i, k, l) \<bullet> s \<lbrace>rlq obs bt (unat n) cs os lens i' acc w s\<rbrace>"
  using sp lt
proof (cases rule: read_lens_SomeE)
  case (lit sy j1)
  have usy: "unat (of_nat sy :: 32 word) = sy"
    using lit(2) by (simp add: unat_of_nat_eq)
  have sy16: "(of_nat sy :: 32 word) < 0x10"
    using usy lit(2) by (simp add: word_less_nat_alt)
  have il: "i < 316"
    using ia lt n316 i0 by linarith
  show ?thesis
    unfolding rl_body_def prod.case
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF RLD_correct[OF tabs b st oc lit(1) sl mm]])
    subgoal premises p for r t
    proof -
      obtain b1 k1 where r: "r = Result (b1, of_nat sy, k1)" and st1: "dec_statel cs obs j1 os b1 k1 w t"
        and o1: "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" and e1: "dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
        using p by blast
      have llt: "ll_'' t = ll_'' s"
        using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
      have av: "\<forall>k < length (acc @ [sy]). aview (Arrays.update (ll_'' t) (nat i) (of_nat sy)) k = (acc @ [sy]) ! k"
      proof (intro allI impI)
        fix k assume k: "k < length (acc @ [sy])"
        have "aview (Arrays.update (ll_'' t) (nat i) (of_nat sy)) = (aview (ll_'' t))(nat i := unat (of_nat sy :: 32 word))"
          by (rule aview_update) (use ia lt n316 in simp)
        then show "aview (Arrays.update (ll_'' t) (nat i) (of_nat sy)) k = (acc @ [sy]) ! k"
          using k la llt ia usy by (auto simp: nth_append less_Suc_eq)
      qed
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
        apply (simp only: runs_to_condition_iff sy16 if_True liftE_bind[symmetric] liftE_guard liftE_modify liftE_return)
        apply (simp only: runs_to_guard_bind_iff res_exc_triv simp_thms)
        apply (rule conjI)
        subgoal using il by simp
        apply (rule conjI)
        subgoal using i0 by simp
        apply runs_to_vcg
        subgoal
          unfolding rlq_def
          apply (rule conjI)
          subgoal using loerase_w32[OF e1] by simp
          apply (rule exI[of _ b1])
          apply (rule exI[of _ "i + 1"])
          apply (rule exI[of _ k1])
          apply (rule exI[of _ "of_nat sy"])
          apply (rule exI[of _ j1])
          apply (rule exI[of _ "acc @ [sy]"])
          using st1 o1 lit(3) usy i0 ia lt av lit(2) by simp
        done
    qed
    done
next
  case (rep j1 r j')
  have W: "unat (2 :: 32 word) \<le> 16" "(2::nat) = unat (2 :: 32 word)" and M: "(3 :: 32 word) = mask (unat (2 :: 32 word))"
    and C: "unat (3 :: 32 word) + 2 ^ unat (2 :: 32 word) \<le> 139"
    by (simp_all add: mask_def)
  have gb: "get_bits (bytes_bits cs) j1 (unat (2 :: 32 word)) = Some (r, j')"
    using rep(2) by simp
  have c16: "\<not> (of_nat 16 :: 32 word) < 0x10" "(of_nat 16 :: 32 word) = 0x10"
    "((0x10 :: 32 word) < 0x10) = False" "((0x10 :: 32 word) = 0x10) = True"
    by simp_all
  show ?thesis
    unfolding rl_body_def prod.case
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF RLD_correct[OF tabs b st oc rep(1) sl mm]])
    subgoal premises p for ra t
    proof -
      obtain b1 k1 where r: "ra = Result (b1, of_nat 16, k1)" and st1: "dec_statel cs obs j1 os b1 k1 w t"
        and o1: "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" and e1: "dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
        using p by blast
      have llt: "ll_'' t = ll_'' s"
        using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
      note RC = rep_case[OF st1 o1 loerase_w32[OF e1] llt W M C gb i0 ia _ n316 la]
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
        apply (simp only: runs_to_condition_iff c16 if_False if_True)
        apply (rule RC)
        using rep(3,4) l16 by simp_all
    qed
    done
next
  case (z3 j1 r j')
  have W: "unat (3 :: 32 word) \<le> 16" "(3::nat) = unat (3 :: 32 word)" and M: "(7 :: 32 word) = mask (unat (3 :: 32 word))"
    and C: "unat (3 :: 32 word) + 2 ^ unat (3 :: 32 word) \<le> 139"
    by (simp_all add: mask_def)
  have gb: "get_bits (bytes_bits cs) j1 (unat (3 :: 32 word)) = Some (r, j')"
    using z3(2) by simp
  have c17: "\<not> (of_nat 17 :: 32 word) < 0x10" "(of_nat 17 :: 32 word) \<noteq> 0x10" "(of_nat 17 :: 32 word) = 0x11"
    "((0x11 :: 32 word) < 0x10) = False" "((0x11 :: 32 word) = 0x10) = False" "((0x11 :: 32 word) = 0x11) = True"
    by simp_all
  show ?thesis
    unfolding rl_body_def prod.case
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF RLD_correct[OF tabs b st oc z3(1) sl mm]])
    subgoal premises p for ra t
    proof -
      obtain b1 k1 where r: "ra = Result (b1, of_nat 17, k1)" and st1: "dec_statel cs obs j1 os b1 k1 w t"
        and o1: "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" and e1: "dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
        using p by blast
      have llt: "ll_'' t = ll_'' s"
        using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
      note RC = rep_case[OF st1 o1 loerase_w32[OF e1] llt W M C gb i0 ia _ n316 la]
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
        apply (simp only: runs_to_condition_iff c17 if_False if_True)
        apply (rule RC)
        using z3(3,4) by simp_all
    qed
    done
next
  case (z7 sy j1 r j')
  have sy19: "sy < 19"
    using bl_lookup(3)[OF tabs z7(1)] .
  have sy18: "sy = 18"
    using sy19 z7(2) by simp
  have W: "unat (7 :: 32 word) \<le> 16" "(7::nat) = unat (7 :: 32 word)" and M: "(0x7F :: 32 word) = mask (unat (7 :: 32 word))"
    and C: "unat (0xB :: 32 word) + 2 ^ unat (7 :: 32 word) \<le> 139"
    by (simp_all add: mask_def)
  have gb: "get_bits (bytes_bits cs) j1 (unat (7 :: 32 word)) = Some (r, j')"
    using z7(3) by simp
  have c18: "\<not> (of_nat 18 :: 32 word) < 0x10" "(of_nat 18 :: 32 word) \<noteq> 0x10" "(of_nat 18 :: 32 word) \<noteq> 0x11"
    "((0x12 :: 32 word) < 0x10) = False" "((0x12 :: 32 word) = 0x10) = False" "((0x12 :: 32 word) = 0x11) = False"
    by simp_all
  show ?thesis
    unfolding rl_body_def prod.case
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF RLD_correct[OF tabs b st oc z7(1) sl mm]])
    subgoal premises p for ra t
    proof -
      obtain b1 k1 where r: "ra = Result (b1, of_nat 18, k1)" and st1: "dec_statel cs obs j1 os b1 k1 w t"
        and o1: "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" and e1: "dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
        using p sy18 by blast
      have llt: "ll_'' t = ll_'' s"
        using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
      note RC = rep_case[OF st1 o1 loerase_w32[OF e1] llt W M C gb i0 ia _ n316 la]
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
        apply (simp only: runs_to_condition_iff c18 if_False if_True)
        apply (rule RC)
        using z7(4,5) by simp_all
    qed
    done
qed

subsection \<open>The loop reading the code lengths\<close>

theorem rl_loop:
  fixes s :: lifted_globals and n tlb :: "32 word" and bl :: int
  assumes tabs: "bl_tab bt (nat bl) tlb (pool_of s)" "length bt = 19" and b: "0 \<le> bl" "bl \<le> 16"
    and st: "dec_statel cs obs i os b0 k0 w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and sp: "read_lens bt (unat n) (bytes_bits cs) i 0 [] = Some (lens, i')"
    and n316: "unat n \<le> 316"
    and sl: "rl_slots tlp blp tdp tlb bl s" and mm: "m = UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])"
  shows "whileLoop (\<lambda>(b, i, k, l) s. word_of_int i < n) (rl_body tlp blp tdp m n w) (b0, 0, k0, 0) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>b' i2 k' l'. r = Result (b', i2, k', l') \<and> dec_statel cs obs i' os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and>
      length lens = unat n \<and> (\<forall>k < unat n. aview (ll_'' t) k = lens ! k) \<and> loerase t = loerase s\<rbrace>"
proof -
  define W where "W = (\<lambda>(v :: ulg \<times> int \<times> 32 word \<times> 32 word) (t :: lifted_globals). case v of (b, i, k, l) \<Rightarrow>
    \<exists>j2 acc2. dec_statel cs obs j2 os b k w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and>
    read_lens bt (unat n) (bytes_bits cs) j2 (unat l) acc2 = Some (lens, i') \<and> 0 \<le> i \<and> nat i = length acc2 \<and>
    length acc2 \<le> unat n \<and> (\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k) \<and> unat l < 16)"
  define LI where "LI = (\<lambda>(r :: (int option, ulg \<times> int \<times> 32 word \<times> 32 word) exception_or_result) (t :: lifted_globals).
    loerase t = loerase s \<and> rl_slots tlp blp tdp tlb bl t \<and> (\<forall>e. r \<noteq> Exn e) \<and> (\<forall>v. r = Result v \<longrightarrow> W v t))"
  have init: "W (b0, 0, k0, 0) s"
    unfolding W_def using st oc sp by auto
  have wi: "(word_of_int i2 :: 32 word) < n \<longleftrightarrow> nat i2 < unat n" if "0 \<le> i2" "nat i2 \<le> unat n" for i2
  proof -
    have e: "(word_of_int i2 :: 32 word) = of_nat (nat i2)"
      using that by simp
    have "unat (of_nat (nat i2) :: 32 word) = nat i2"
      by (rule unat_of_nat_eq) (use that n316 in simp)
    then show ?thesis
      unfolding e by (simp add: word_less_nat_alt)
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and
          R = "measure (\<lambda>(v :: ulg \<times> int \<times> 32 word \<times> 32 word, t :: lifted_globals). unat n - nat (fst (snd v)))"])
    subgoal by simp
    subgoal unfolding LI_def using init sl by simp
    subgoal premises p for v t
    proof -
      obtain b2 i2 k2 l2 where v: "v = (b2, i2, k2, l2)"
        by (cases v) auto
      have nl: "\<not> word_of_int i2 < n" and lt: "loerase t = loerase s" and w: "W (b2, i2, k2, l2) t"
        using p unfolding LI_def v by simp_all
      obtain j2 acc2 where w1: "dec_statel cs obs j2 os b2 k2 w t" "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0"
        "read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2 = Some (lens, i')" "0 \<le> i2" "nat i2 = length acc2"
        "length acc2 \<le> unat n" "\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k"
        using w unfolding W_def by auto
      have len: "length acc2 = unat n"
        using nl wi[OF w1(4)] w1(5,6) by simp
      have d: "lens = acc2" "i' = j2"
        using read_lens_done[OF w1(3)] len by simp_all
      show ?thesis
        unfolding v using w1 len d lt by auto
    qed
    subgoal premises p for e t
      using p unfolding LI_def by simp
    subgoal premises p for v t
    proof -
      obtain b2 i2 k2 l2 where v: "v = (b2, i2, k2, l2)"
        by (cases v) auto
      have il: "word_of_int i2 < n" and lt: "loerase t = loerase s" and w: "W (b2, i2, k2, l2) t"
        and slt: "rl_slots tlp blp tdp tlb bl t"
        using p unfolding LI_def v by simp_all
      have qn: "tlp \<noteq> tdp" "mptr blp \<noteq> tdp" and hq: "heap_w32 t tlp = tlb" "heap_w32 t (mptr blp) = word_of_int bl"
        using slt by (auto simp: rl_slots_def)
      obtain j2 acc2 where w1: "dec_statel cs obs j2 os b2 k2 w t" "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0"
        "read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2 = Some (lens, i')" "0 \<le> i2" "nat i2 = length acc2"
        "length acc2 \<le> unat n" "\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k" "unat l2 < 16"
        using w unfolding W_def by auto
      have ltn: "length acc2 < unat n"
        using il wi[OF w1(4)] w1(5,6) by simp
      have tabs': "bl_tab bt (nat bl) tlb (pool_of t)"
        using tabs(1) loerase_sel(1)[OF lt] by simp
      show ?thesis
        unfolding v
        apply (rule runs_to_weaken[OF runs_to_of_runs_to_partial_runs_to'[OF rl_step[OF tabs' tabs(2) b w1(1,2,3,4,5) ltn n316 w1(7,8) slt mm]
              runs_to_partial_conj[OF runs_to_partial_of_runs_to[OF rl_step[OF tabs' tabs(2) b w1(1,2,3,4,5) ltn n316 w1(7,8) slt mm]]
                runs_to_partial_conj[OF wstD[OF wst_rl_body[OF qn(1)] hq(1)] wstD[OF wst_rl_body[OF qn(2)] hq(2)]]]]])
        subgoal premises q0 for r u
        proof -
          have q: "rlq obs bt (unat n) cs os lens i' acc2 w t r u" and hu: "heap_w32 u tlp = tlb" "heap_w32 u (mptr blp) = word_of_int bl"
            using q0 by simp_all
          have slu: "rl_slots tlp blp tdp tlb bl u"
            using slt hu by (simp add: rl_slots_def)
          obtain b3 i3 k3 l3 j3 acc3 where q1: "loerase u = loerase t" "r = Result (b3, i3, k3, l3)"
            "dec_statel cs obs j3 os b3 k3 w u" "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0"
            "read_lens bt (unat n) (bytes_bits cs) j3 (unat l3) acc3 = Some (lens, i')"
            "0 \<le> i3" "nat i3 = length acc3" "length acc2 < length acc3" "length acc3 \<le> unat n"
            "\<forall>k < length acc3. aview (ll_'' u) k = acc3 ! k" "unat l3 < 16"
            using q unfolding rlq_def by blast
          have "W (b3, i3, k3, l3) u"
            unfolding W_def using q1 by auto
          moreover have "unat n - nat i3 < unat n - nat i2"
            using q1(7,8,9) w1(5) by simp
          ultimately show ?thesis
            using q1 lt slu unfolding LI_def by auto
        qed
        done
    qed
    done
qed

end

end
