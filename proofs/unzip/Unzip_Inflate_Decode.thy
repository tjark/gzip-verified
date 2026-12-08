theory Unzip_Inflate_Decode
  imports Unzip_Copy
begin

section \<open>The inlined table lookup of \<open>inflate_codes\<close>\<close>

context gzip_all_global_addresses
begin

text \<open>\<open>NEEDBITS(n)\<close> in \<open>inflate_codes\<close>.\<close>

definition NB :: "32 word \<Rightarrow> 32 word \<Rightarrow> ulg \<times> 32 word \<Rightarrow> (ulg \<times> 32 word, lifted_globals) res_monad" where
  "NB n w bk = whileLoop (\<lambda>(b, k) s. k < n)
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

abbreviation hp :: "lifted_globals \<Rightarrow> 32 word \<Rightarrow> huft_C" where
  "hp s t \<equiv> heap_huft_C s (huft_pool_'' s +\<^sub>p uint t)"

text \<open>One step of the \<open>do \<dots> while\<close> loop at a pointer entry.\<close>

definition DW :: "32 word \<Rightarrow> ulg \<times> 32 word \<times> 32 word \<times> 32 word \<Rightarrow>
    (int + 'a, ulg \<times> 32 word \<times> 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "DW w = (\<lambda>(b, e, k, t). do {
     when (e = 0x63) (throw (Inl 1));
     liftE (do {
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
       guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width);
       b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
       k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
       e \<leftarrow> return (e - 0x10);
       (b, k) \<leftarrow> NB e w (b, k);
       x \<leftarrow> guard (\<lambda>s. e < 0x11);
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
       t \<leftarrow> gets (\<lambda>s. (t_C (hp s t)) + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[unat e])));
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
       e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
       return (b, e, k, t)
     })
   })"

text \<open>The whole lookup of one code: from \<open>NEEDBITS(bl)\<close> to the final \<open>DUMPBITS\<close>.\<close>

definition DEC :: "32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow>
    (int + 'a, ulg \<times> 32 word \<times> 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "DEC tz0 bl w b k = do {
     (b, k) \<leftarrow> liftE (NB (word_of_int bl) w (b, k));
     t \<leftarrow> return (tz0 + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
     (b, e, k, t) \<leftarrow> condition (\<lambda>s. 0x10 < e)
       (do {
          when (e = 0x63) (throw (Inl 1));
          guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width);
          b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
          k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
          e \<leftarrow> return (e - 0x10);
          (b, k) \<leftarrow> liftE (NB e w (b, k));
          liftE (do {
            guard (\<lambda>s. e < 0x11);
            guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t))
          });
          t \<leftarrow> gets (\<lambda>s. (t_C (hp s t)) + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[unat e])));
          guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
          e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
          whileLoop (\<lambda>(b, e, k, t) s. 0x10 < e) (DW w) (b, e, k, t)
        })
       (return (b, e, k, t));
     liftE (do {
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
       guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width)
     });
     b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
     k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
     return (b, e, k, t)
   }"

lemma DEC_bind:
  "do {
     (b, k) \<leftarrow> liftE (NB (word_of_int bl) w (b, k));
     t \<leftarrow> return (tz0 + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
     (b, e, k, t) \<leftarrow> condition (\<lambda>s. 0x10 < e)
       (do {
          when (e = 0x63) (throw (Inl 1));
          guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width);
          b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
          k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
          e \<leftarrow> return (e - 0x10);
          (b, k) \<leftarrow> liftE (NB e w (b, k));
          liftE (do {
            guard (\<lambda>s. e < 0x11);
            guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t))
          });
          t \<leftarrow> gets (\<lambda>s. (t_C (hp s t)) + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[unat e])));
          guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
          e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
          whileLoop (\<lambda>(b, e, k, t) s. 0x10 < e) (DW w) (b, e, k, t)
        })
       (return (b, e, k, t));
     liftE (do {
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
       guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width)
     });
     b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
     k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
     f b e k t
   } = do { (b, e, k, t) \<leftarrow> DEC tz0 bl w b k; f b e k t }"
  by (simp add: DEC_def bind_assoc case_prod_unfold)

lemma NB_full:
  assumes "dec_statelr cs obs i os b k w s" "la L k s" "n \<le> 16"
  shows "NB n w (b, k) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_statelr cs obs i os b' k' w t \<and> la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and>
       dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and> (src_eof_'' t = 0 \<longrightarrow> outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)\<rbrace>"
proof -
  have d: "dec_oklr cs i b k s" and o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using assms(1) by (simp_all add: dec_statelr_def)
  have r: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)"
    using o by (simp add: out_ok_def)
  show ?thesis
    unfolding NB_def
    apply (rule runs_to_weaken[OF NEEDBITS_loopg[OF d assms(2,3) r m]])
    subgoal premises p for r t
    proof -
      obtain b' k' where q: "r = Result (b', k')" "dec_oklr cs i b' k' t" "n \<le> k'" "dec_framef s t"
        "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" "mem_ok t"
        "src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
        "la (max L (unat n - 1)) k' t"
        using p by blast
      have e: "dec_erase (oerase t) = dec_erase (oerase s)"
        using q(4) by (simp add: dec_framef_def)
      have "out_ok obs os (t\<lparr>outcnt_'' := w\<rparr>)"
        using q(5) o dec_framef_sel(7)[OF e] by (simp add: out_ok_def)
      moreover have "doe t = doe s" "dst_cap_'' t = dst_cap_'' s"
        using dec_framef_doe[OF q(4)] by simp_all
      ultimately show ?thesis
        using q unfolding dec_statelr_def by blast
    qed
    done
qed

lemma pool_of_doe: "doe t = doe s \<Longrightarrow> pool_of t = pool_of s"
proof -
  assume e: "doe t = doe s"
  have "heap_huft_C (doe t) = heap_huft_C (doe s)" "huft_pool_'' (doe t) = huft_pool_'' (doe s)"
    "IS_VALID(huft_C) (doe t) = IS_VALID(huft_C) (doe s)"
    using e by simp_all
  then show ?thesis
    by (intro pool_of_cong) (simp_all add: doe_def out_erase_def dec_erase_def)
qed

lemma read_bitsl:
  assumes "dec_oklr cs j b k u" "L \<le> unat k" "L \<le> 16"
  shows "unat (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = sbits (pbit cs) j L"
proof -
  have "buf_ok cs j (unat k) (unat b)"
    using assms(1) by (simp add: dec_oklr_def)
  then have "unat b mod 2 ^ L = pbits cs j L"
    using pbits_mod[OF assms(2)] by (simp add: buf_ok_def)
  then show ?thesis
    using unat_and_mask_mod[of "u32_of_ulg b :: 32 word" L] unat_u32_of_ulg_mod[of L b] assms(3)
    by (simp add: mask_bits_mask[OF assms(3)] pbits_sbits)
qed

text \<open>One table lookup: the index of the entry and what the walk says about it.\<close>

lemma lookupl:
  assumes ok: "dec_oklr cs j b k u" and pu: "pool_of u = P" and Lk: "L \<le> unat k"
    and wk: "walk f P ta L (pbit cs) j = Some (ix, i')" and tw: "unat (tw :: 32 word) = ta"
  obtains f0 I e1 b1 n1 t2 where "f = Suc f0" "L \<le> 16"
    "tw + (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = of_nat I"
    "uint (of_nat I :: 32 word) = int I" "unat (of_nat I :: 32 word) = I"
    "P I = Some (e1, b1, n1, t2)" "b1 \<le> L" "L \<le> b1 + 8"
    "e1 \<le> 16 \<Longrightarrow> ix = I \<and> i' = j + b1"
    "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk f0 P t2 (e1 - 16) (pbit cs) (j + b1) = Some (ix, i')"
proof -
  obtain f0 e1 b1 n1 t2 where f: "f = Suc f0" and L: "L \<le> 16"
    and p1: "P (ta + sbits (pbit cs) j L) = Some (e1, b1, n1, t2)" and b1: "b1 \<le> L" and b8: "L \<le> b1 + 8"
    and lf: "e1 \<le> 16 \<Longrightarrow> ix = ta + sbits (pbit cs) j L \<and> i' = j + b1"
    and nd: "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk f0 P t2 (e1 - 16) (pbit cs) (j + b1) = Some (ix, i')"
    by (rule walk_SomeE[OF wk]) blast
  define I where "I = ta + sbits (pbit cs) j L"
  have lt: "I < 0x40000"
    using pool_ofD(1)[of u I] p1 pu by (simp add: I_def)
  have r: "unat (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = sbits (pbit cs) j L"
    by (rule read_bitsl[OF ok Lk L])
  have u: "unat (tw + (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))) = I"
    using lt r tw by (simp add: I_def unat_add_lem[THEN iffD1])
  have un: "unat (of_nat I :: 32 word) = I"
    using lt by (simp add: unat_of_nat_eq)
  show ?thesis
  proof (rule that[OF f L _ _ un _ b1 b8])
    show "tw + (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = of_nat I"
      using u by (metis word_unat.Rep_inverse)
    show "uint (of_nat I :: 32 word) = int I"
      using un by (metis uint_nat)
    show "P I = Some (e1, b1, n1, t2)"
      using p1 by (simp add: I_def)
    show "e1 \<le> 16 \<Longrightarrow> ix = I \<and> i' = j + b1"
      using lf by (simp add: I_def)
    show "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk f0 P t2 (e1 - 16) (pbit cs) (j + b1) = Some (ix, i')"
      by (rule nd)
  qed
qed

text \<open>The invariant of the \<open>do \<dots> while\<close> loop: the entry at \<open>t\<close> has been looked up.\<close>

definition dec_invl :: "byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    ulg \<times> 32 word \<times> 32 word \<times> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_invl obs cs os w s ix i' fu v u \<longleftrightarrow> (case v of (b, e, k, t) \<Rightarrow> \<exists>j bb n t1.
     dec_statelr cs obs j os b k w u \<and> la (7 + bb) k u \<and> dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s \<and>
     pool_of s (unat t) = Some (unat e, bb, n, t1) \<and> bb \<le> unat k \<and>
     (unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb) \<and>
     (16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')))"

definition DWr :: "32 word \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow>
    (ulg \<times> 32 word \<times> 32 word \<times> 32 word, lifted_globals) res_monad" where
  "DWr w b e k t = do {
     guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width);
     b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
     k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
     e \<leftarrow> return (e - 0x10);
     (b, k) \<leftarrow> NB e w (b, k);
     guard (\<lambda>s. e < 0x11);
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     t \<leftarrow> gets (\<lambda>s. (t_C (hp s t)) + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[unat e])));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
     return (b, e, k, t)
   }"

lemma DW_eq:
  "DW w (b, e, k, t) = do {
     when (e = 0x63) (throw (Inl 1));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     liftE (DWr w b e k t)
   }"
  by (simp add: DW_def DWr_def liftE_bind[symmetric] bind_assoc)

lemma DEC_alt:
  "DEC tz0 bl w b k = do {
     (b, k) \<leftarrow> liftE (NB (word_of_int bl) w (b, k));
     t \<leftarrow> return (tz0 + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     e \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (e_C (hp s t)));
     (b, e, k, t) \<leftarrow> condition (\<lambda>s. 0x10 < e)
       (do {
          when (e = 0x63) (throw (Inl 1));
          v \<leftarrow> liftE (DWr w b e k t);
          whileLoop (\<lambda>(b, e, k, t) s. 0x10 < e) (DW w) v
        })
       (return (b, e, k, t));
     liftE (do {
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
       guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width)
     });
     b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
     k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
     return (b, e, k, t)
   }"
  by (simp add: DEC_def DWr_def liftE_bind[symmetric] bind_assoc case_prod_unfold)

lemma dec_invlE:
  assumes "dec_invl obs cs os w s ix i' fu (b, e, k, t) u"
  obtains j bb n t1 where "dec_statelr cs obs j os b k w u" "la (7 + bb) k u" "dst_cap_'' u = dst_cap_'' s" "doe u = doe s"
    "pool_of s (unat t) = Some (unat e, bb, n, t1)" "bb \<le> unat k"
    "unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb"
    "16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
  using assms unfolding dec_invl_def by auto

lemma dec_statel_k24: "dec_statelr cs obs j os b k w u \<Longrightarrow> unat k \<le> 24"
  by (simp add: dec_statelr_def dec_oklr_def)

lemma dec_invl_valid:
  assumes inv: "dec_invl obs cs os w s ix i' fu (b, e, k, t) u"
  shows "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t)"
proof -
  obtain j bb n t1 where st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u" and cap: "dst_cap_'' u = dst_cap_'' s"
    and de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)" and bk: "bb \<le> unat k"
    and lf': "unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb"
    and nd: "16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
    by (rule dec_invlE[OF inv])
  have "pool_of u (unat t) = Some (unat e, bb, n, t1)"
    using ps pool_of_doe[OF de] by simp
  then show ?thesis
    unfolding uint_nat[of t] by (rule pool_ofD(2))
qed

lemma dec_invl_99:
  assumes inv: "dec_invl obs cs os w s ix i' fu (b, e, k, t) u" and c: "0x10 < e"
  shows "e \<noteq> 0x63"
proof
  assume e: "e = 0x63"
  obtain j bb n t1 where st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u" and cap: "dst_cap_'' u = dst_cap_'' s"
    and de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)" and bk: "bb \<le> unat k"
    and lf': "unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb"
    and nd: "16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
    by (rule dec_invlE[OF inv])
  have c': "16 < unat e"
    using c by (simp add: word_less_nat_alt)
  have "unat e \<noteq> 99"
    using nd[rule_format, OF c'] by (rule conjunct1)
  then show False
    using e by simp
qed

text \<open>The \<open>DUMPBITS\<close> of an entry's \<open>b\<close>.\<close>

lemma dump_entry:
  assumes st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u"
    and p: "pool_of u (unat t) = Some (e, bb, n, t1)" and bk: "bb \<le> unat k"
  shows "uint (b_C (hp u t)) < ulg_width" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t)"
    "dec_statel cs obs (j + bb) os (shiftr b (unat (b_C (hp u t)))) (k - UCAST(8 \<rightarrow> 32) (b_C (hp u t))) w u"
proof -
  have ut: "uint t = int (unat t)"
    by (rule uint_nat)
  have hb: "unat (b_C (hp u t)) = bb"
    unfolding ut using pool_ofD(4)[OF p] .
  show "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t)"
    unfolding ut by (rule pool_ofD(2)[OF p])
  show "uint (b_C (hp u t)) < ulg_width"
    unfolding uint_nat[of "b_C (hp u t)"] using hb bk dec_statel_k24[OF st] by simp
  have le: "UCAST(8 \<rightarrow> 32) (b_C (hp u t)) \<le> k"
    using hb bk by (simp add: word_le_nat_alt unat_ucast8)
  have "dec_statel cs obs (j + unat (UCAST(8 \<rightarrow> 32) (b_C (hp u t)))) os
      (b >> unat (UCAST(8 \<rightarrow> 32) (b_C (hp u t)))) (k - UCAST(8 \<rightarrow> 32) (b_C (hp u t))) w u"
    using DUMPBITS_statelr[OF st le] la_dump[OF lst le] hb by (simp add: dec_statel_r unat_ucast8)
  then show "dec_statel cs obs (j + bb) os (shiftr b (unat (b_C (hp u t)))) (k - UCAST(8 \<rightarrow> 32) (b_C (hp u t))) w u"
    by (simp only: unat_ucast8 hb)
qed

lemma DWr_step:
  assumes inv: "dec_invl obs cs os w s ix i' fu (b, e, k, t) u" and c: "0x10 < e"
  shows "DWr w b e k t \<bullet> u \<lbrace>\<lambda>r u'. \<exists>v fu'. r = Result v \<and> fu = Suc fu' \<and> dec_invl obs cs os w s ix i' fu' v u'\<rbrace>"
proof -
  obtain j bb n t1 where st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u" and cap: "dst_cap_'' u = dst_cap_'' s"
    and de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)" and bk: "bb \<le> unat k"
    and lf': "unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb"
    and nd: "16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
    by (rule dec_invlE[OF inv])
  have c': "16 < unat e"
    using c by (simp add: word_less_nat_alt)
  have e32: "unat e \<le> 32" and wk: "walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
    using nd[rule_format, OF c'] by simp_all
  have pu: "pool_of u = pool_of s"
    by (rule pool_of_doe[OF de])
  have pu0: "pool_of u (unat t) = Some (unat e, bb, n, t1)"
    using ps pu by simp
  note D = dump_entry[OF st lst pu0 bk]
  have eu: "unat (e - 0x10) = unat e - 16"
    by (rule unat_sub16[OF c'])
  have el: "e - 0x10 \<le> 16"
    using eu e32 by (simp add: word_le_nat_alt)
  show ?thesis
    unfolding DWr_def
    apply runs_to_vcg
    subgoal by (rule D(1))
    apply (rule runs_to_weaken[OF NB_full[OF D(3)[unfolded dec_statel_r, THEN conjunct1]
          D(3)[unfolded dec_statel_r, THEN conjunct2] el]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: case_exception_or_result_Result prod.case)
    subgoal premises p for r u2 b2 k2
    proof -
      have st2: "dec_statelr cs obs (j + bb) os b2 k2 w u2" and ek: "e - 0x10 \<le> k2"
        and cap2: "dst_cap_'' u2 = dst_cap_'' u" and de2: "doe u2 = doe u"
        and la2: "la (max 7 (unat (e - 0x10) - 1)) k2 u2"
        using p by simp_all
      have pu2: "pool_of u2 = pool_of s"
        using pool_of_doe[OF de2] pu by simp
      have pu20: "pool_of u2 (unat t) = Some (unat e, bb, n, t1)"
        using ps pu2 by simp
      have ht2: "unat ((t_C (hp u2 t))) = t1"
        unfolding uint_nat[of t] unat_ucast16 by (rule pool_ofD(6)[OF pu20])
      have ok2: "dec_oklr cs (j + bb) b2 k2 u2"
        using st2 by (simp add: dec_statelr_def)
      have Lk: "unat e - 16 \<le> unat k2"
        using ek eu by (simp add: word_le_nat_alt)
      obtain f0 I e1 b1 n1 t2 where f: "fu = Suc f0"
        and I: "(t_C (hp u2 t)) + (u32_of_ulg b2 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e - 16])) = of_nat I"
        and Iu: "uint (of_nat I :: 32 word) = int I" and In: "unat (of_nat I :: 32 word) = I"
        and pI: "pool_of s I = Some (e1, b1, n1, t2)" and b1: "b1 \<le> unat e - 16" and b18: "unat e - 16 \<le> b1 + 8"
        and lf: "e1 \<le> 16 \<Longrightarrow> ix = I \<and> i' = j + bb + b1"
        and nd1: "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk f0 (pool_of s) t2 (e1 - 16) (pbit cs) (j + bb + b1) = Some (ix, i')"
        by (rule lookupl[OF ok2 pu2 Lk wk ht2]) blast
      have pI2: "pool_of u2 I = Some (e1, b1, n1, t2)"
        using pI pu2 by simp
      have vI: "IS_VALID(huft_C) u2 (huft_pool_'' u2 +\<^sub>p int I)"
        by (rule pool_ofD(2)[OF pI2])
      have eI: "unat (UCAST(8 \<rightarrow> 32) (e_C (hp u2 (of_nat I)))) = e1"
        using pool_ofD(3)[OF pI2] Iu by (simp add: unat_ucast8)
      have vt: "IS_VALID(huft_C) u2 (huft_pool_'' u2 +\<^sub>p uint t)"
        unfolding uint_nat[of t] by (rule pool_ofD(2)[OF pu20])
      have laI: "la (7 + b1) k2 u2"
        using la_mono[OF la2] eu b18 by simp
      have inv2: "dec_invl obs cs os w s ix i' f0 (b2, UCAST(8 \<rightarrow> 32) (e_C (hp u2 (of_nat I))), k2, of_nat I) u2"
        unfolding dec_invl_def
        using st2 laI cap2 cap de2 de pI In eI b1 Lk lf nd1 by auto
      show ?thesis
        apply runs_to_vcg
        subgoal using el by (simp add: word_less_nat_alt word_le_nat_alt)
        subgoal by (rule vt)
        apply (simp_all only: eu I)
        subgoal using vI Iu by simp
        subgoal by (intro exI[of _ f0] conjI f inv2)
        done
    qed
    done
qed

lemma leaf_facts:
  assumes inv: "dec_invl obs cs os w s ix i' fu (b, e, k, t) u" and lf: "\<not> 0x10 < e"
  shows "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t) \<and> uint (b_C (hp u t)) < ulg_width \<and> unat t = ix \<and>
    (\<exists>bb n tt. pool_of s ix = Some (unat e, bb, n, tt)) \<and>
    dec_statel cs obs i' os (shiftr b (unat (b_C (hp u t)))) (k - UCAST(8 \<rightarrow> 32) (b_C (hp u t))) w u \<and>
    dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s"
proof -
  obtain j bb n t1 where st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u" and cap: "dst_cap_'' u = dst_cap_'' s"
    and de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)" and bk: "bb \<le> unat k"
    and lf': "unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb"
    and nd: "16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
    by (rule dec_invlE[OF inv])
  have e16: "unat e \<le> 16"
    using lf by (simp add: word_less_nat_alt)
  have pu0: "pool_of u (unat t) = Some (unat e, bb, n, t1)"
    using ps pool_of_doe[OF de] by simp
  note D = dump_entry[OF st lst pu0 bk]
  show ?thesis
    using D lf'[rule_format, OF e16] ps cap de by auto
qed

lemma DW_step:
  assumes inv: "dec_invl obs cs os w s ix i' fu v u" and c: "case v of (b, e, k, t) \<Rightarrow> 0x10 < e"
  shows "DW w v \<bullet> u \<lbrace>\<lambda>r u'. \<exists>fu'. (\<exists>v'. r = Result v' \<and> dec_invl obs cs os w s ix i' fu' v' u') \<and> fu' < fu\<rbrace>"
proof -
  obtain b e k t where v: "v = (b, e, k, t)"
    by (cases v) auto
  have inv': "dec_invl obs cs os w s ix i' fu (b, e, k, t) u" and c': "0x10 < e"
    using inv c v by simp_all
  show ?thesis
    unfolding v DW_eq
    apply runs_to_vcg
    subgoal using dec_invl_99[OF inv' c'] by simp
    subgoal by (rule dec_invl_valid[OF inv'])
    apply (rule runs_to_weaken[OF DWr_step[OF inv' c']])
    apply (elim exE conjE)
    apply hypsubst
    apply simp
    apply blast
    done
qed

theorem DEC_walk:
  assumes st: "dec_statel cs obs i os b k w s" and bl: "0 \<le> bl" "bl \<le> 16"
    and wk: "walk f (pool_of s) (unat tz0) (nat bl) (pbit cs) i = Some (ix, i')"
  shows "DEC tz0 bl w b k \<bullet> s \<lbrace>\<lambda>r u. \<exists>b' e' k' t' bb n tt. r = Result (b', e', k', t') \<and> unat t' = ix \<and>
    pool_of s ix = Some (unat e', bb, n, tt) \<and> dec_statel cs obs i' os b' k' w u \<and>
    dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
proof -
  have lw: "unat (word_of_int bl :: 32 word) = nat bl"
    using bl by (intro unat_word_of_int_small) simp_all
  have wl: "word_of_int bl \<le> (16 :: 32 word)"
    using lw bl by (simp add: word_le_nat_alt)
  text \<open>The final \<open>DUMPBITS\<close> at a leaf.\<close>
  have tail: "do {
       liftE (do {
         guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
         guard (\<lambda>s. uint (b_C (hp s t)) < ulg_width)
       });
       b \<leftarrow> gets (\<lambda>s. shiftr b (unat (b_C (hp s t))));
       k \<leftarrow> gets (\<lambda>s. k - UCAST(8 \<rightarrow> 32) (b_C (hp s t)));
       return (b, e, k, t)
     } \<bullet> u \<lbrace>\<lambda>r u. \<exists>b' e' k' t' bb n tt. r = Result (b', e', k', t') \<and> unat t' = ix \<and>
       pool_of s ix = Some (unat e', bb, n, tt) \<and> dec_statel cs obs i' os b' k' w u \<and>
       dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
    if inv: "dec_invl obs cs os w s ix i' fu (b, e, k, t) u" and lf: "\<not> 0x10 < e" for fu b e k t u
  proof -
    obtain j bb n t1 where st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u" and cap: "dst_cap_'' u = dst_cap_'' s"
      and de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)" and bk: "bb \<le> unat k"
      and lf': "unat e \<le> 16 \<longrightarrow> ix = unat t \<and> i' = j + bb"
      and nd: "16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
          walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb) = Some (ix, i')"
      by (rule dec_invlE[OF inv])
    have e16: "unat e \<le> 16"
      using lf by (simp add: word_less_nat_alt)
    have pu0: "pool_of u (unat t) = Some (unat e, bb, n, t1)"
      using ps pool_of_doe[OF de] by simp
    note D = dump_entry[OF st lst pu0 bk]
    show ?thesis
      apply runs_to_vcg
      subgoal by (rule D(2))
      subgoal by (rule D(1))
      apply (insert D(3) lf'[rule_format, OF e16] ps cap de)
      apply auto
      done
  qed
  show ?thesis
    unfolding DEC_alt
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF NB_full[OF st[unfolded dec_statel_r, THEN conjunct1]
          st[unfolded dec_statel_r, THEN conjunct2] wl]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
    subgoal premises p for r u1 b1 k1
    proof -
      have st1: "dec_statelr cs obs i os b1 k1 w u1" and bk1: "nat bl \<le> unat k1"
        and cap1: "dst_cap_'' u1 = dst_cap_'' s" and de1: "doe u1 = doe s"
        and la1: "la (max 7 (nat bl - 1)) k1 u1"
        using p lw by (simp_all add: word_le_nat_alt)
      have pu1: "pool_of u1 = pool_of s"
        by (rule pool_of_doe[OF de1])
      have ok1: "dec_oklr cs i b1 k1 u1"
        using st1 by (simp add: dec_statelr_def)
      obtain f0 I e1 b0 n1 t2 where f: "f = Suc f0"
        and I: "tz0 + (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])) = of_nat I"
        and Iu: "uint (of_nat I :: 32 word) = int I" and In: "unat (of_nat I :: 32 word) = I"
        and pI: "pool_of s I = Some (e1, b0, n1, t2)" and b0: "b0 \<le> nat bl" and b08: "nat bl \<le> b0 + 8"
        and lf: "e1 \<le> 16 \<Longrightarrow> ix = I \<and> i' = i + b0"
        and nd1: "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk f0 (pool_of s) t2 (e1 - 16) (pbit cs) (i + b0) = Some (ix, i')"
        by (rule lookupl[OF ok1 pu1 bk1 wk refl]) blast
      have pI1: "pool_of u1 I = Some (e1, b0, n1, t2)"
        using pI pu1 by simp
      have vI: "IS_VALID(huft_C) u1 (huft_pool_'' u1 +\<^sub>p int I)"
        by (rule pool_ofD(2)[OF pI1])
      have eI: "unat (UCAST(8 \<rightarrow> 32) (e_C (hp u1 (of_nat I)))) = e1"
        using pool_ofD(3)[OF pI1] Iu by (simp add: unat_ucast8)
      have laI: "la (7 + b0) k1 u1"
        using la_mono[OF la1] b08 by simp
      have inv1: "dec_invl obs cs os w s ix i' f0 (b1, UCAST(8 \<rightarrow> 32) (e_C (hp u1 (of_nat I))), k1, of_nat I) u1"
        unfolding dec_invl_def
        using st1 laI cap1 de1 pI In eI b0 bk1 lf nd1 by auto
      show ?thesis
        apply (simp only: I Iu)
        apply runs_to_vcg
        subgoal using vI Iu by simp
        subgoal using dec_invl_99[OF inv1] Iu by simp
        defer
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q using leaf_facts[OF inv1 q] by simp
        subgoal premises q
          apply (rule runs_to_weaken[OF DWr_step[OF inv1 q(1)]])
          apply (elim exE conjE)
          apply hypsubst
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms case_exception_or_result_Result)
          subgoal premises q0 for r t v fu'
            apply (rule runs_to_whileLoop'[where I = "\<lambda>fu r u. \<exists>v. r = Result v \<and> dec_invl obs cs os w s ix i' fu v u"
                  and R = "measure id" and x = fu'])
            subgoal premises b for r0 s0 x0
            proof -
              have iv: "dec_invl obs cs os w s ix i' x0 r0 s0"
                using b(1) by simp
              have c: "case r0 of (b, e, k, t) \<Rightarrow> 0x10 < e"
                using b(2) by (simp split: prod.splits)
              show ?thesis
                by (rule runs_to_weaken[OF DW_step[OF iv c]]) auto
            qed
            subgoal premises b for x0 r0 s0
            proof -
              obtain bq eq kq tq where r0: "r0 = (bq, eq, kq, tq)"
                by (cases r0) auto
              have iv: "dec_invl obs cs os w s ix i' x0 (bq, eq, kq, tq) s0"
                using b(1) r0 by simp
              have lf: "\<not> 0x10 < eq"
                using b(2) r0 by simp
              show ?thesis
                unfolding r0 using tail[OF iv lf] by simp
            qed
            subgoal by simp
            subgoal by simp
            subgoal using q0 by simp
            done
          done
        done
    qed
    done
qed

end

end
