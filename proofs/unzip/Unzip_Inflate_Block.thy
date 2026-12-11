theory Unzip_Inflate_Block
  imports Unzip_Inflate_Dynamic
begin

section \<open>One block\<close>

lemma lz_decode_lits: "lz_decode (map Lit xs) os = Some (os @ xs)"
  by (induction xs arbitrary: os) simp_all

context gzip_all_global_addresses
begin

lemma doe_sel:
  assumes "doe t = doe y"
  shows "dst_cap_'' t = dst_cap_'' y" "pool_valid t = pool_valid y" "heap_w32 t = heap_w32 y"
    "huft_used_'' t = huft_used_'' y" "dst_'' t = dst_'' y"
proof -
  have "dst_cap_'' (doe t) = dst_cap_'' (doe y)" "huft_pool_'' (doe t) = huft_pool_'' (doe y)"
    "\<And>p. IS_VALID(huft_C) (doe t) p = IS_VALID(huft_C) (doe y) p"
    "heap_w32 (doe t) = heap_w32 (doe y)" "huft_used_'' (doe t) = huft_used_'' (doe y)"
    "dst_'' (doe t) = dst_'' (doe y)"
    using assms by simp_all
  then have h: "dst_cap_'' t = dst_cap_'' y" "huft_pool_'' t = huft_pool_'' y"
    "\<And>p. IS_VALID(huft_C) t p = IS_VALID(huft_C) y p" "heap_w32 t = heap_w32 y"
    "huft_used_'' t = huft_used_'' y" "dst_'' t = dst_'' y"
    by (simp_all add: doe_def dec_erase_def out_erase_def)
  then show "dst_cap_'' t = dst_cap_'' y" "heap_w32 t = heap_w32 y" "huft_used_'' t = huft_used_'' y"
    "dst_'' t = dst_'' y"
    by simp_all
  show "pool_valid t = pool_valid y"
    using h by (simp add: pool_valid_def)
qed

lemma dec_state_e: "dec_state cs obs i os (heap_w32_update f y) = dec_state cs obs i os y"
  by (simp add: dec_state_def dec_ok_def la_def out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def
      src_ok_def bytes_at_def inb_ok_def inb_hist_def eof_ok_def)

lemma doe_e_eq:
  assumes "doe t = heap_w32_update (\<lambda>h. h(p := v)) (doe s)"
  shows "heap_w32 t p = v"
  using arg_cong[OF assms, of "\<lambda>y. heap_w32 y p"] by (simp add: doe_def dec_erase_def out_erase_def)

lemma doe_e: "doe (heap_w32_update f y) = heap_w32_update f (doe y)"
  by (simp add: doe_def dec_erase_def out_erase_def)

lemma NBU1_eq:
  "whileLoop (\<lambda>(b, k) s. k = 0)
     (\<lambda>(b, k). do {
        b \<leftarrow> condition (\<lambda>s. inptr_'' s < insize_'' s)
              (do {
                 guard (\<lambda>s. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (inptr_'' s)));
                 b \<leftarrow> gets (\<lambda>s. b || UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (inbuf_'' s +\<^sub>p uint (inptr_'' s))));
                 modify (inptr_''_update (\<lambda>a. a + 1));
                 return b
               })
              (do {
                 modify (outcnt_''_update (\<lambda>old. w));
                 r \<leftarrow> fill_inbuf' 0;
                 return (b || UCAST(8 \<rightarrow> addr_bitsize) (SCAST(32 signed \<rightarrow> 8) (word_of_int r)))
               });
        return (b, 8)
      }) = NBU 1 w"
  unfolding NBU_def[abs_def]
  apply (rule whileLoop_cong)
  subgoal by (auto simp: word_less_1)
  subgoal for r s by (cases r) simp
  done

definition blk_dispatch :: "32 word \<Rightarrow> (int, lifted_globals) res_monad" where
  "blk_dispatch t = condition (\<lambda>s. t = 2)
     inflate_dynamic'
     (condition (\<lambda>s. t = 0)
        inflate_stored'
        (condition (\<lambda>s. t = 1)
           inflate_fixed'
           (return 2)))"

lemma inflate_block_eq:
  "inflate_block' ep = do {
     b \<leftarrow> gets bb_'';
     k \<leftarrow> gets bk_'';
     w \<leftarrow> gets outcnt_'';
     (b, k) \<leftarrow> NBU 1 w (b, k);
     guard (\<lambda>s. IS_VALID(32 word) s (mptr ep));
     modify (heap_w32_update (\<lambda>h. h(mptr ep := UCAST(32 signed \<rightarrow> 32) (UCAST(addr_bitsize \<rightarrow> 32 signed) b && 1))));
     (b, k) \<leftarrow> NBU 2 w (shiftr b 1, k - 1);
     t \<leftarrow> return (u32_of_ulg b && 3);
     modify (bb_''_update (\<lambda>old. shiftr b 2));
     modify (bk_''_update (\<lambda>old. k - 2));
     blk_dispatch t
   }"
  unfolding inflate_block'_def blk_dispatch_def
  apply (simp only: NBU1_eq NBU_def[symmetric])
  done

lemma ble_e: "ble (heap_w32_update f y) = ble y"
  by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)

subsection \<open>\<open>inflate_block\<close>\<close>

subsection \<open>\<open>inflate_block\<close>\<close>


lemma ctabs_ok_doe:
  assumes "doe t = doe y"
  shows "ctabs_ok t = ctabs_ok y"
proof -
  have "heap_w16 (doe t) = heap_w16 (doe y)" "IS_VALID(16 word) (doe t) = IS_VALID(16 word) (doe y)"
    using assms by simp_all
  then have "heap_w16 t = heap_w16 y" "IS_VALID(16 word) t = IS_VALID(16 word) y"
    by (simp_all add: doe_def dec_erase_def out_erase_def)
  then show ?thesis
    by (rule ctabs_ok_cong)
qed

text \<open>
  \<open>gfr s t\<close>: \<open>t\<close> agrees with \<open>s\<close> on everything but the decoder, output and table state: the
  pointers, the memory layout and the constant tables (the global frame of a block).
\<close>

definition gfr :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "gfr s t \<longleftrightarrow> ble t = ble s"

lemma gfr_refl [simp]: "gfr s s"
  by (simp add: gfr_def)

lemma gfr_trans: "gfr s t \<Longrightarrow> gfr t u \<Longrightarrow> gfr s u"
  by (simp add: gfr_def)

lemma gfr_doe:
  assumes "doe t = doe u" "doe u = heap_w32_update f (doe s)"
  shows "gfr s t"
proof -
  have "ble t = ble u"
    using assms(1) by (simp add: ble_def)
  moreover have "ble u = ble s"
    using assms(2) by (simp add: ble_def hbe_def)
  ultimately show ?thesis
    by (simp add: gfr_def)
qed

lemma gfr_ble:
  assumes "ble t = ble u" "doe u = heap_w32_update f (doe s)"
  shows "gfr s t"
proof -
  have "ble u = ble s"
    using assms(2) by (simp add: ble_def hbe_def)
  then show ?thesis
    using assms(1) by (simp add: gfr_def)
qed

lemma gfr_sel:
  assumes "gfr s t"
  shows "hdr_'' t = hdr_'' s" "inbuf_'' t = inbuf_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s" "huft_pool_'' t = huft_pool_'' s"
    "heap_typing t = heap_typing s" "heap_w16 t = heap_w16 s" "IS_VALID(8 word) t = IS_VALID(8 word) s"
    "IS_VALID(16 word) t = IS_VALID(16 word) s" "IS_VALID(huft_C) t = IS_VALID(huft_C) s"
proof -
  have e: "ble t = ble s"
    using assms by (simp add: gfr_def)
  show "hdr_'' t = hdr_'' s"
    using arg_cong[OF e, of hdr_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "inbuf_'' t = inbuf_'' s"
    using arg_cong[OF e, of inbuf_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "src_'' t = src_'' s"
    using arg_cong[OF e, of src_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "src_len_'' t = src_len_'' s"
    using arg_cong[OF e, of src_len_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "window_'' t = window_'' s"
    using arg_cong[OF e, of window_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "dst_'' t = dst_'' s"
    using arg_cong[OF e, of dst_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "dst_cap_'' t = dst_cap_'' s"
    using arg_cong[OF e, of dst_cap_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "huft_pool_'' t = huft_pool_'' s"
    using arg_cong[OF e, of huft_pool_''] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "heap_typing t = heap_typing s"
    using arg_cong[OF e, of heap_typing] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "heap_w16 t = heap_w16 s"
    using arg_cong[OF e, of heap_w16] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "IS_VALID(8 word) t = IS_VALID(8 word) s"
    using arg_cong[OF e, of "\<lambda>s. IS_VALID(8 word) s"] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "IS_VALID(16 word) t = IS_VALID(16 word) s"
    using arg_cong[OF e, of "\<lambda>s. IS_VALID(16 word) s"] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
  show "IS_VALID(huft_C) t = IS_VALID(huft_C) s"
    using arg_cong[OF e, of "\<lambda>s. IS_VALID(huft_C) s"] by (simp add: ble_def hbe_def doe_def dec_erase_def out_erase_def)
qed

lemma gfr_pool: "gfr s t \<Longrightarrow> pool_valid t = pool_valid s"
  using gfr_sel(8,13)[of s t] by (simp add: pool_valid_def)

lemma gfr_ctabs: "gfr s t \<Longrightarrow> ctabs_ok t = ctabs_ok s"
  using gfr_sel(10,12)[of s t] ctabs_ok_cong by blast

lemma gfr_upd [simp]:
  "gfr s (outcnt_''_update f1 t) = gfr s t" "gfr s (bk_''_update f2 t) = gfr s t" "gfr s (bb_''_update f3 t) = gfr s t"
  "gfr s (inptr_''_update f4 t) = gfr s t" "gfr s (insize_''_update f5 t) = gfr s t"
  "gfr s (src_pos_''_update f6 t) = gfr s t" "gfr s (src_eof_''_update f7 t) = gfr s t"
  "gfr s (fresh_''_update f8 t) = gfr s t" "gfr s (huft_used_''_update f9 t) = gfr s t"
  "gfr s (heap_w8_update f10 t) = gfr s t" "gfr s (crc_''_update f11 t) = gfr s t"
  "gfr s (gz_dst_len_''_update f12 t) = gfr s t" "gfr s (bytes_out_''_update f13 t) = gfr s t"
  "gfr s (heap_w32_update f14 t) = gfr s t"
  by (simp_all add: gfr_def ble_def hbe_def doe_def dec_erase_def out_erase_def)

lemma gfr_updl [simp]:
  "gfr (outcnt_''_update f1 t) s = gfr t s" "gfr (bk_''_update f2 t) s = gfr t s" "gfr (bb_''_update f3 t) s = gfr t s"
  "gfr (inptr_''_update f4 t) s = gfr t s" "gfr (insize_''_update f5 t) s = gfr t s"
  "gfr (src_pos_''_update f6 t) s = gfr t s" "gfr (src_eof_''_update f7 t) s = gfr t s"
  "gfr (fresh_''_update f8 t) s = gfr t s" "gfr (huft_used_''_update f9 t) s = gfr t s"
  "gfr (heap_w8_update f10 t) s = gfr t s" "gfr (crc_''_update f11 t) s = gfr t s"
  "gfr (gz_dst_len_''_update f12 t) s = gfr t s" "gfr (bytes_out_''_update f13 t) s = gfr t s"
  "gfr (heap_w32_update f14 t) s = gfr t s"
  by (simp_all add: gfr_def ble_def hbe_def doe_def dec_erase_def out_erase_def)

lemma gfr_sym: "gfr s t \<Longrightarrow> gfr t s"
  by (simp add: gfr_def)

lemma gfr_out: "out_erase t = out_erase u \<Longrightarrow> gfr u t"
proof -
  assume "out_erase t = out_erase u"
  then have "doe t = doe u"
    by (simp add: doe_def doe_comm)
  then show "gfr u t"
    by (simp add: gfr_def ble_def)
qed

lemma gfr_dec: "dec_erase (oerase t) = dec_erase (oerase u) \<Longrightarrow> gfr u t"
proof -
  assume "dec_erase (oerase t) = dec_erase (oerase u)"
  then have "doe t = doe u"
    by (rule doe_oerase)
  then show "gfr u t"
    by (simp add: gfr_def ble_def)
qed

theorem inflate_block'_correct:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s"
    and g1: "get_bits (bytes_bits cs) i 1 = Some (fin, i1)" and g2: "get_bits (bytes_bits cs) i1 2 = Some (ty, i2)"
    and dec: "(if ty = 0 then inflate_stored (bytes_bits cs) i2
       else if ty = 1 then inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i2
       else if ty = 2 then inflate_dynamic (bytes_bits cs) i2 else None) = Some (ts, i3)"
    and lz: "lz_decode ts os = Some os2" and room: "length obs + length os2 \<le> out_lim"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and eb: "i3 + 24 \<le> 8 * length cs" and ve: "IS_VALID(32 word) s (mptr ep)"
  shows "inflate_block' ep \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<and> dec_state cs obs i3 os2 t \<and>
    ((heap_w32 t (mptr ep) = 0) \<longleftrightarrow> fin = 0) \<and> dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> dst_'' t = dst_'' s \<and>
    ctabs_ok t \<and> gfr s t)\<rbrace>"
proof -
  define w where "w = outcnt_'' s"
  have st0: "dec_statel cs obs i os (bb_'' s) (bk_'' s) w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    using st by (simp_all add: dec_state_statel w_def)
  have W1: "unat (1 :: 32 word) \<le> 16" and M1: "(1 :: 32 word) = mask (unat (1 :: 32 word))"
    and W2: "unat (2 :: 32 word) \<le> 16" and M3: "(3 :: 32 word) = mask (unat (2 :: 32 word))"
    by (simp_all add: mask_def)
  have g1': "get_bits (bytes_bits cs) i (unat (1 :: 32 word)) = Some (fin, i1)"
    using g1 by simp
  have g2': "get_bits (bytes_bits cs) i1 (unat (2 :: 32 word)) = Some (ty, i2)"
    using g2 by simp
  show ?thesis
    unfolding inflate_block_eq
    apply runs_to_vcg
    apply (fold w_def)
    apply (rule runs_to_weaken[OF NBU_field[OF st0 oc W1 M1 g1']])
    subgoal premises p for r u1
    proof -
      obtain b1 k1 where r: "r = Result (b1, k1)" and mv1: "u32_of_ulg b1 AND 1 = (of_nat fin :: 32 word)" and f2: "fin < 2"
        and st1: "dec_statel cs obs i1 os (b1 >> 1) (k1 - 1) w u1" and o1: "outcnt_'' u1 = w \<or> src_eof_'' u1 \<noteq> 0 \<and> outcnt_'' u1 = 0"
        and e1: "dec_erase (oerase u1) = dec_erase (oerase s)"
        using p by auto
      define e where "e = UCAST(addr_bitsize \<rightarrow> 32 signed) b1 AND 1"
      have ee: "(e = 0) \<longleftrightarrow> fin = 0"
      proof -
        have "unat (UCAST(addr_bitsize \<rightarrow> 32 signed) b1 AND mask 1) =
            unat (UCAST(addr_bitsize \<rightarrow> 32 signed) b1) mod 2 ^ 1"
          by (rule unat_and_mask_mod)
        then have "unat e = unat b1 mod 2"
          unfolding e_def by (simp add: mask_def unat_ucast mod_mod_cancel)
        moreover have "unat b1 mod 2 = fin"
        proof -
          have "unat (u32_of_ulg b1 AND mask 1 :: 32 word) = unat (u32_of_ulg b1 :: 32 word) mod 2 ^ 1"
            by (rule unat_and_mask_mod)
          then show ?thesis
            using mv1 f2 unat_u32_of_ulg_mod[of 1 b1] by (simp add: mask_def unat_of_nat_eq)
        qed
        ultimately show ?thesis
          by (metis unat_eq_zero)
      qed
      define u1' where "u1' = heap_w32_update (\<lambda>h. h(mptr ep := UCAST(32 signed \<rightarrow> 32) e)) u1"
      have hu1: "heap_typing u1 = heap_typing s"
        using arg_cong[OF e1, of heap_typing] by (simp add: dec_erase_def oerase_def)
      have st1': "dec_statel cs obs i1 os (b1 >> 1) (k1 - 1) w u1'" and o1': "outcnt_'' u1' = w \<or> src_eof_'' u1' \<noteq> 0 \<and> outcnt_'' u1' = 0"
        using st1 o1 by (simp_all add: u1'_def)
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal using ve hu1 by simp
        apply (fold e_def)
        apply (rule runs_to_weaken[OF NBU_field[OF st1' o1' W2 M3 g2', unfolded u1'_def]])
        subgoal premises p2 for r2 u2
        proof -
          obtain b2 k2 where r2: "r2 = Result (b2, k2)" and mv2: "u32_of_ulg b2 AND 3 = (of_nat ty :: 32 word)" and ty4: "ty < 4"
            and st2: "dec_statel cs obs i2 os (b2 >> 2) (k2 - 2) w u2" and o2: "outcnt_'' u2 = w \<or> src_eof_'' u2 \<noteq> 0 \<and> outcnt_'' u2 = 0"
            and e2: "dec_erase (oerase u2) = dec_erase (oerase u1')"
            using p2 unfolding u1'_def by auto
          define u where "u = bk_''_update (\<lambda>old. k2 - 2) (bb_''_update (\<lambda>old. b2 >> 2) u2)"
          have e20: "src_eof_'' u2 = 0"
          proof -
            have "i2 \<le> i3"
              using dec inflate_stored_pos inflate_codes_pos inflate_dynamic_pos by (fastforce split: if_splits)
            then show ?thesis
              using st2 eb by (intro dec_oklr_eof0[of cs i2 "b2 >> 2" "k2 - 2" u2]) (auto simp: dec_statel_def dec_okl_def)
          qed
          have o2': "outcnt_'' u2 = w"
            using o2 e20 by simp
          have e7: "u2\<lparr>outcnt_'' := w\<rparr> = u2"
            by (simp add: o2'[symmetric])
          have stu: "dec_state cs obs i2 os u"
            using statel_writeback[OF st2] unfolding u_def by (subst (asm) e7) simp
          have du0: "doe u = heap_w32_update (\<lambda>h. h(mptr ep := UCAST(32 signed \<rightarrow> 32) e)) (doe s)"
          proof -
            have "doe u = doe u2"
              by (simp add: u_def doe_def dec_erase_def out_erase_def)
            also have "\<dots> = doe u1'"
              by (rule doe_oerase[OF e2])
            also have "\<dots> = heap_w32_update (\<lambda>h. h(mptr ep := UCAST(32 signed \<rightarrow> 32) e)) (doe u1)"
              unfolding u1'_def by (rule doe_e)
            also have "\<dots> = heap_w32_update (\<lambda>h. h(mptr ep := UCAST(32 signed \<rightarrow> 32) e)) (doe s)"
              using doe_oerase[OF e1] by simp
            finally show ?thesis
              by simp
          qed
          have ue: "heap_w32 u (mptr ep) = UCAST(32 signed \<rightarrow> 32) e"
            by (rule doe_e_eq[OF du0])
          have du: "doe u = heap_w32_update (\<lambda>_. heap_w32 u) (doe s)"
            using arg_cong[OF du0, of "\<lambda>y. heap_w32_update (\<lambda>_. heap_w32 u) y"] by (simp add: doe_def dec_erase_def out_erase_def)
          have eu: "(heap_w32 u (mptr ep) = 0) \<longleftrightarrow> fin = 0"
            using ue ee by (simp add: ucast_eq_0)
          have hu: "heap_typing u = heap_typing s"
            using arg_cong[OF du0, of heap_typing] by (simp add: doe_def dec_erase_def out_erase_def)
          have veu: "IS_VALID(32 word) u (mptr ep)"
            using ve hu by simp
          have ctu: "ctabs_ok u"
          proof -
            have "heap_w16 (doe u) = heap_w16 (doe s)" "IS_VALID(16 word) (doe u) = IS_VALID(16 word) (doe s)"
              using du by simp_all
            then have "heap_w16 u = heap_w16 s" "IS_VALID(16 word) u = IS_VALID(16 word) s"
              by (simp_all add: doe_def dec_erase_def out_erase_def)
            then show ?thesis
              using ct ctabs_ok_cong by blast
          qed
          show ?thesis
            unfolding r2
            apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv2)
            apply runs_to_vcg
            apply (fold u_def)
            subgoal
            proof -
              have fr: "dst_cap_'' u = dst_cap_'' s" "pool_valid u = pool_valid s" "huft_used_'' u = huft_used_'' s"
                "dst_'' u = dst_'' s"
              proof -
                have "dst_cap_'' (doe u) = dst_cap_'' (doe s)" "huft_pool_'' (doe u) = huft_pool_'' (doe s)"
                  "\<And>p. IS_VALID(huft_C) (doe u) p = IS_VALID(huft_C) (doe s) p"
                  "huft_used_'' (doe u) = huft_used_'' (doe s)" "dst_'' (doe u) = dst_'' (doe s)"
                  using du by simp_all
                then have h: "dst_cap_'' u = dst_cap_'' s" "huft_pool_'' u = huft_pool_'' s"
                  "\<And>p. IS_VALID(huft_C) u p = IS_VALID(huft_C) s p" "huft_used_'' u = huft_used_'' s" "dst_'' u = dst_'' s"
                  by (simp_all add: doe_def dec_erase_def out_erase_def)
                then show "dst_cap_'' u = dst_cap_'' s" "huft_used_'' u = huft_used_'' s" "dst_'' u = dst_'' s"
                  by simp_all
                show "pool_valid u = pool_valid s"
                  using h by (simp add: pool_valid_def)
              qed
              have roomu: "length obs + length os2 \<le> out_lim"
                using room fr(1) by simp
              have usu: "unat (huft_used_'' u) = used"
                using us(1) fr(3) by simp
              have pvu: "pool_valid u"
                using pv fr(2) by simp
              have tyv: "(of_nat ty :: 32 word) = 2 \<longleftrightarrow> ty = 2" "(of_nat ty :: 32 word) = 0 \<longleftrightarrow> ty = 0"
                "(of_nat ty :: 32 word) = 1 \<longleftrightarrow> ty = 1"
              proof -
                have "unat (of_nat ty :: 32 word) = ty"
                  using ty4 by (simp add: unat_of_nat_eq)
                then show "(of_nat ty :: 32 word) = 2 \<longleftrightarrow> ty = 2" "(of_nat ty :: 32 word) = 0 \<longleftrightarrow> ty = 0"
                  "(of_nat ty :: 32 word) = 1 \<longleftrightarrow> ty = 1"
                  by (auto simp: word_unat_eq_iff)
              qed
              have fin_e: "(heap_w32 t (mptr ep) = 0) \<longleftrightarrow> fin = 0" if "heap_w32 t (mptr ep) = heap_w32 u (mptr ep)" for t
                using that eu by simp
              consider "ty = 0" | "ty = 1" | "ty = 2" | "ty = 3"
                using ty4 by arith
              then show ?thesis
              proof cases
                case 1
                have sp0: "inflate_stored (bytes_bits cs) i2 = Some (ts, i3)"
                  using dec 1 by simp
                obtain n xs where ts: "ts = map Lit xs"
                  using inflate_stored_SomeE[OF sp0] by metis
                have os2: "os2 = os @ xs"
                  using lz lz_decode_lits[of xs os] ts by simp
                have sp0': "inflate_stored (bytes_bits cs) i2 = Some (map Lit xs, i3)"
                  using sp0 ts by simp
                have room0: "length obs + length os + length xs \<le> out_lim"
                  using roomu os2 by simp
                note SC = inflate_stored'_correct[OF stu sp0' room0]
                show ?thesis
                  apply (simp add: blk_dispatch_def tyv 1)
                  apply (rule runs_to_weaken[OF SC])
                  subgoal premises w for ra t
                  proof -
                    have w1: "ra = Result 0" "dec_state cs obs i3 (os @ xs) t" "doe t = doe u"
                      using w by simp_all
                    show ?thesis
                      using w1 doe_sel[OF w1(3)] fin_e[of t] fr os2 pvu ctabs_ok_doe[OF w1(3)] ctu gfr_doe[OF w1(3) du0] by simp
                  qed
                  done
              next
                case 2
                have sp1: "inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i2 = Some (ts, i3)"
                  using dec 2 by simp
                note FC = inflate_fixed'_correct[OF stu sp1 lz roomu usu us(2) pvu ctu eb]
                show ?thesis
                  apply (simp add: blk_dispatch_def tyv 2)
                  apply (rule runs_to_weaken[OF FC])
                  subgoal premises w for ra t
                  proof -
                    have w1: "ra = Result 0" "dec_state cs obs i3 os2 t" "dst_cap_'' t = dst_cap_'' u" "pool_valid t"
                      "ble t = ble u" "heap_w32 t (mptr ep) = heap_w32 u (mptr ep)"
                      using w veu by simp_all
                    show ?thesis
                      using w1 ble_sel(3,4)[OF w1(5)] fin_e[of t] fr ctabs_ok_ble[OF w1(5)] ctu gfr_ble[OF w1(5) du0] by simp
                  qed
                  done
              next
                case 3
                have sp2: "inflate_dynamic (bytes_bits cs) i2 = Some (ts, i3)"
                  using dec 3 by simp
                note DC = inflate_dynamic'_correct[OF stu sp2 lz roomu usu us(2) pvu ctu eb]
                show ?thesis
                  apply (simp add: blk_dispatch_def tyv 3)
                  apply (rule runs_to_weaken[OF DC])
                  subgoal premises w for ra t
                  proof -
                    have w1: "ra = Result 0" "dec_state cs obs i3 os2 t" "dst_cap_'' t = dst_cap_'' u" "pool_valid t"
                      "ble t = ble u" "heap_w32 t (mptr ep) = heap_w32 u (mptr ep)"
                      using w veu by simp_all
                    show ?thesis
                      using w1 ble_sel(3,4)[OF w1(5)] fin_e[of t] fr ctabs_ok_ble[OF w1(5)] ctu gfr_ble[OF w1(5) du0] by simp
                  qed
                  done
              next
                case 4
                then show ?thesis
                  using dec by simp
              qed
            qed
            done
        qed
        done
    qed
    done
qed

end

end
