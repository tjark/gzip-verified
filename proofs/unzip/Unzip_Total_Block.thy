theory Unzip_Total_Block
  imports Unzip_Total_Dynamic
begin

section \<open>Blocks on any input\<close>

context gzip_all_global_addresses
begin

definition blk_decT :: "nat \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (token list \<times> nat) option" where
  "blk_decT ty bs i = (if ty = 0 then inflate_stored bs i
     else if ty = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs i
     else if ty = 2 then inflate_dynamic bs i else None)"

theorem inflate_block_total:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s" and i8: "i \<le> 8 * length cs"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and RL: "8 * length cs + 2 ^ 20 \<le> R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
    and ve: "IS_VALID(32 word) s (mptr ep)"
  defines "fin \<equiv> pbits cs i 1" and "ty \<equiv> pbits cs (i + 1) 2"
  shows "inflate_block' ep \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or> (\<exists>i3 os2 ts. dec_state cs obs i3 os2 t \<and> i < i3 \<and>
    (src_eof_'' t = 0 \<longrightarrow> lz_decode ts os = Some os2) \<and> length obs + length os2 + 258 * (R - i3) \<le> out_lim \<and>
    ((heap_w32 t (mptr ep) = 0) \<longleftrightarrow> fin = 0) \<and> dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> dst_'' t = dst_'' s \<and>
    ctabs_ok t \<and> gfr s t \<and>
    (i3 \<le> 8 * length cs \<longrightarrow> blk_decT ty (bytes_bits cs) (i + 3) = Some (ts, i3)))\<rbrace>"
proof -
  define i1 where "i1 = i + 1"
  define i2 where "i2 = i + 3"
  define w where "w = outcnt_'' s"
  have st0: "dec_statel cs obs i os (bb_'' s) (bk_'' s) w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    using st by (simp_all add: dec_state_statel w_def)
  have W1: "unat (1 :: 32 word) \<le> 16" and M1: "(1 :: 32 word) = mask (unat (1 :: 32 word))"
    and W2: "unat (2 :: 32 word) \<le> 16" and M3: "(3 :: 32 word) = mask (unat (2 :: 32 word))"
    by (simp_all add: mask_def)
  show ?thesis
    unfolding inflate_block_eq
    apply runs_to_vcg
    apply (fold w_def)
    apply (rule runs_to_weaken[OF NBU_fieldp[OF st0 oc W1 M1]])
    subgoal premises p for r u1
    proof -
      obtain b1 k1 where r: "r = Result (b1, k1)" and mv1': "u32_of_ulg b1 AND 1 = (of_nat (pbits cs i (unat (1 :: 32 word))) :: 32 word)"
        and f2': "pbits cs i (unat (1 :: 32 word)) < 2 ^ unat (1 :: 32 word)"
        and st1': "dec_statel cs obs (i + unat (1 :: 32 word)) os (b1 >> unat (1 :: 32 word)) (k1 - 1) w u1" and o1: "outcnt_'' u1 = w \<or> src_eof_'' u1 \<noteq> 0 \<and> outcnt_'' u1 = 0"
        and e1: "dec_erase (oerase u1) = dec_erase (oerase s)"
        using p by blast
      have u1w: "unat (1 :: 32 word) = 1"
        by simp
      have mv1: "u32_of_ulg b1 AND 1 = (of_nat fin :: 32 word)" and f2: "fin < 2"
        and st1: "dec_statel cs obs i1 os (b1 >> 1) (k1 - 1) w u1"
        using mv1' f2' st1' unfolding fin_def i1_def u1w by simp_all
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
        apply (rule runs_to_weaken[OF NBU_fieldp[OF st1' o1' W2 M3, unfolded u1'_def]])
        subgoal premises p2 for r2 u2
        proof -
          obtain b2 k2 where r2: "r2 = Result (b2, k2)"
            and mv2': "u32_of_ulg b2 AND 3 = (of_nat (pbits cs i1 (unat (2 :: 32 word))) :: 32 word)"
            and ty4': "pbits cs i1 (unat (2 :: 32 word)) < 2 ^ unat (2 :: 32 word)"
            and st2': "dec_statel cs obs (i1 + unat (2 :: 32 word)) os (b2 >> unat (2 :: 32 word)) (k2 - 2) w u2" and o2: "outcnt_'' u2 = w \<or> src_eof_'' u2 \<noteq> 0 \<and> outcnt_'' u2 = 0"
            and e2: "dec_erase (oerase u2) = dec_erase (oerase u1')"
            using p2 unfolding u1'_def by blast
          have u2w: "unat (2 :: 32 word) = 2" "i1 + 2 = i2" "pbits cs i1 2 = ty"
            unfolding i1_def i2_def ty_def by simp_all
          have mv2: "u32_of_ulg b2 AND 3 = (of_nat ty :: 32 word)" and ty4: "ty < 4"
            and st2: "dec_statel cs obs i2 os (b2 >> 2) (k2 - 2) w u2"
            using mv2' ty4' st2' unfolding u2w by simp_all
          define u where "u = bk_''_update (\<lambda>old. k2 - 2) (bb_''_update (\<lambda>old. b2 >> 2) u2)"
          obtain osr where stu: "dec_state cs obs i2 osr u" and osl: "length osr \<le> length os"
            and ose: "src_eof_'' u2 = 0 \<longrightarrow> osr = os"
            using statel_writeback_eof[OF st2 o2] unfolding u_def by blast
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
              have budu: "length obs + length osr + 258 * (R - i2) \<le> out_lim"
              proof -
                have "258 * (R - i2) \<le> 258 * (R - i)"
                  unfolding i2_def by simp
                then show ?thesis
                  unfolding fr(1) using bud osl by linarith
              qed
              have RL1: "8 * length cs < R"
                using RL by simp
              have i28: "i2 \<le> 8 * length cs + 8"
                using i8 unfolding i2_def by simp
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
                note SC = eofp_mono[OF eofp_inflate_stored stored_total[OF stu i28 RL budu]]
                show ?thesis
                  apply (simp add: blk_dispatch_def tyv 1)
                  apply (rule runs_to_weaken[OF SC])
                  subgoal premises w for ra t
                  proof (cases "ra = Result 0")
                    case False
                    then show ?thesis by simp
                  next
                    case True
                    obtain xs i' where w1: "dec_state cs obs i' (osr @ xs) t" "i2 < i'"
                      "length obs + length (osr @ xs) + 258 * (R - i') \<le> out_lim" "doe t = doe u"
                      "i' \<le> 8 * length cs \<longrightarrow> inflate_stored (bytes_bits cs) i2 = Some (map Lit xs, i')"
                      using w True by blast
                    have ii: "i < i'"
                      using w1(2) unfolding i2_def by simp
                    have mo: "src_eof_'' u \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0"
                      using w by blast
                    have osq: "osr = os" if "src_eof_'' t = 0"
                      using mo that ose by (auto simp: u_def)
                    have EX: "\<exists>i3 os2 ts. dec_state cs obs i3 os2 t \<and> i < i3 \<and> (src_eof_'' t = 0 \<longrightarrow> lz_decode ts os = Some os2) \<and>
                        length obs + length os2 + 258 * (R - i3) \<le> out_lim \<and> ((heap_w32 t (mptr ep) = 0) \<longleftrightarrow> fin = 0) \<and>
                        dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> dst_'' t = dst_'' s \<and> ctabs_ok t \<and> gfr s t \<and>
                        (i3 \<le> 8 * length cs \<longrightarrow> blk_decT 0 (bytes_bits cs) (i + 3) = Some (ts, i3))"
                      apply (rule exI[of _ i'], rule exI[of _ "osr @ xs"], rule exI[of _ "map Lit xs"])
                      using w1 ii doe_sel[OF w1(4)] fin_e[of t] fr pvu ctabs_ok_doe[OF w1(4)] ctu gfr_doe[OF w1(4) du0] lz_decode_lits[of xs os] osq 1
                      unfolding i2_def by (simp add: blk_decT_def)
                    show ?thesis
                      using EX by blast
                  qed
                  done
              next
                case 2
                note FC = eofp_mono[OF eofp_inflate_fixed inflate_fixed_total[OF stu usu us(2) pvu ctu RL1 budu]]
                show ?thesis
                  apply (simp add: blk_dispatch_def tyv 2)
                  apply (rule runs_to_weaken[OF FC])
                  subgoal premises w for ra t
                  proof (cases "ra = Result 0")
                    case False
                    then show ?thesis by simp
                  next
                    case True
                    obtain i' os' toks where w1: "dec_state cs obs i' os' t" "i2 < i'" "lz_decode toks osr = Some os'"
                      "length obs + length os' + 258 * (R - i') \<le> out_lim"
                      "i' \<le> 8 * length cs \<longrightarrow> inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i2 = Some (toks, i')"
                      "dst_cap_'' t = dst_cap_'' u" "pool_valid t" "ble t = ble u"
                      "heap_w32 t (mptr ep) = heap_w32 u (mptr ep)"
                      using w True veu by blast
                    have ii: "i < i'"
                      using w1(2) unfolding i2_def by simp
                    have mo: "src_eof_'' u \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0"
                      using w by blast
                    have osq: "osr = os" if "src_eof_'' t = 0"
                      using mo that ose by (auto simp: u_def)
                    have lzg: "src_eof_'' t = 0 \<longrightarrow> lz_decode toks os = Some os'"
                      using osq w1(3) by auto
                    have EX: "\<exists>i3 os2 ts. dec_state cs obs i3 os2 t \<and> i < i3 \<and> (src_eof_'' t = 0 \<longrightarrow> lz_decode ts os = Some os2) \<and>
                        length obs + length os2 + 258 * (R - i3) \<le> out_lim \<and> ((heap_w32 t (mptr ep) = 0) \<longleftrightarrow> fin = 0) \<and>
                        dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> dst_'' t = dst_'' s \<and> ctabs_ok t \<and> gfr s t \<and>
                        (i3 \<le> 8 * length cs \<longrightarrow> blk_decT (Suc 0) (bytes_bits cs) (i + 3) = Some (ts, i3))"
                      apply (rule exI[of _ i'], rule exI[of _ os'], rule exI[of _ toks])
                      using w1 ii ble_sel(3,4)[OF w1(8)] fin_e[OF w1(9)] fr ctabs_ok_ble[OF w1(8)] ctu gfr_ble[OF w1(8) du0] lzg 2
                      unfolding i2_def by (simp add: blk_decT_def)
                    show ?thesis
                      using EX by blast
                  qed
                  done
              next
                case 3
                note DC = eofp_mono[OF eofp_inflate_dynamic inflate_dynamic_total[OF stu usu us(2) pvu ctu RL1 budu]]
                show ?thesis
                  apply (simp add: blk_dispatch_def tyv 3)
                  apply (rule runs_to_weaken[OF DC])
                  subgoal premises w for ra t
                  proof (cases "ra = Result 0")
                    case False
                    then show ?thesis by simp
                  next
                    case True
                    obtain i' os' toks where w1: "dec_state cs obs i' os' t" "i2 < i'" "src_eof_'' t = 0 \<longrightarrow> lz_decode toks osr = Some os'"
                      "length obs + length os' + 258 * (R - i') \<le> out_lim"
                      "i' \<le> 8 * length cs \<longrightarrow> inflate_dynamic (bytes_bits cs) i2 = Some (toks, i')"
                      "dst_cap_'' t = dst_cap_'' u" "pool_valid t" "ble t = ble u"
                      "heap_w32 t (mptr ep) = heap_w32 u (mptr ep)"
                      using w True veu by blast
                    have ii: "i < i'"
                      using w1(2) unfolding i2_def by simp
                    have mo: "src_eof_'' u \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0"
                      using w by blast
                    have osq: "osr = os" if "src_eof_'' t = 0"
                      using mo that ose by (auto simp: u_def)
                    have lzg: "src_eof_'' t = 0 \<longrightarrow> lz_decode toks os = Some os'"
                      using osq w1(3) by auto
                    have EX: "\<exists>i3 os2 ts. dec_state cs obs i3 os2 t \<and> i < i3 \<and> (src_eof_'' t = 0 \<longrightarrow> lz_decode ts os = Some os2) \<and>
                        length obs + length os2 + 258 * (R - i3) \<le> out_lim \<and> ((heap_w32 t (mptr ep) = 0) \<longleftrightarrow> fin = 0) \<and>
                        dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> dst_'' t = dst_'' s \<and> ctabs_ok t \<and> gfr s t \<and>
                        (i3 \<le> 8 * length cs \<longrightarrow> blk_decT 2 (bytes_bits cs) (i + 3) = Some (ts, i3))"
                      apply (rule exI[of _ i'], rule exI[of _ os'], rule exI[of _ toks])
                      using w1 ii ble_sel(3,4)[OF w1(8)] fin_e[OF w1(9)] fr ctabs_ok_ble[OF w1(8)] ctu gfr_ble[OF w1(8) du0] lzg 3
                      unfolding i2_def by (simp add: blk_decT_def)
                    show ?thesis
                      using EX by blast
                  qed
                  done
              next
                case 4
                have t3: "(of_nat ty :: 32 word) \<noteq> 2" "(of_nat ty :: 32 word) \<noteq> 0" "(of_nat ty :: 32 word) \<noteq> 1"
                  using tyv 4 by simp_all
                show ?thesis
                  by (simp add: blk_dispatch_def t3)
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
