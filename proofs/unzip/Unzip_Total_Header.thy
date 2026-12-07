theory Unzip_Total_Header
  imports Unzip_Total_Top
begin

section \<open>\<open>get_method\<close> on any input\<close>

text \<open>The header bytes as \<open>get_byte\<close> reads them: zero past the end of the input.\<close>

definition pt :: "byte list \<Rightarrow> nat \<Rightarrow> byte list" where
  "pt cs q = map (pbyte8 cs) [0..<q]"

definition zstrP :: "byte list \<Rightarrow> nat \<Rightarrow> nat" where
  "zstrP cs p = Suc (LEAST j. p \<le> j \<and> pbyte8 cs j = 0)"

lemma pt_Suc: "pt cs (Suc q) = pt cs q @ [pbyte8 cs q]"
  by (simp add: pt_def)

lemma length_pt [simp]: "length (pt cs q) = q"
  by (simp add: pt_def)

lemma pt_take: "q \<le> length cs \<Longrightarrow> pt cs q = take q cs"
  by (rule nth_equalityI) (simp_all add: pt_def pbyte8_def)

lemma crc_step_snocP: "crc_step (crc_step 0 (pt cs q)) [pbyte8 cs q] = crc_step 0 (pt cs (Suc q))"
  by (simp add: crc_step_append pt_Suc)

context gzip_all_global_addresses
begin

theorem discard_countT:
  fixes n :: "addr_bitsize word" and fl :: "32 word"
  assumes rd: "rd_ok cs q s" and hd: "hdr_ok cs s" and n16: "unat n < 2 ^ 16"
    and cr: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' s = crc_step 0 (pt cs q)"
  shows "discard_input_bytes' n fl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rd_ok cs (q + unat n) t \<and> hdr_ok cs t \<and>
    hd_frame s t \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt cs (q + unat n))) \<and>
    (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s)\<rbrace>"
proof -
  define I where "I = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) (t :: lifted_globals).
    \<exists>m. r = Result m \<and> unat m \<le> unat n \<and> rd_ok cs (q + (unat n - unat m)) t \<and> hdr_ok cs t \<and> hd_frame s t \<and>
      (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt cs (q + (unat n - unat m)))) \<and>
      (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s))"
  have nm1: "m \<noteq> - 1" if "unat m \<le> unat n" for m :: "addr_bitsize word"
  proof
    assume "m = - 1"
    then have "unat m = 2 ^ LENGTH(addr_bitsize) - 1"
      by (simp add: unat_minus_one_word)
    moreover have "(2::nat) ^ 16 < 2 ^ LENGTH(addr_bitsize) - 1"
      using ulg_2p32 by simp
    ultimately show False
      using that n16 by simp
  qed
  show ?thesis
    unfolding discard_input_bytes'_def
    apply (simp only: runs_to_finally_iff)
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_whileLoop_exn[where I = I and R = "measure (\<lambda>(m, t). unat m)"])
    subgoal by simp
    subgoal unfolding I_def using rd hd cr by (intro exI[of _ n]) simp
    subgoal premises p for m t
      using p unfolding I_def by clarsimp
    subgoal for m t
      unfolding I_def by auto
    subgoal premises p for m t
    proof -
      obtain mm where mm: "m = mm" "unat mm \<le> unat n" and rdt: "rd_ok cs (q + (unat n - unat mm)) t"
        and hdt: "hdr_ok cs t" and frt: "hd_frame s t"
        and crt: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt cs (q + (unat n - unat mm)))"
        and crt0: "fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s"
        using p(2) unfolding I_def by auto
      have m0: "mm \<noteq> 0"
        using p(1) mm by simp
      have m1: "0 < unat mm"
        using m0 by (simp add: unat_gt_0)
      define k where "k = q + (unat n - unat mm)"
      have um: "unat (mm - 1) = unat mm - 1"
        using m1 by (simp add: unat_sub word_le_nat_alt unat_gt_0[symmetric])
      have k1: "q + (unat n - unat (mm - 1)) = Suc k"
        using um m1 mm(2) by (simp add: k_def)
      have nmm: "mm \<noteq> - 1"
        using nm1[OF mm(2)] .
      have cs1: "crc_step (crc_'' t) [pbyte8 cs k] = crc_step 0 (pt cs (Suc k))" if "fl && 2 \<noteq> 0"
        using crt that crc_step_snocP[of cs k] by (simp add: k_def)
      have i12: "in_buf p 13 (p +\<^sub>p 12)" for p :: "8 word ptr"
        by simp
      show ?thesis
        unfolding mm(1)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF get_byte'_hd[OF rdt[folded k_def] hdt frt]])
        apply clarsimp
        apply runs_to_vcg
        subgoal for ta
          using hdr_valid[of cs ta 12] by simp
        subgoal for ta
          apply (rule runs_to_weaken[OF updcrc_valid1])
          subgoal using hdr_valid[of cs ta 12] by simp
          apply clarsimp
          apply runs_to_vcg
          using nmm um m1 k1 cs1 i12 hdr_valid[of cs ta 12] mm(2)
          by (auto simp: I_def intro!: hd_frame_crc_upd hd_frame_write)
        using nmm um m1 k1 crt0 i12 hdr_valid mm(2)
        by (auto simp: I_def intro!: hd_frame_write)
    qed
    done
qed

theorem discard_zeroT:
  fixes fl :: "32 word"
  assumes rd: "rd_ok cs q s" and hd: "hdr_ok cs s"
    and cr: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' s = crc_step 0 (pt cs q)"
  shows "discard_input_bytes' (- 1) fl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rd_ok cs (zstrP cs q) t \<and> hdr_ok cs t \<and>
    hd_frame s t \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt cs (zstrP cs q))) \<and>
    (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s)\<rbrace>"
proof -
  define j0 where "j0 = (LEAST j. q \<le> j \<and> pbyte8 cs j = 0)"
  have ex: "q \<le> max q (length cs) \<and> pbyte8 cs (max q (length cs)) = 0"
    by (simp add: pbyte8_def)
  have j0: "q \<le> j0" "pbyte8 cs j0 = 0"
    using LeastI[of "\<lambda>j. q \<le> j \<and> pbyte8 cs j = 0", OF ex] unfolding j0_def by simp_all
  have j0m: "pbyte8 cs j \<noteq> 0" if "q \<le> j" "j < j0" for j
    using not_less_Least[of j "\<lambda>j. q \<le> j \<and> pbyte8 cs j = 0"] that unfolding j0_def by auto
  have zq: "zstrP cs q = Suc j0"
    by (simp add: zstrP_def j0_def)
  define G where "G = (\<lambda>p t. rd_ok cs p t \<and> hdr_ok cs t \<and> hd_frame s t \<and>
      (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt cs p)) \<and> (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s))"
  define I where "I = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) (t :: lifted_globals).
    (r = Result (- 1) \<and> (\<exists>p. q \<le> p \<and> p \<le> j0 \<and> G p t)) \<or> (r = Exn () \<and> G (Suc j0) t))"
  have m1: "(- 1 :: addr_bitsize word) \<noteq> 0"
    by simp
  show ?thesis
    unfolding discard_input_bytes'_def zq
    apply (simp only: runs_to_finally_iff)
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_whileLoop_exn[where I = I and R = "measure (\<lambda>(m, t). Suc (length cs) - rd_pos t)"])
    subgoal by simp
    subgoal unfolding I_def G_def using rd hd cr j0 by auto
    subgoal premises p for m t
      using p m1 unfolding I_def by clarsimp
    subgoal premises p for e t
      using p unfolding I_def G_def by (auto simp: Exn_def)
    subgoal premises p for m t
    proof -
      obtain k where mm: "m = - 1" and kq: "q \<le> k" "k \<le> j0" and rdt: "rd_ok cs k t"
        and hdt: "hdr_ok cs t" and frt: "hd_frame s t"
        and crt: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt cs k)"
        and crt0: "fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s"
        using p(2) unfolding I_def G_def by (auto simp: Exn_def)
      have kz: "k = j0" if "pbyte8 cs k = 0"
        using j0m[OF kq(1)] that kq(2) by (cases "k < j0") auto
      have knz: "Suc k \<le> j0" "k < length cs" if "pbyte8 cs k \<noteq> 0"
        using that kq(2) j0(2) by (cases "k = j0"; simp add: pbyte8_def split: if_splits)+
      have cs1: "crc_step (crc_'' t) [pbyte8 cs k] = crc_step 0 (pt cs (Suc k))" if "fl && 2 \<noteq> 0"
        using crt that crc_step_snocP[of cs k] by simp
      have i12: "in_buf p 13 (p +\<^sub>p 12)" for p :: "8 word ptr"
        by simp
      have pos0: "rd_pos t = k" if "pbyte8 cs k \<noteq> 0"
        using rd_pos_eq[OF rdt] knz(2)[OF that] by simp
      have pos1: "rd_pos u = Suc k" if "rd_ok cs (Suc k) u" "pbyte8 cs k \<noteq> 0" for u
        using rd_pos_eq[OF that(1)] knz(2)[OF that(2)] by simp
      have kq1: "q \<le> Suc k"
        using kq(1) by simp
      have hfw: "hd_frame s ((heap_w8_update (\<lambda>a. a(hdr_'' u +\<^sub>p 12 := x)) u)\<lparr>crc_'' := c\<rparr>)"
        "hd_frame s (heap_w8_update (\<lambda>a. a(hdr_'' u +\<^sub>p 12 := x)) u)" if "hd_frame s u" for u x c
        using hd_frame_crc_upd[OF hd_frame_write[OF that i12]] hd_frame_write[OF that i12] by simp_all
      have wit: "\<exists>p\<ge>q. p \<le> j0 \<and> rd_ok cs p ta \<and> crc_step 0 (pt cs (Suc k)) = crc_step 0 (pt cs p)"
        "\<exists>p\<ge>q. p \<le> j0 \<and> rd_ok cs p ta"
        if "rd_ok cs (Suc k) ta" "pbyte8 cs k \<noteq> 0" for ta
        using that knz(1)[OF that(2)] kq1 by blast+
      show ?thesis
        unfolding mm
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF get_byte'_hd[OF rdt hdt frt]])
        apply clarsimp
        apply runs_to_vcg
        subgoal for ta
          using hdr_valid[of cs ta 12] by simp
        subgoal for ta
          apply (rule runs_to_weaken[OF updcrc_valid1])
          subgoal using hdr_valid[of cs ta 12] by simp
          apply clarsimp
          apply runs_to_vcg
          using cs1 i12 hdr_valid[of cs ta 12] kz knz pos0 pos1 kq kq1 hfw wit
          by (auto simp: I_def G_def intro!: hd_frame_crc_upd hd_frame_write)
        using crt0 i12 hdr_valid kz knz pos0 pos1 kq kq1 hfw wit
        by (auto simp: I_def G_def intro!: hd_frame_write)
    qed
    done
qed



lemma discard_count_hstT:
  fixes n :: "addr_bitsize word" and f :: byte
  assumes st: "hst cs s0 q t" and n16: "unat n < 2 ^ 16"
    and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt cs q)"
  shows "discard_input_bytes' n (UCAST(8 \<rightarrow> 32) f) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 (q + unat n) t' \<and>
    (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt cs (q + unat n)))\<rbrace>"
  apply (rule runs_to_weaken[OF discard_countT[of cs q t n "UCAST(8 \<rightarrow> 32) f"]])
  using st n16 cr by (auto simp: flag_fl hst_def intro: hd_frame_trans)

lemma discard_zero_hstT:
  fixes f :: byte
  assumes st: "hst cs s0 q t"
    and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt cs q)"
  shows "discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) f) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 (zstrP cs q) t' \<and>
    (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt cs (zstrP cs q)))\<rbrace>"
  apply (rule runs_to_weaken[OF discard_zeroT[of cs q t "UCAST(8 \<rightarrow> 32) f"]])
  using st cr by (auto simp: flag_fl hst_def intro: hd_frame_trans)

lemma opt_zstrT:
  fixes f :: byte and m :: int
  assumes st: "hst cs s0 q t" and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt cs q)"
    and mk: "uint f AND m = 0 \<longleftrightarrow> \<not> bit f k"
  defines "q' \<equiv> if bit f k then zstrP cs q else q"
  shows "unless (uint f AND m = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) f)) \<bullet> t \<lbrace>\<lambda>r t'.
    r = Result () \<and> hst cs s0 q' t' \<and> (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt cs q'))\<rbrace>"
proof (cases "bit f k")
  case True
  show ?thesis
    using True mk unfolding q'_def by (simp add: runs_to_weaken[OF discard_zero_hstT[OF st cr]])
next
  case False
  then show ?thesis
    using mk st cr unfolding q'_def by runs_to_vcg simp_all
qed

definition stamp4P :: "byte list \<Rightarrow> ulg" where
  "stamp4P cs = ((UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs 4) || (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs 5) << 8)) ||
     (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs 6) << 16)) || (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs 7) << 24)"

lemma stamp4P_bytes:
  "UCAST(addr_bitsize \<rightarrow> 8) (stamp4P cs && 0xFF) = pbyte8 cs 4" "UCAST(addr_bitsize \<rightarrow> 8) ((stamp4P cs >> 8) && 0xFF) = pbyte8 cs 5"
  "UCAST(addr_bitsize \<rightarrow> 8) ((stamp4P cs >> 16) && 0xFF) = pbyte8 cs 6" "UCAST(addr_bitsize \<rightarrow> 8) (stamp4P cs >> 24) = pbyte8 cs 7"
  unfolding stamp4P_def by (simp_all add: stamp_bytes)

lemma gm_preT:
  assumes st: "hst cs s0 10 t" and c2: "pbyte8 cs 2 = 8"
    and hb: "heap_w8 t (hdr_'' s0) = pbyte8 cs 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 cs 1"
      "heap_w8 t (hdr_'' s0 +\<^sub>p 8) = pbyte8 cs 8" "heap_w8 t (hdr_'' s0 +\<^sub>p 9) = pbyte8 cs 9"
  shows "gm_pre (pbyte8 cs 3) (stamp4P cs) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 10 t' \<and>
    (bit (pbyte8 cs 3) 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt cs 10)) \<and> (\<not> bit (pbyte8 cs 3) 1 \<longrightarrow> crc_'' t' = crc_'' t)\<rbrace>"
proof (cases "bit (pbyte8 cs 3) 1")
  case False
  then show ?thesis
    unfolding gm_pre_def using st by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have he: "hdr_'' t = hdr_'' s0"
    using hst_hdr[OF st] .
  have T1: "bit (pbyte8 cs 3) (Suc 0)"
    using True by simp
  have hb': "heap_w8 t (hdr_'' t) = pbyte8 cs 0" "heap_w8 t (hdr_'' t +\<^sub>p 1) = pbyte8 cs 1"
      "heap_w8 t (hdr_'' t +\<^sub>p 8) = pbyte8 cs 8" "heap_w8 t (hdr_'' t +\<^sub>p 9) = pbyte8 cs 9"
    using hb he by simp_all
  show ?thesis
    unfolding gm_pre_def
    apply (simp add: flag_uint True)
    apply runs_to_vcg
    subgoal using hst_valid(1)[OF st, of 2] by simp
    subgoal using hst_valid(1)[OF st, of 3] by simp
    subgoal using hst_valid(1)[OF st, of 4] by simp
    subgoal using hst_valid(1)[OF st, of 5] by simp
    subgoal using hst_valid(1)[OF st, of 6] by simp
    subgoal using hst_valid(1)[OF st, of 7] by simp
    subgoal
      apply (rule runs_to_weaken[OF updcrc_null])
      apply clarsimp
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF updcrc_valid])
      subgoal using valid8_nonnull[OF hst_valid(2)[OF st]] by simp
      subgoal using hst_valid(1)[OF st] by (auto dest!: less10_cases)
      apply clarsimp
      apply (intro conjI)
      subgoal
        by (rule hst_heap[OF st]) (auto simp: he)
      subgoal
      proof -
        have "heap_bytes (heap_w8_update
          ((\<lambda>h. h(hdr_'' t +\<^sub>p 7 := UCAST(addr_bitsize \<rightarrow> 8) (stamp4P cs >> 24))) \<circ>
           ((\<lambda>h. h(hdr_'' t +\<^sub>p 6 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp4P cs >> 16) && 0xFF))) \<circ>
            ((\<lambda>h. h(hdr_'' t +\<^sub>p 5 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp4P cs >> 8) && 0xFF))) \<circ>
             ((\<lambda>h. h(hdr_'' t +\<^sub>p 4 := UCAST(addr_bitsize \<rightarrow> 8) (stamp4P cs && 0xFF))) \<circ>
              ((\<lambda>h. h(hdr_'' t +\<^sub>p 3 := pbyte8 cs 3)) \<circ> (\<lambda>h. h(hdr_'' t +\<^sub>p 2 := 8)))))))
          t) (hdr_'' t) 10 = pt cs 10"
          by (rule nth_equalityI) (use c2 hb' in \<open>auto simp: stamp4P_bytes pt_def dest!: less10_cases\<close>)
        then show ?thesis
          by simp
      qed
      done
    subgoal using st by simp
    subgoal using T1 by simp
    done
qed

lemma gm_extraT:
  assumes st: "hst cs s0 10 t" and cr: "bit (pbyte8 cs 3) 1 \<longrightarrow> crc_'' t = crc_step 0 (pt cs 10)"
    and p1: "p1 = (if bit (pbyte8 cs 3) 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)"
  shows "gm_extra (pbyte8 cs 3) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 p1 t' \<and>
    (bit (pbyte8 cs 3) 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt cs p1))\<rbrace>"
proof (cases "bit (pbyte8 cs 3) 2")
  case False
  then have "p1 = 10"
    using p1 by simp
  then show ?thesis
    unfolding gm_extra_def using False st cr by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have p1e: "p1 = 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11]"
    using p1 True by simp
  have he: "hdr_'' t = hdr_'' s0"
    using hst_hdr[OF st] .
  have le2: "le_nat [pbyte8 cs 10, pbyte8 cs 11] = unat (pbyte8 cs 10) + 256 * unat (pbyte8 cs 11)"
    by (simp add: le_nat2)
  have lenv: "unat (ulg_of_u32 (UCAST(8 \<rightarrow> 32) (pbyte8 cs 10) ||
      SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs 11) << 8))) = unat (pbyte8 cs 10) + 256 * unat (pbyte8 cs 11)"
    by (simp add: scast_shift8 or_shift8_32 unat_ucast_up_simp)
  have lenv': "unat (UCAST(8 \<rightarrow> 32) (pbyte8 cs 10) ||
      SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs 11) << 8)) = unat (pbyte8 cs 10) + 256 * unat (pbyte8 cs 11)"
    by (simp add: scast_shift8 or_shift8_32)
  have tk12: "pt cs 12 = pt cs 10 @ [pbyte8 cs 10, pbyte8 cs 11]"
    by (simp add: pt_def numeral_eq_Suc)
  show ?thesis
    unfolding gm_extra_def
    apply (simp add: flag_uint True)
    apply runs_to_vcg
    apply (rule get_byte'_step[OF st])
    apply clarsimp
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    apply (rule get_byte'_step, (rule hst_write2, assumption, simp))
    apply clarsimp
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    subgoal using unat_lt2p[of "pbyte8 cs 11"] by simp
    subgoal premises p for ta tb
    proof -
      define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' tb +\<^sub>p 11 := pbyte8 cs 11)) tb"
      have hX: "hst cs s0 12 X"
        unfolding X_def using hst_write2[OF p(5), of "hdr_'' s0 +\<^sub>p 11" "pbyte8 cs 11"] p(7) by simp
      have hX10: "heap_w8 X (hdr_'' s0 +\<^sub>p 10) = pbyte8 cs 10" "heap_w8 X (hdr_'' s0 +\<^sub>p 11) = pbyte8 cs 11"
        using p(7,8) by (simp_all add: X_def)
      have crX: "crc_'' X = crc_step 0 (pt cs 10)"
        using p(6) cr p(9) by (simp add: X_def)
      have hbX: "heap_bytes X (hdr_'' tb +\<^sub>p 10) 2 = [pbyte8 cs 10, pbyte8 cs 11]"
        using hX10 p(7) by (simp add: heap_bytes_def X_def ptr_add_add8 numeral_2_eq_2)
      have cr12: "crc_step (crc_'' X) [pbyte8 cs 10, pbyte8 cs 11] = crc_step 0 (pt cs 12)"
        using crX tk12 by (simp add: crc_step_append)
      have hY: "hst cs s0 12 (X\<lparr>crc_'' := crc_step 0 (pt cs 12)\<rparr>)"
        using hX by simp
      have v2: "\<forall>i < unat (2 :: 32 word). IS_VALID(8 word) X (hdr_'' tb +\<^sub>p 10 +\<^sub>p int i)"
      proof (intro allI impI)
        fix i
        assume "i < unat (2 :: 32 word)"
        then have "i < 2"
          by simp
        then show "IS_VALID(8 word) X (hdr_'' tb +\<^sub>p 10 +\<^sub>p int i)"
          using hst_valid(1)[OF hX, of "10 + int i"] by (simp add: ptr_add_add8 X_def)
      qed
      have nn: "hdr_'' tb +\<^sub>p 10 \<noteq> NULL"
        using valid8_nonnull[OF hst_valid(1)[OF hX, of 10]] by (simp add: X_def)
      show ?thesis
        apply (fold X_def)
        apply (rule runs_to_weaken[OF updcrc_valid[OF nn v2]])
        apply (clarsimp simp: hbX cr12)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF discard_count_hstT[OF hY]])
        subgoal using lenv lenv' unat_lt2p[of "pbyte8 cs 10"] unat_lt2p[of "pbyte8 cs 11"] by simp
        subgoal by simp
        subgoal using p1e le2 by (simp add: lenv lenv')
        done
    qed
    subgoal premises p for ta tb
    proof -
      define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' tb +\<^sub>p 11 := pbyte8 cs 11)) tb"
      have hX: "hst cs s0 12 X"
        unfolding X_def using hst_write2[OF p(5), of "hdr_'' s0 +\<^sub>p 11" "pbyte8 cs 11"] p(7) by simp
      show ?thesis
        apply (fold X_def)
        apply (rule runs_to_weaken[OF discard_count_hstT[OF hX]])
        subgoal using lenv lenv' unat_lt2p[of "pbyte8 cs 10"] unat_lt2p[of "pbyte8 cs 11"] by simp
        subgoal using p(9) by simp
        subgoal using p1e le2 p(9) by (simp add: lenv lenv')
        done
    qed
    done
qed

lemma hcrc_eqT:
  "(UCAST(8 \<rightarrow> 32) (pbyte8 cs p) || (UCAST(8 \<rightarrow> 32) (pbyte8 cs (Suc p)) << 8) =
    u32_of_ulg (crc_step 0 (pt cs p) && 0xFFFF)) \<longleftrightarrow>
   le_nat [pbyte8 cs p, pbyte8 cs (Suc p)] = unat (crc32 (pt cs p)) mod 2 ^ 16"
proof -
  have m: "(0xFFFF :: ulg) = mask 16"
    by (simp add: mask_eq_exp_minus_1)
  have lhs: "unat (UCAST(8 \<rightarrow> 32) (pbyte8 cs p) || (UCAST(8 \<rightarrow> 32) (pbyte8 cs (Suc p)) << 8)) =
      le_nat [pbyte8 cs p, pbyte8 cs (Suc p)]"
    using or_shift8_32[of "pbyte8 cs p" "pbyte8 cs (Suc p)"] by (simp add: le_nat2)
  have "unat (crc_step 0 (pt cs p) && 0xFFFF) = unat (crc32 (pt cs p)) mod 2 ^ 16"
    unfolding m crc_step0 by (simp add: unat_and_mask_mod unat_ucast_up_simp)
  moreover have "unat (crc_step 0 (pt cs p) && 0xFFFF) < 2 ^ 32"
    using calculation by simp
  ultimately have rhs: "unat (u32_of_ulg (crc_step 0 (pt cs p) && 0xFFFF)) =
      unat (crc32 (pt cs p)) mod 2 ^ 16"
    by (simp add: unat_ucast)
  show ?thesis
    using lhs rhs by (metis word_unat_eq_iff)
qed

lemma gm_hcrcT:
  assumes st: "hst cs s0 p3 t" and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt cs p3)"
  shows "gm_hcrc f \<bullet> t \<lbrace>\<lambda>r t'. (bit f 1 \<longrightarrow>
      (le_nat [pbyte8 cs p3, pbyte8 cs (Suc p3)] = unat (crc32 (pt cs p3)) mod 2 ^ 16 \<longrightarrow>
         r = Result () \<and> hst cs s0 (p3 + 2) t') \<and>
      (le_nat [pbyte8 cs p3, pbyte8 cs (Suc p3)] \<noteq> unat (crc32 (pt cs p3)) mod 2 ^ 16 \<longrightarrow> r = Exn (- 1))) \<and>
    (\<not> bit f 1 \<longrightarrow> r = Result () \<and> hst cs s0 p3 t')\<rbrace>"
proof (cases "bit f 1")
  case False
  then show ?thesis
    unfolding gm_hcrc_def using st by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have crt: "crc_'' t = crc_step 0 (pt cs p3)"
    using cr True by simp
  have nn: "hdr_'' t \<noteq> NULL"
    using valid8_nonnull[OF hst_valid(2)[OF st]] .
  have c0: "crc_step (crc_'' t) (heap_bytes t (hdr_'' t) (unat (0 :: 32 word))) = crc_'' t"
    using crt crc_step_append[of 0 "pt cs p3" "[]"] by (simp add: heap_bytes_def)
  have c0': "crc_step (crc_'' t) (heap_bytes t (hdr_'' t) 0) = crc_'' t"
    using c0 by simp
  have tt: "t\<lparr>crc_'' := crc_'' t\<rparr> = t"
    by simp
  have p2: "p3 + 2 = Suc (Suc p3)"
    by simp
  show ?thesis
    unfolding gm_hcrc_def
    apply (simp add: flag_uint True)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF updcrc_valid[OF nn]])
    subgoal by simp
    apply (clarsimp simp: c0' tt)
    apply runs_to_vcg
    apply (rule get_byte'_step[OF st])
    apply clarsimp
    apply runs_to_vcg
    apply (rule get_byte'_step, assumption)
    apply clarsimp
    apply runs_to_vcg
    using hcrc_eqT[of cs p3] crt True by (simp_all add: p2)
qed



subsection \<open>The header fields on the padded input\<close>

definition hfP :: "byte list \<Rightarrow> byte \<Rightarrow> nat" where
  "hfP cs f = (let p1 = (if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10);
     p2 = (if bit f 3 then zstrP cs p1 else p1) in
     if bit f 4 then zstrP cs p2 else p2)"

definition gz_fieldsP :: "byte list \<Rightarrow> byte \<Rightarrow> nat option" where
  "gz_fieldsP cs f = (if bit f 1 then
     (if le_nat [pbyte8 cs (hfP cs f), pbyte8 cs (Suc (hfP cs f))] = unat (crc32 (pt cs (hfP cs f))) mod 2 ^ 16
      then Some (hfP cs f + 2) else None)
     else Some (hfP cs f))"

definition gz_headerP :: "byte list \<Rightarrow> nat option" where
  "gz_headerP cs = (if pbyte8 cs 0 = 0x1F \<and> (pbyte8 cs 1 = 0x8B \<or> pbyte8 cs 1 = 0x9E) \<and> pbyte8 cs 2 = 8 \<and>
     pbyte8 cs 3 && 0xE0 = 0 then gz_fieldsP cs (pbyte8 cs 3) else None)"

lemma hfP_eq: "hfP cs f = (if bit f 4 then zstrP cs (if bit f 3 then zstrP cs
    (if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)
    else if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)
  else if bit f 3 then zstrP cs (if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)
  else if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)"
  by (simp add: hfP_def Let_def)

lemma gm_tailT:
  assumes st: "hst cs s0 10 t" and c2: "pbyte8 cs 2 = 8"
    and hb: "heap_w8 t (hdr_'' s0) = pbyte8 cs 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 cs 1"
      "heap_w8 t (hdr_'' s0 +\<^sub>p 8) = pbyte8 cs 8" "heap_w8 t (hdr_'' s0 +\<^sub>p 9) = pbyte8 cs 9"
  shows "gm_tail (pbyte8 cs 3) (stamp4P cs) \<bullet> t \<lbrace>\<lambda>r t'. (\<forall>h. gz_fieldsP cs (pbyte8 cs 3) = Some h \<longrightarrow>
    r = Result 8 \<and> hst cs s0 h t') \<and> (gz_fieldsP cs (pbyte8 cs 3) = None \<longrightarrow> r = Exn (- 1))\<rbrace>"
  unfolding gm_tail_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF gm_preT[OF st c2 hb]])
  apply clarsimp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF gm_extraT[OF _ _ refl]])
    apply assumption
   apply (simp add: One_nat_def)
  apply clarsimp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF opt_zstrT[OF _ _ flag_uint(3), folded gm_name_def]])
    apply assumption
   apply (simp add: One_nat_def)
  apply clarsimp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF opt_zstrT[OF _ _ flag_uint(4), folded gm_comment_def]])
    apply assumption
   apply (simp add: One_nat_def)
  apply clarsimp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF gm_hcrcT])
    apply assumption
   apply (simp add: One_nat_def)
  apply (simp only: hfP_eq[symmetric])
  apply runs_to_vcg
  apply (auto simp: gz_fieldsP_def One_nat_def)
  done


subsection \<open>\<open>get_method\<close>\<close>

definition gm_magic :: "(int, lifted_globals) res_monad" where
  "gm_magic = do {
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s := c)) s);
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s +\<^sub>p 1 := c)) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
     ret \<leftarrow> gets (\<lambda>s. ret \<and> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x8B);
     condition (\<lambda>s. ret)
       (return (1 :: int))
       (do {
         ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
         gets (\<lambda>s. if ret \<and> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x9E then 1 else 0)
       })
   }"

definition gm_rest :: "byte \<Rightarrow> (int, int, lifted_globals) exn_monad" where
  "gm_rest m = do {
     unless (uint m = 8) (throw (- 1));
     flags \<leftarrow> liftE get_byte';
     unless (uint flags AND 32 = 0) (throw (- 1));
     unless (uint flags AND 192 = 0) (throw (- 1));
     c \<leftarrow> liftE get_byte';
     ca \<leftarrow> liftE get_byte';
     cb \<leftarrow> liftE get_byte';
     cc \<leftarrow> liftE get_byte';
     c8 \<leftarrow> liftE get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 8));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s +\<^sub>p 8 := c8)) s);
     c9 \<leftarrow> liftE get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 9));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s +\<^sub>p 9 := c9)) s);
     gm_tail flags (((UCAST(8 \<rightarrow> addr_bitsize) c || (UCAST(8 \<rightarrow> addr_bitsize) ca << 8)) || (UCAST(8 \<rightarrow> addr_bitsize) cb << 16)) || (UCAST(8 \<rightarrow> addr_bitsize) cc << 24))
   }"

lemma get_method_split2:
  "get_method' = do {
     ret \<leftarrow> gm_magic;
     condition (\<lambda>s. ret \<noteq> 0)
       (do { m \<leftarrow> get_byte'; finally (gm_rest m) })
       (finally (return (- 1)))
   }"
  unfolding get_method_split gm_magic_def gm_rest_def by (simp add: bind_assoc)

lemma ucast8s_magic:
  fixes b :: byte
  shows "UCAST(8 \<rightarrow> 32 signed) b = 0x1F \<longleftrightarrow> b = 0x1F" "UCAST(8 \<rightarrow> 32 signed) b = 0x8B \<longleftrightarrow> b = 0x8B"
    "UCAST(8 \<rightarrow> 32 signed) b = 0x9E \<longleftrightarrow> b = 0x9E"
  by (simp_all add: word_unat_eq_iff unat_ucast_up_simp)

lemma flag_e0:
  fixes f :: byte
  shows "(uint f AND 32 = 0 \<and> uint f AND 192 = 0) \<longleftrightarrow> f && 0xE0 = 0"
proof -
  have a: "uint f AND 32 = 0 \<longleftrightarrow> f && 32 = 0" "uint f AND 192 = 0 \<longleftrightarrow> f && 192 = 0"
    using uint_and[of f 32] uint_and[of f 192] uint_0_iff[of "f && 32"] uint_0_iff[of "f && 192"] by simp_all
  have b: "f && 0xE0 = 0 \<longleftrightarrow> f && 32 = 0 \<and> f && 192 = 0"
    by word_bitwise
  show ?thesis
    using a b by simp
qed

lemma uint8_eq8: "uint (b :: byte) = 8 \<longleftrightarrow> b = 8"
  by (simp add: word_uint_eq_iff)

lemma guard_bind_runs: "P s \<Longrightarrow> f \<bullet> s \<lbrace>Q\<rbrace> \<Longrightarrow> (guard P >>= (\<lambda>_. f)) \<bullet> s \<lbrace>Q\<rbrace>"
  by runs_to_vcg

lemma modify_bind_runs: "f \<bullet> (h s) \<lbrace>Q\<rbrace> \<Longrightarrow> (modify h >>= (\<lambda>_. f)) \<bullet> s \<lbrace>Q\<rbrace>"
  by runs_to_vcg

definition magicv :: "byte list \<Rightarrow> int" where
  "magicv cs = (if pbyte8 cs 0 = 0x1F \<and> (pbyte8 cs 1 = 0x8B \<or> pbyte8 cs 1 = 0x9E) then 1 else 0)"

lemma gm_magicT:
  assumes h0: "hst cs s0 0 s"
  shows "gm_magic \<bullet> s \<lbrace>\<lambda>r t. r = Result (magicv cs) \<and>
    hst cs s0 2 t \<and> heap_w8 t (hdr_'' s0) = pbyte8 cs 0 \<and> heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 cs 1\<rbrace>"
  unfolding gm_magic_def
  apply runs_to_vcg
  apply (rule get_byte'_step[OF h0])
  subgoal premises p1 for t1
  proof -
    have h1: "hst cs s0 1 t1" "hdr_'' t1 = hdr_'' s0"
      using p1 by simp_all
    define u1 where "u1 = heap_w8_update (\<lambda>a. a(hdr_'' t1 := pbyte8 cs 0)) t1"
    have hu1: "hst cs s0 1 u1"
      unfolding u1_def using hst_write2[OF h1(1), of "hdr_'' s0" "pbyte8 cs 0"] h1(2) by simp
    have v0: "IS_VALID(8 word) t1 (hdr_'' t1)"
      using hst_valid(2)[OF h1(1)] .
    show ?thesis
      apply (simp only: case_exception_or_result_Result)
      apply runs_to_vcg
      subgoal by (rule v0)
      apply (fold u1_def)
      apply (rule get_byte'_step[OF hu1])
      subgoal premises p2 for t2
      proof -
        have h2: "hst cs s0 2 t2" "hdr_'' t2 = hdr_'' s0"
          and hp: "\<forall>p. in_buf (hdr_'' s0) 13 p \<longrightarrow> heap_w8 t2 p = heap_w8 u1 p"
          using p2 by (simp_all add: numeral_2_eq_2)
        have t2h: "heap_w8 t2 (hdr_'' s0) = pbyte8 cs 0"
          using hp h1(2) by (simp add: u1_def)
        define u2 where "u2 = heap_w8_update (\<lambda>a. a(hdr_'' t2 +\<^sub>p 1 := pbyte8 cs 1)) t2"
        have hu2: "hst cs s0 2 u2"
          unfolding u2_def using hst_write2[OF h2(1), of "hdr_'' s0 +\<^sub>p 1" "pbyte8 cs 1"] h2(2) by simp
        have hdr2: "hdr_'' u2 = hdr_'' s0"
          using h2(2) by (simp add: u2_def)
        have e0: "heap_w8 u2 (hdr_'' s0) = pbyte8 cs 0" and e1: "heap_w8 u2 (hdr_'' s0 +\<^sub>p 1) = pbyte8 cs 1"
          using t2h h2(2) by (simp_all add: u2_def)
        have v1: "IS_VALID(8 word) t2 (hdr_'' t2 +\<^sub>p 1)"
          using hst_valid(1)[OF h2(1), of 1] by simp
        have v2: "IS_VALID(8 word) u2 (hdr_'' u2)"
          using hst_valid(2)[OF hu2] .
        show ?thesis
          apply (simp only: case_exception_or_result_Result)
          apply (rule guard_bind_runs)
           apply (simp only: v1)
          apply (rule modify_bind_runs)
          apply (fold u2_def)
          apply runs_to_vcg
          using v2 hu2 e0 e1 hdr2
          by (simp_all add: magicv_def ucast8s_magic)
      qed
      done
  qed
  done


lemma gm_restT:
  assumes h3: "hst cs s0 3 t" and hb: "heap_w8 t (hdr_'' s0) = pbyte8 cs 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 cs 1"
  shows "finally (gm_rest (pbyte8 cs 2)) \<bullet> t \<lbrace>\<lambda>r t'. r = Result (- 1) \<or> (pbyte8 cs 2 = 8 \<and> pbyte8 cs 3 && 0xE0 = 0 \<and>
    (\<exists>h. gz_fieldsP cs (pbyte8 cs 3) = Some h \<and> r = Result 8 \<and> hst cs s0 h t'))\<rbrace>"
proof (cases "pbyte8 cs 2 = 8")
  case False
  show ?thesis
    unfolding gm_rest_def
    apply runs_to_vcg
    using False by (simp add: uint8_eq8)
next
  case True
  have u8: "uint (pbyte8 cs 2) = 8"
    using True by (simp add: uint8_eq8)
  have c2: "pbyte8 cs 2 = 8"
    using True .
  show ?thesis
    unfolding gm_rest_def
    apply runs_to_vcg
    apply (rule get_byte'_step[OF h3])
    apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
    subgoal premises p4 for t4
    proof (cases "pbyte8 cs 3 && 0xE0 = 0")
      case False
      have nf: "\<not> (uint (pbyte8 cs 3) AND 32 = 0 \<and> uint (pbyte8 cs 3) AND 192 = 0)"
        using False flag_e0 by blast
      show ?thesis
        apply runs_to_vcg
        using nf by simp_all
    next
      case True
      have fl0: "pbyte8 cs 3 && 0xE0 = 0"
        using True .
      note fb = flag_bits[OF True]
      have h4: "hst cs s0 4 t4"
        using p4 by (simp add: numeral_eq_Suc)
      show ?thesis
        apply runs_to_vcg
        apply (simp_all only: fb simp_thms)
        apply (rule get_byte'_step[OF h4])
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        apply runs_to_vcg
        apply (rule get_byte'_step, assumption)
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        apply runs_to_vcg
        apply (rule get_byte'_step, assumption)
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        apply runs_to_vcg
        apply (rule get_byte'_step, assumption)
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        apply runs_to_vcg
        apply (rule get_byte'_step, assumption)
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        apply runs_to_vcg
        subgoal by (auto intro: hst_valid)
        apply (rule get_byte'_step, (rule hst_write2, assumption, simp))
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        apply runs_to_vcg
        subgoal by (auto intro: hst_valid)
        subgoal premises p for t5 t6 t7 t8 t9 t10
        proof -
          define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' t10 +\<^sub>p 9 := pbyte8 cs 9)) t10"
          have h10: "hst cs s0 10 X"
            unfolding X_def using hst_write2[OF p(21), of "hdr_'' s0 +\<^sub>p 9" "pbyte8 cs 9"] p(23) by simp
          have fr: "\<forall>q. in_buf (hdr_'' s0) 13 q \<longrightarrow> heap_w8 t4 q = heap_w8 t q"
            using p4 by simp
          have i0: "in_buf (hdr_'' s0) 13 (hdr_'' s0)" "in_buf (hdr_'' s0) 13 (hdr_'' s0 +\<^sub>p 1)"
            "in_buf (hdr_'' s0) 13 (hdr_'' s0 +\<^sub>p 8)" "in_buf (hdr_'' s0) 13 (hdr_'' s0 +\<^sub>p 9)"
            by simp_all
          have hX: "heap_w8 X (hdr_'' s0) = pbyte8 cs 0" "heap_w8 X (hdr_'' s0 +\<^sub>p 1) = pbyte8 cs 1"
            "heap_w8 X (hdr_'' s0 +\<^sub>p 8) = pbyte8 cs 8" "heap_w8 X (hdr_'' s0 +\<^sub>p 9) = pbyte8 cs 9"
            using p fr hb i0 unfolding X_def by auto
          show ?thesis
            apply (fold X_def)
            apply (rule runs_to_weaken[OF gm_tailT[OF h10 c2 hX, unfolded stamp4P_def]])
            using c2 fl0 by (cases "gz_fieldsP cs (pbyte8 cs 3)") auto
        qed
        done
    qed
    done
qed


theorem get_methodT:
  assumes rd: "rd_ok cs 0 s" and hd: "hdr_ok cs s"
  shows "get_method' \<bullet> s \<lbrace>\<lambda>r t. r = Result (- 1) \<or>
    (\<exists>h. r = Result 8 \<and> gz_headerP cs = Some h \<and> rd_ok cs h t \<and> hdr_ok cs t \<and> hd_frame s t)\<rbrace>"
proof -
  have h0: "hst cs s 0 s"
    using rd hd by (simp add: hst_def)
  show ?thesis
    unfolding get_method_split2
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF gm_magicT[OF h0]])
    subgoal premises p for r t
    proof -
      have r: "r = Result (magicv cs)" and h2: "hst cs s 2 t" and hb: "heap_w8 t (hdr_'' s) = pbyte8 cs 0"
        "heap_w8 t (hdr_'' s +\<^sub>p 1) = pbyte8 cs 1"
        using p by simp_all
      show ?thesis
      proof (cases "magicv cs = 0")
        case True
        show ?thesis
          unfolding r True
          apply (simp only: Result_eq_Result res_exc_triv simp_thms)
          apply runs_to_vcg
          done
      next
        case False
        have mg: "pbyte8 cs 0 = 0x1F" "pbyte8 cs 1 = 0x8B \<or> pbyte8 cs 1 = 0x9E"
          using False by (simp_all add: magicv_def split: if_splits)
        show ?thesis
          unfolding r
          apply (simp only: Result_eq_Result res_exc_triv simp_thms)
          apply runs_to_vcg
          using False apply simp
          apply (rule get_byte'_step[OF h2])
          apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
          subgoal premises p3 for t3
          proof -
            have h3: "hst cs s 3 t3"
              using p3 by (simp add: numeral_eq_Suc)
            have hb3: "heap_w8 t3 (hdr_'' s) = pbyte8 cs 0" "heap_w8 t3 (hdr_'' s +\<^sub>p 1) = pbyte8 cs 1"
              using p3 hb by simp_all
            show ?thesis
              apply (rule runs_to_weaken[OF gm_restT[OF h3 hb3]])
              using mg False by (auto simp: gz_headerP_def hst_def)
          qed
          done
      qed
    qed
    done
qed


section \<open>\<open>unzip\<close> on any input\<close>

text \<open>Gzip accepts the old magic number \<open>1F 9E\<close> as well as \<open>1F 8B\<close>.\<close>

definition gz_header_gz :: "byte list \<Rightarrow> nat option" where
  "gz_header_gz cs = (if 10 \<le> length cs \<and> cs ! 0 = 0x1F \<and> (cs ! 1 = 0x8B \<or> cs ! 1 = 0x9E) \<and> cs ! 2 = 8 \<and>
     cs ! 3 && 0xE0 = 0 then gz_fields cs (cs ! 3) else None)"

definition gunzip_gz :: "byte list \<Rightarrow> (byte list \<times> nat) option" where
  "gunzip_gz cs = do {
     h \<leftarrow> gz_header_gz cs;
     (ts, i) \<leftarrow> inflate_blocks (bytes_bits cs) (8 * h);
     out \<leftarrow> lz_decode ts [];
     if (i + 7) div 8 + 8 \<le> length cs \<and> take 4 (drop ((i + 7) div 8) cs) = le32 (crc32 out) \<and>
        take 4 (drop ((i + 7) div 8 + 4) cs) = le32 (word_of_nat (length out))
     then Some (out, (i + 7) div 8 + 8) else None
   }"

lemma gz_header_gz_eq: "\<not> (1 < length cs \<and> cs ! 1 = 0x9E) \<Longrightarrow> gz_header_gz cs = gz_header cs"
  by (auto simp: gz_header_gz_def gz_header_def)

lemma gunzip_gz_eq: "\<not> (1 < length cs \<and> cs ! 1 = 0x9E) \<Longrightarrow> gunzip_gz cs = gunzip cs"
  by (simp add: gunzip_gz_def gunzip_def gz_header_gz_eq)

lemma zstrP_ge: "p < zstrP cs p"
proof -
  have "q \<le> max q (length cs) \<and> pbyte8 cs (max q (length cs)) = 0" for q
    by (simp add: pbyte8_def)
  then have "p \<le> (LEAST j. p \<le> j \<and> pbyte8 cs j = 0)"
    using LeastI[of "\<lambda>j. p \<le> j \<and> pbyte8 cs j = 0" "max p (length cs)"] by blast
  then show ?thesis
    by (simp add: zstrP_def)
qed

lemma zstrP_real:
  assumes l: "zstrP cs p \<le> length cs"
  shows "zstr_end cs p = Some (zstrP cs p)"
proof -
  define j0 where "j0 = (LEAST j. p \<le> j \<and> pbyte8 cs j = 0)"
  have ex: "p \<le> max p (length cs) \<and> pbyte8 cs (max p (length cs)) = 0"
    by (simp add: pbyte8_def)
  have j0: "p \<le> j0" "pbyte8 cs j0 = 0"
    using LeastI[of "\<lambda>j. p \<le> j \<and> pbyte8 cs j = 0", OF ex] unfolding j0_def by simp_all
  have j0m: "pbyte8 cs j \<noteq> 0" if "p \<le> j" "j < j0" for j
    using not_less_Least[of j "\<lambda>j. p \<le> j \<and> pbyte8 cs j = 0"] that unfolding j0_def by auto
  have zj: "zstrP cs p = Suc j0"
    by (simp add: zstrP_def j0_def)
  have jl: "j0 < length cs"
    using l zj by simp
  have c0: "cs ! j0 = 0"
    using j0(2) jl by (simp add: pbyte8_def)
  have cn: "cs ! j \<noteq> 0" if "p \<le> j" "j < j0" for j
    using j0m[OF that] that jl by (simp add: pbyte8_def)
  have z: "0 \<in> set (drop p cs)"
    using c0 jl j0(1) by (auto simp: in_set_conv_nth intro!: exI[of _ "j0 - p"])
  have tw: "takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs) = take (j0 - p) (drop p cs)"
    by (rule takeWhile_eq_take_P_nth) (use cn c0 j0(1) jl in auto)
  have "length (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs)) = j0 - p"
    unfolding tw using jl j0(1) by simp
  then show ?thesis
    using z zj j0(1) by (simp add: zstr_end_def)
qed

lemma gz_headerP_real:
  assumes hp: "gz_headerP cs = Some h" and hl: "h \<le> length cs"
  shows "gz_header_gz cs = Some h"
proof -
  define f where "f = pbyte8 cs 3"
  define p1 where "p1 = (if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)"
  define p2 where "p2 = (if bit f 3 then zstrP cs p1 else p1)"
  define p3 where "p3 = (if bit f 4 then zstrP cs p2 else p2)"
  have hf: "hfP cs f = p3"
    by (simp add: hfP_def Let_def p1_def p2_def p3_def)
  have mg: "pbyte8 cs 0 = 0x1F" "pbyte8 cs 1 = 0x8B \<or> pbyte8 cs 1 = 0x9E" "pbyte8 cs 2 = 8" "f && 0xE0 = 0"
    and gf: "gz_fieldsP cs f = Some h"
    using hp by (simp_all add: gz_headerP_def f_def split: if_splits)
  have hp3: "(bit f 1 \<longrightarrow> h = p3 + 2 \<and> le_nat [pbyte8 cs p3, pbyte8 cs (Suc p3)] = unat (crc32 (pt cs p3)) mod 2 ^ 16) \<and>
      (\<not> bit f 1 \<longrightarrow> h = p3)"
    using gf by (simp add: gz_fieldsP_def hf split: if_splits)
  have m: "10 \<le> p1" "p1 \<le> p2" "p2 \<le> p3" "p3 \<le> h"
    using zstrP_ge[of p1 cs] zstrP_ge[of p2 cs] hp3 by (auto simp: p1_def p2_def p3_def)
  have l10: "10 \<le> length cs"
    using m hl by simp
  have pb: "pbyte8 cs j = cs ! j" if "j < length cs" for j
    using that by (simp add: pbyte8_def)
  have ne: "cs \<noteq> []"
    using l10 by auto
  have c: "cs ! 0 = 0x1F" "cs ! 1 = 0x8B \<or> cs ! 1 = 0x9E" "cs ! 2 = 8" "cs ! 3 && 0xE0 = 0"
    using mg pb[of 0] pb[of 1] pb[of 2] pb[of 3] l10 ne by (simp_all add: f_def)
  have f3: "cs ! 3 = f"
    using pb[of 3] l10 by (simp add: f_def)
  have e1: "(if bit f 2 then if 12 \<le> length cs then Some (12 + le_nat (take 2 (drop 10 cs))) else None else Some 10) = Some p1"
  proof (cases "bit f 2")
    case True
    then have l12: "12 \<le> length cs"
      using m hl by (simp add: p1_def)
    then have "take 2 (drop 10 cs) = [pbyte8 cs 10, pbyte8 cs 11]"
      using take2_drop[of 10 cs] pb[of 10] pb[of 11] by simp
    then show ?thesis
      using True l12 by (simp add: p1_def)
  qed (simp add: p1_def)
  have e2: "(if bit f 3 then zstr_end cs p1 else Some p1) = Some p2"
  proof (cases "bit f 3")
    case True
    then have "p2 = zstrP cs p1"
      by (simp add: p2_def)
    moreover have "p2 \<le> length cs"
      using m hl by simp
    ultimately show ?thesis
      using True zstrP_real[of cs p1] by simp
  qed (simp add: p2_def)
  have e3: "(if bit f 4 then zstr_end cs p2 else Some p2) = Some p3"
  proof (cases "bit f 4")
    case True
    then have "p3 = zstrP cs p2"
      by (simp add: p3_def)
    moreover have "p3 \<le> length cs"
      using m hl by simp
    ultimately show ?thesis
      using True zstrP_real[of cs p2] by simp
  qed (simp add: p3_def)
  have e4: "(if bit f 1 then if p3 + 2 \<le> length cs \<and> le_nat (take 2 (drop p3 cs)) = unat (crc32 (take p3 cs)) mod 2 ^ 16
      then Some (p3 + 2) else None else Some p3) = Some h"
  proof (cases "bit f 1")
    case True
    then have l: "p3 + 2 \<le> length cs" and hh: "h = p3 + 2"
      and ck: "le_nat [pbyte8 cs p3, pbyte8 cs (Suc p3)] = unat (crc32 (pt cs p3)) mod 2 ^ 16"
      using hp3 hl by simp_all
    have "take 2 (drop p3 cs) = [pbyte8 cs p3, pbyte8 cs (Suc p3)]"
      using take2_drop[OF l] pb[of p3] pb[of "Suc p3"] l by simp
    moreover have "take p3 cs = pt cs p3"
      using pt_take[of p3 cs] l by simp
    ultimately show ?thesis
      using True l hh ck by simp
  next
    case False
    then show ?thesis
      using hp3 by simp
  qed
  have "gz_fields cs f = Some h"
    unfolding gz_fields_def FEXTRA_def FNAME_def FCOMMENT_def FHCRC_def
    using e1 e2 e3 e4 hl by (simp add: Option.bind_eq_Some_conv)
  then show ?thesis
    unfolding gz_header_gz_def using l10 c f3 by simp
qed

lemma trailer_loopT:
  fixes buf0 :: "8 word[8]"
  assumes rd: "rd_ok cs q s"
  shows "whileLoop (\<lambda>(buf, i) s. i < 8)
     (\<lambda>(buf, i). do {
        c \<leftarrow> get_byte';
        guard (\<lambda>_. 0 \<le> i);
        return (Arrays.update buf (nat i) c, i + 1)
      }) (buf0, 0) \<bullet> s \<lbrace>\<lambda>r t. \<exists>buf. r = Result (buf, 8) \<and> (\<forall>j<8. buf.[j] = pbyte8 cs (q + j)) \<and> dec_frame s t \<and>
        rd_ok cs (q + 8) t\<rbrace>"
proof -
  define I where "I = (\<lambda>(buf :: 8 word[8], i :: int) (t :: lifted_globals). \<exists>k. i = int k \<and> k \<le> 8 \<and>
    rd_ok cs (q + k) t \<and> (\<forall>j<k. buf.[j] = pbyte8 cs (q + j)) \<and> dec_frame s t)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((buf, i), t). nat (8 - i))"])
    subgoal by simp
    subgoal unfolding I_def using rd by simp
    subgoal for r t
      unfolding I_def by (cases r) (auto simp: not_less)
    subgoal for r t
    proof -
      assume c: "(case r of (buf, i) \<Rightarrow> \<lambda>s. i < 8) t" and inv: "I r t"
      obtain buf i where r: "r = (buf, i)"
        by (cases r)
      obtain k where k: "i = int k" "k \<le> 8" and rdk: "rd_ok cs (q + k) t" and bk: "\<forall>j<k. buf.[j] = pbyte8 cs (q + j)"
        and fr: "dec_frame s t"
        using inv unfolding I_def r by auto
      have k8: "k < 8"
        using c k r by simp
      show ?thesis
        unfolding r
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF get_byte'_correct[OF rdk]])
        apply clarsimp
        apply runs_to_vcg
        subgoal using k by simp
        subgoal for t'
        proof -
          assume r1: "rd_ok cs (Suc (q + k)) t'" and f1: "dec_frame t t'"
          have nk: "nat i = k"
            using k by simp
          have bu: "\<forall>j<Suc k. (Arrays.update buf k (pbyte8 cs (q + k))).[j] = pbyte8 cs (q + j)"
            using bk k8 by (auto simp: less_Suc_eq)
          show ?thesis
            unfolding I_def
            apply (simp only: prod.case)
            apply (rule exI[of _ "Suc k"])
            using r1 dec_frame_trans[OF fr f1] bu k k8 nk by simp
        qed
        subgoal using k k8 by simp
        done
    qed
    done
qed



subsection \<open>The trailer, conversely\<close>

definition w32_of :: "byte list \<Rightarrow> 32 word" where
  "w32_of xs = ((UCAST(8 \<rightarrow> 32) (xs ! 0) || (UCAST(8 \<rightarrow> 32) (xs ! 1) << 8)) || (UCAST(8 \<rightarrow> 32) (xs ! 2) << 16)) ||
     (UCAST(8 \<rightarrow> 32) (xs ! 3) << 24)"

lemma w32_bytes:
  fixes a b c d :: byte
  defines "w \<equiv> ((UCAST(8 \<rightarrow> 32) a || (UCAST(8 \<rightarrow> 32) b << 8)) || (UCAST(8 \<rightarrow> 32) c << 16)) || (UCAST(8 \<rightarrow> 32) d << 24)"
  shows "UCAST(32 \<rightarrow> 8) w = a" "UCAST(32 \<rightarrow> 8) (drop_bit 8 w) = b"
    "UCAST(32 \<rightarrow> 8) (drop_bit 16 w) = c" "UCAST(32 \<rightarrow> 8) (drop_bit 24 w) = d"
  unfolding w_def by (rule bit_word_eqI; auto simp: bit_simps dest: bit_imp_le_length)+

lemma le32_w32_of:
  assumes l: "length xs = 4"
  shows "le32 (w32_of xs) = xs"
proof -
  have u: "[0..<4] = [0, 1, 2, 3 :: nat]"
    by (simp add: upt_rec)
  have x: "xs = [xs ! 0, xs ! 1, xs ! 2, xs ! 3]"
    by (rule nth_equalityI) (use l in \<open>auto simp: less_Suc_eq numeral_eq_Suc nth_Cons'\<close>)
  have "le32 (w32_of xs) = [xs ! 0, xs ! 1, xs ! 2, xs ! 3]"
    unfolding le32_def u w32_of_def using w32_bytes[of "xs ! 0" "xs ! 1" "xs ! 2" "xs ! 3"] by simp
  then show ?thesis
    using x by simp
qed

lemma ulg_of_u32_inj:
  fixes a b :: "32 word"
  assumes "(ulg_of_u32 a :: ulg) = ulg_of_u32 b"
  shows "a = b"
proof -
  have "unat (ulg_of_u32 a :: ulg) = unat (ulg_of_u32 b :: ulg)"
    using assms by (rule arg_cong)
  then have "unat a = unat b"
    by (simp add: unat_ucast_up_simp)
  then show ?thesis
    by (rule word_unat_eq_iff[THEN iffD2])
qed



lemma trailer_conv:
  fixes buf :: "8 word[8]"
  assumes b: "\<forall>j<8. buf.[j] = cs ! (q + j)" and ql: "q + 8 \<le> length cs"
    and xc: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[0]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[Suc 0]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[2]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[3]) << 8)) << 16) =
      ulg_of_u32 c"
    and xl: "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[4]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[5]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[6]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[7]) << 8)) << 16)) (int n)"
  shows "take 4 (drop q cs) = le32 c" "take 4 (drop (q + 4) cs) = le32 (word_of_nat n)"
proof -
  define w1 where "w1 = w32_of (take 4 (drop q cs))"
  define w2 where "w2 = w32_of (take 4 (drop (q + 4) cs))"
  have l1: "take 4 (drop q cs) = le32 w1" and l2: "take 4 (drop (q + 4) cs) = le32 w2"
    using le32_w32_of[of "take 4 (drop q cs)"] le32_w32_of[of "take 4 (drop (q + 4) cs)"] ql
    by (simp_all add: w1_def w2_def)
  note tc = trailer_check[OF b ql l1 l2]
  have "ulg_of_u32 w1 = ulg_of_u32 c"
    using tc(1) xc by simp
  then have "w1 = c"
    by (rule ulg_of_u32_inj)
  then show "take 4 (drop q cs) = le32 c"
    using l1 by simp
  have "ulg_of_u32 w2 = ulg_of_u32 (word_of_nat n)"
    using tc(2) xl len_eq_of_nat[of n] by (metis word_uint_eq_iff)
  then have "w2 = word_of_nat n"
    by (rule ulg_of_u32_inj)
  then show "take 4 (drop (q + 4) cs) = le32 (word_of_nat n)"
    using l2 by simp
qed


end

end
