theory Zip_Flush_Block
  imports Zip_Send_Trees
begin

section \<open>\<open>copy_block\<close> and \<open>flush_block\<close>\<close>

lemma bit_ucast_len16:
  fixes w :: "32 word"
  shows "map (bit (UCAST(32 \<rightarrow> 16) w)) [0..<16] = lsb_bits 16 (unat w)"
  unfolding lsb_bits_def by (simp add: bit_simps bit_unsigned_iff)

lemma bit_nlen16:
  fixes w :: "32 word"
  assumes "unat w < 65536"
  shows "map (bit (UCAST(32 \<rightarrow> 16) (NOT w))) [0..<16] = lsb_bits 16 (65535 - unat w)"
proof -
  have e: "65535 - unat w = unat (NOT (UCAST(32 \<rightarrow> 16) w))"
  proof -
    have "unat (UCAST(32 \<rightarrow> 16) w) = unat w"
      using assms by (simp add: unat_ucast)
    moreover have "unat (NOT (x :: 16 word)) = 65535 - unat x" for x
    proof -
      have a: "NOT x = - 1 - x"
        by (simp add: NOT_eq)
      have b: "x \<le> - 1"
        by simp
      have "unat (- 1 - x) = unat (- 1 :: 16 word) - unat x"
        by (rule unat_sub[OF b])
      then show ?thesis
        by (simp add: a unat_minus_one_word)
    qed
    ultimately show ?thesis by simp
  qed
  have b: "bit (UCAST(32 \<rightarrow> 16) (NOT w)) n = bit (NOT (UCAST(32 \<rightarrow> 16) w)) n" for n
    by (auto simp: bit_simps)
  show ?thesis
    unfolding lsb_bits_def e by (simp add: b bit_unsigned_iff)
qed

context zip_pre
begin

definition wbytes :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> byte list" where
  "wbytes s b n = map (\<lambda>j. heap_w8 s (window_'' s +\<^sub>p int (b + j))) [0..<n]"

definition win_ok :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "win_ok s b n \<longleftrightarrow> (\<forall>j < n. IS_VALID(8 word) s (window_'' s +\<^sub>p int (b + j)) \<and>
     \<not> in_buf (outbuf_'' s) 32768 (window_'' s +\<^sub>p int (b + j)) \<and>
     \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int (b + j)))"

lemma bw_ok_ob:
  assumes "bw_ok B s" "bi_valid_'' s = 0"
  shows "\<exists>ob. ob_ok (pre @ ob) s \<and> B = bytes_bits ob \<and> bi_buf_'' s = 0"
proof -
  obtain ob where "ob_ok (pre @ ob) s" "B = bytes_bits ob @ pend s"
    using assms(1) unfolding bw_ok_def by blast
  moreover have "pend s = []"
    using assms(2) by (simp add: pend_def)
  moreover have "bi_buf_'' s = 0"
    using assms unfolding bw_ok_def by (auto intro: bit_eqI)
  ultimately show ?thesis by auto
qed

lemma ob_bw_ok:
  assumes "ob_ok (pre @ ob) s" "bi_valid_'' s = 0" "bi_buf_'' s = 0"
  shows "bw_ok (bytes_bits ob) s"
  using assms unfolding bw_ok_def pend_def by auto

lemma oframe_win:
  assumes "oframe s t" "win_ok s b n"
  shows "win_ok t b n" "wbytes t b n = wbytes s b n"
proof -
  have e: "oerase t = oerase s"
    using assms(1) unfolding oframe_def by blast
  have w: "window_'' t = window_'' s"
  proof -
    have "window_'' (oerase t) = window_'' (oerase s)"
      using e by simp
    then show ?thesis by (simp add: oerase_def)
  qed
  note sel = oerase_sel[OF e]
  show "win_ok t b n"
    using assms(2) unfolding win_ok_def w sel by simp
  show "wbytes t b n = wbytes s b n"
    unfolding wbytes_def w using assms unfolding oframe_def win_ok_def by auto
qed

lemma hw8_upd: "heap_w8_update f s = heap_w8_update (\<lambda>_. f (heap_w8 s)) s"
  by (cases s) simp

lemma PB_copy_bind:
  "((do {
     guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
     guard (\<lambda>s. IS_VALID(8 word) s (W s));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a (W s))) s);
     modify (outcnt_''_update (\<lambda>a. a + 1));
     ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
     f
   }) \<bullet> t \<lbrace>Q\<rbrace>) \<longleftrightarrow> IS_VALID(8 word) t (W t) \<and> ((do { PB (\<lambda>s. heap_w8 s (W s)); f }) \<bullet> t \<lbrace>Q\<rbrace>)"
proof -
  have m: "(\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a (W s))) s) =
      (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := heap_w8 s (W s))) s)"
    by (rule ext, subst (1 2) hw8_upd, simp)
  show ?thesis
    unfolding PB_def m by (auto simp: bind_assoc runs_to_guard_bind_iff)
qed

lemma put_short'_correct:
  fixes s :: lifted_globals
  assumes "ob_ok ob s" "omem_ok s"
  shows "PS (\<lambda>_. lo16 w) (\<lambda>_. hi16 w) \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> ob_ok (ob @ [lo16 w, hi16 w]) t \<and> oframe s t\<rbrace>"
  by (rule PS_correct[OF assms]) simp

lemma copy_loop:
  fixes s :: lifted_globals
  assumes ob: "ob_ok ob s" and m: "omem_ok s" and w: "win_ok s b n" and bn: "b + n < 2 ^ 32"
    and bb: "unat buf = b"
  shows "whileLoop (\<lambda>(buf::32 word, len::32 word) s::lifted_globals. len \<noteq> 0)
    (\<lambda>(buf::32 word, len::32 word).
        do {
          guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
          guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint buf));
          modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a (window_'' s +\<^sub>p uint buf))) s);
          modify (outcnt_''_update (\<lambda>a. a + 1));
          ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
          return (buf + 1, len - 1)
        })
   (buf, of_nat n) \<bullet> s \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> ob_ok (ob @ wbytes s b n) t \<and> oframe s t\<rbrace>"
proof -
  have n32: "n < 2 ^ 32"
    using bn by simp
  define I where "I = (\<lambda>(bf :: 32 word, ln :: 32 word) (t :: lifted_globals). \<exists>j \<le> n. unat bf = b + j \<and>
    unat ln = n - j \<and> ob_ok (ob @ take j (wbytes s b n)) t \<and> oframe s t)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((bf :: 32 word, ln :: 32 word), t :: lifted_globals). unat ln)"])
    subgoal by simp
    subgoal unfolding I_def prod.case using ob n32 bb by (intro exI[of _ 0]) (simp add: unat_of_nat_eq)
    subgoal premises p for bl t
    proof -
      obtain bf ln where bl: "bl = (bf, ln)"
        by (cases bl)
      obtain j where j: "j \<le> n" "unat ln = n - j" "ob_ok (ob @ take j (wbytes s b n)) t" "oframe s t"
        using p unfolding I_def bl by auto
      have "j = n"
        using p j unfolding bl by (simp add: unat_eq_zero[symmetric])
      then show ?thesis
        using j by (simp add: wbytes_def)
    qed
    subgoal premises p for bl t
    proof -
      obtain bf ln where bl: "bl = (bf, ln)"
        by (cases bl)
      obtain j where j: "j \<le> n" "unat bf = b + j" "unat ln = n - j"
          and o: "ob_ok (ob @ take j (wbytes s b n)) t" and fr: "oframe s t"
        using p unfolding I_def bl by auto
      have jn: "j < n"
        using p j unfolding bl by (auto simp: unat_eq_zero[symmetric])
      have mt: "omem_ok t"
        using omem_ok_oframe[OF m fr] .
      have wt: "win_ok t b n" and wb: "wbytes t b n = wbytes s b n"
        using oframe_win[OF fr w] by simp_all
      have ub: "uint bf = int (b + j)"
        using j(2) by (simp add: uint_nat)
      have val: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint bf)"
        using wt jn unfolding win_ok_def ub by simp
      have c: "heap_w8 t (window_'' t +\<^sub>p uint bf) = wbytes s b n ! j"
        using jn unfolding wb[symmetric] ub by (simp add: wbytes_def)
      have tk: "take (Suc j) (wbytes s b n) = take j (wbytes s b n) @ [wbytes s b n ! j]"
        using jn by (simp add: take_Suc_conv_app_nth wbytes_def)
      show ?thesis
        unfolding bl prod.case PB_copy_bind
        apply (rule conjI)
        subgoal using val by simp
        apply (rule runs_to_bind, rule runs_to_weaken[OF PB_correct[OF o mt]])
        apply clarsimp
        apply runs_to_vcg
        subgoal premises q for t'
        proof -
          have o': "ob_ok (ob @ take (Suc j) (wbytes s b n)) t'"
            using q c tk by simp
          have u1: "unat (bf + 1) = b + Suc j"
          proof -
            have "unat bf + 1 < 2 ^ 32"
              using j(2) jn bn by simp
            then show ?thesis
              using j(2) by (simp add: unat_add_lem')
          qed
          have u2: "unat (ln - 1) = n - Suc j"
          proof -
            have "1 \<le> unat ln"
              using j(3) jn by simp
            then show ?thesis
              using j(3) by (simp add: unat_sub word_le_nat_alt)
          qed
          have "I (bf + 1, ln - 1) t'"
            unfolding I_def using jn o' u1 u2 oframe_trans[OF fr] q by (auto intro!: exI[of _ "Suc j"])
          moreover have "unat (ln - 1) < unat ln"
            using u2 j(3) jn by simp
          ultimately show ?thesis by simp
        qed
        done
    qed
    done
qed

lemma bframe_win:
  assumes "bframe s t" "win_ok s b n"
  shows "win_ok t b n" "wbytes t b n = wbytes s b n"
proof -
  have e: "berase t = berase s"
    using assms(1) unfolding bframe_def by blast
  have w: "window_'' t = window_'' s"
  proof -
    have "window_'' (berase t) = window_'' (berase s)"
      using e by simp
    then show ?thesis by (simp add: berase_def)
  qed
  note sel = berase_sel[OF e]
  show "win_ok t b n"
    using assms(2) unfolding win_ok_def w sel by simp
  show "wbytes t b n = wbytes s b n"
    unfolding wbytes_def w using assms unfolding bframe_def win_ok_def by (timed 30 \<open>auto\<close>)
qed

lemma oframe_bi:
  assumes "oframe s t"
  shows "bi_valid_'' t = bi_valid_'' s" "bi_buf_'' t = bi_buf_'' s"
proof -
  have e: "oerase t = oerase s"
    using assms unfolding oframe_def by blast
  have "bi_valid_'' (oerase t) = bi_valid_'' (oerase s)" "bi_buf_'' (oerase t) = bi_buf_'' (oerase s)"
    using e by simp_all
  then show "bi_valid_'' t = bi_valid_'' s" "bi_buf_'' t = bi_buf_'' s"
    by (simp_all add: oerase_def)
qed

lemma pad_eq: "(8 - i mod 8) mod 8 = (i + 7) div 8 * 8 - (i :: nat)"
proof -
  define q where "q = i div 8"
  define r where "r = i mod 8"
  have i: "i = 8 * q + r"
    unfolding q_def r_def by simp
  have r8: "r < 8"
    unfolding r_def by simp
  show ?thesis
  proof (cases "r = 0")
    case True
    have "(i + 7) div 8 = q"
      by (rule div_nat_eqI) (use i True in simp_all)
    then show ?thesis
      using True i unfolding r_def[symmetric] by simp
  next
    case False
    have "(i + 7) div 8 = Suc q"
      by (rule div_nat_eqI) (use i False r8 in simp_all)
    moreover have "(8 - r) mod 8 = 8 - r"
      using False by simp
    ultimately show ?thesis
      using i unfolding r_def[symmetric] by simp
  qed
qed

theorem copy_block'_correct:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s" and w: "win_ok s b n" and bn: "b + n < 2 ^ 32"
    and n16: "n < 65536" and bb: "unat buf = b" and ln: "unat len = n"
  shows "copy_block' buf len 1 \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ enc_stored (length B) (wbytes s b n)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
  unfolding copy_block'_def
  apply (simp only: PB_bind PS_bind PB_def[symmetric] PS_def[symmetric] lo16_def[symmetric] hi16_def[symmetric])
  apply (rule runs_to_bind, rule runs_to_weaken[OF bi_windup'_correct[OF bw m]])
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for t1
  proof -
    have bw1: "bw_ok (B @ replicate ((8 - length B mod 8) mod 8) False) t1" and v1: "bi_valid_'' t1 = 0"
      and f1: "bframe s t1" and m1: "omem_ok t1"
      using p by simp_all
    obtain ob1 where o1: "ob_ok (pre @ ob1) t1" and B1: "B @ replicate ((8 - length B mod 8) mod 8) False = bytes_bits ob1"
      and bz: "bi_buf_'' t1 = 0"
      using bw_ok_ob[OF bw1 v1] by blast
    have w1: "win_ok t1 b n" and wb1: "wbytes t1 b n = wbytes s b n"
      using bframe_win[OF f1 w] by simp_all
    have lenw: "len = word_of_nat n"
      unfolding ln[symmetric] by (timed 20 \<open>simp\<close>)
    show ?thesis
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF put_short'_correct[OF o1 m1]])
      apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for t2
      proof -
        have o2: "ob_ok (pre @ ob1 @ [lo16 (UCAST(32 \<rightarrow> 16) len), hi16 (UCAST(32 \<rightarrow> 16) len)]) t2" and f2: "oframe t1 t2"
          using q by simp_all
        have m2: "omem_ok t2"
          using omem_ok_oframe[OF m1 f2] .
        show ?thesis
          apply (rule runs_to_weaken[OF put_short'_correct[OF o2 m2]])
          apply (timed 20 \<open>clarsimp\<close>)
          subgoal premises r for t3
          proof -
            define ob3 where "ob3 = ob1 @ [lo16 (UCAST(32 \<rightarrow> 16) len), hi16 (UCAST(32 \<rightarrow> 16) len)] @
              [lo16 (UCAST(32 \<rightarrow> 16) (NOT len)), hi16 (UCAST(32 \<rightarrow> 16) (NOT len))]"
            have o3: "ob_ok (pre @ ob3) t3" and f3: "oframe t2 t3"
              using r unfolding ob3_def by simp_all
            have m3: "omem_ok t3"
              using omem_ok_oframe[OF m2 f3] .
            have f13: "oframe t1 t3"
              using oframe_trans[OF f2 f3] .
            have w3: "win_ok t3 b n" and wb3: "wbytes t3 b n = wbytes s b n"
              using oframe_win[OF f13 w1] wb1 by simp_all
            show ?thesis
              unfolding lenw
              apply (rule runs_to_bind, rule runs_to_weaken[OF copy_loop[OF o3 m3 w3 bn bb]])
              apply (timed 20 \<open>clarsimp\<close>)
              subgoal premises u for t4
              proof -
                have o4: "ob_ok (pre @ ob3 @ wbytes s b n) t4" and f4: "oframe t3 t4"
                  using u wb3 by simp_all
                have f14: "oframe t1 t4"
                  using oframe_trans[OF f13 f4] .
                have v4: "bi_valid_'' t4 = 0" and z4: "bi_buf_'' t4 = 0"
                  using oframe_bi[OF f14] v1 bz by simp_all
                have lx: "length (wbytes s b n) = n"
                  by (simp add: wbytes_def)
                have bits: "bytes_bits (ob3 @ wbytes s b n) = B @ enc_stored (length B) (wbytes s b n)"
                proof -
                  have nl: "map (bit (UCAST(32 \<rightarrow> 16) (NOT len))) [0..<16] = lsb_bits 16 (65535 - n)"
                    using bit_nlen16[of len] ln n16 by simp
                  have "bytes_bits (ob3 @ wbytes s b n) = (B @ replicate ((8 - length B mod 8) mod 8) False) @
                      lsb_bits 16 n @ lsb_bits 16 (65535 - n) @ bytes_bits (wbytes s b n)"
                    unfolding ob3_def bytes_bits_app B1 bytes_bits_short nl unfolding bit_ucast_len16
                    using ln by simp
                  then show ?thesis
                    unfolding enc_stored_def lx pad_eq by simp
                qed
                have "bw_ok (B @ enc_stored (length B) (wbytes s b n)) t4"
                  using ob_bw_ok[OF o4 v4 z4] unfolding bits .
                moreover have "bframe s t4"
                  using bframe_trans[OF f1 oframe_bframe[OF f14]] .
                moreover have "omem_ok t4"
                  using omem_ok_oframe[OF m1 f14] .
                ultimately show ?thesis
                  by simp
              qed
              done
          qed
          done
      qed
      done
  qed
  done

subsection \<open>\<open>flush_block\<close>\<close>

definition fb_stored :: "int \<Rightarrow> ulg \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "fb_stored buf stored_len eof = (do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 \<le> eof); guard (\<lambda>s::lifted_globals. eof \<le> INT_MAX); ret::unit \<leftarrow> send_bits' eof (3::int); guard (\<lambda>s::lifted_globals. 0 \<le> (9223372036854775815::int) + sint (compressed_len_'' s + (3::64 signed word))); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s + (3::64 signed word)) \<le> (9223372036854775800::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (9223372036854775811::int) + sint (compressed_len_'' s)); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) \<le> (9223372036854775804::int)); modify (compressed_len_''_update (\<lambda>a::64 signed word. (0xA::64 signed word) + a && (0xFFFFFFFFFFFFFFF8::64 signed word))); guard (\<lambda>s::lifted_globals. - LONG_MAX - 1 \<le> sint (compressed_len_'' s) + ll_val (stored_len + (4::ulg) << (3::nat))); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) + ll_val (stored_len + (4::ulg) << (3::nat)) \<le> LONG_MAX); modify (compressed_len_''_update (\<lambda>a::64 signed word. a + UCAST(addr_bitsize \<rightarrow> 64 signed) (stored_len + (4::ulg) << (3::nat)))); copy_block' (u32_of_long (word_of_int buf)) (u32_of_ulg stored_len) 1 })"

definition fb_static :: "int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "fb_static eof = (do { guard (\<lambda>s::lifted_globals. 0 \<le> (2147483650::int) + eof); guard (\<lambda>s::lifted_globals. eof \<le> (2147483645::int)); ret::unit \<leftarrow> send_bits' ((2::int) + eof) (3::int); ret::unit \<leftarrow> compress_block' (634::int) (922::int); guard (\<lambda>s::lifted_globals. - LONG_MAX - 1 \<le> sint (compressed_len_'' s) + ll3_val (static_len_'' s)); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) + ll3_val (static_len_'' s) \<le> LONG_MAX); modify (\<lambda>s::lifted_globals. compressed_len_''_update (\<lambda>a::64 signed word. a + ll3 (static_len_'' s)) s) })"

definition fb_dyn :: "int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "fb_dyn eof max_blindex = (do { guard (\<lambda>s::lifted_globals. 0 \<le> (2147483652::int) + eof); guard (\<lambda>s::lifted_globals. eof \<le> (2147483643::int)); ret::unit \<leftarrow> send_bits' ((4::int) + eof) (3::int); guard (\<lambda>s::lifted_globals. 0 \<le> (2147483649::int) + sint (max_code_C (descs_'' s.[0]))); guard (\<lambda>s::lifted_globals. sint (max_code_C (descs_'' s.[0])) < INT_MAX); guard (\<lambda>s::lifted_globals. 0 \<le> (2147483649::int) + sint (max_code_C (descs_'' s.[1]))); guard (\<lambda>s::lifted_globals. sint (max_code_C (descs_'' s.[1])) < INT_MAX); guard (\<lambda>s::lifted_globals. 0 \<le> (2147483649::int) + max_blindex); guard (\<lambda>s::lifted_globals. max_blindex < INT_MAX); lcodes::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (max_code_C (descs_'' s.[0]) + 1)); dcodes::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (max_code_C (descs_'' s.[1]) + 1)); ret::unit \<leftarrow> send_all_trees' lcodes dcodes (max_blindex + 1); ret::unit \<leftarrow> compress_block' 0 (573::int); guard (\<lambda>s::lifted_globals. - LONG_MAX - 1 \<le> sint (compressed_len_'' s) + ll3_val (opt_len_'' s)); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) + ll3_val (opt_len_'' s) \<le> LONG_MAX); modify (\<lambda>s::lifted_globals. compressed_len_''_update (\<lambda>a::64 signed word. a + ll3 (opt_len_'' s)) s) })"

definition fb_pad :: "int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "fb_pad buf = do { guard (\<lambda>s::lifted_globals. - 1 \<le> INT_MAX); ret::unit \<leftarrow> send_bits' 0 (3::int); guard (\<lambda>s::lifted_globals. 0 \<le> (9223372036854775815::int) + sint (compressed_len_'' s + (3::64 signed word))); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s + (3::64 signed word)) \<le> (9223372036854775800::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (9223372036854775811::int) + sint (compressed_len_'' s)); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) \<le> (9223372036854775804::int)); modify (compressed_len_''_update (\<lambda>a::64 signed word. (0xA::64 signed word) + a && (0xFFFFFFFFFFFFFFF8::64 signed word))); copy_block' (u32_of_long (word_of_int buf)) 0 1 }"

definition fb_tail :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int, lifted_globals) res_monad" where
  "fb_tail buf pad eof = do { ret::unit \<leftarrow> init_block'; ret::unit \<leftarrow> condition (\<lambda>s::lifted_globals. eof \<noteq> 0) (do { ret::unit \<leftarrow> bi_windup'; guard (\<lambda>s::lifted_globals. 0 \<le> (9223372036854775815::int) + sint (compressed_len_'' s)); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) \<le> (9223372036854775800::int)); modify (compressed_len_''_update (\<lambda>a::64 signed word. a + (7::64 signed word))) }) (do { ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. pad \<noteq> 0) (do { guard (\<lambda>s::lifted_globals. - LONG_MAX - 1 \<le> sint (compressed_len_'' s) smod (8::int)); guard (\<lambda>s::lifted_globals. sint (compressed_len_'' s) smod (8::int) \<le> LONG_MAX); gets (\<lambda>s::lifted_globals. if compressed_len_'' s smod (8::64 signed word) \<noteq> 0 then 1 else 0) }) (return 0); unless (ret = 0) (fb_pad buf) }); guard (\<lambda>s::lifted_globals. 0 \<le>s compressed_len_'' s); gets (\<lambda>s::lifted_globals. sint (compressed_len_'' s >> (3::nat))) }"

lemma flush_block'_split: "flush_block' buf stored_len pad eof = do {
  guard (\<lambda>s::lifted_globals. last_flags_'' s < (0x1000::32 word));
  modify (\<lambda>s::lifted_globals. flag_buf_''_update (\<lambda>a::8 word[4096]. Arrays.update a (unat (last_flags_'' s)) (flags_'' s)) s);
  ret::unit \<leftarrow> build_tree' 0;
  ret::unit \<leftarrow> build_tree' 1;
  max_blindex::int \<leftarrow> build_bl_tree';
  opt_lenb::ulg \<leftarrow> gets (\<lambda>s::lifted_globals. (0xA::ulg) + opt_len_'' s >> (3::nat));
  static_lenb::ulg \<leftarrow> gets (\<lambda>s::lifted_globals. (0xA::ulg) + static_len_'' s >> (3::nat));
  opt_lenb::ulg \<leftarrow> return (if static_lenb \<le> opt_lenb then static_lenb else opt_lenb);
  ret::unit \<leftarrow> condition (\<lambda>s::lifted_globals. stored_len + (4::ulg) \<le> opt_lenb \<and> buf \<noteq> - 1)
    (fb_stored buf stored_len eof)
    (condition (\<lambda>s::lifted_globals. static_lenb = opt_lenb) (fb_static eof) (fb_dyn eof max_blindex));
  fb_tail buf pad eof
}"
  unfolding flush_block'_def fb_stored_def fb_static_def fb_dyn_def fb_tail_def fb_pad_def by (rule refl)

lemma cl_plus:
  fixes x :: "64 signed word"
  assumes "0 \<le> sint x" "sint x \<le> 2 ^ 63 - 2 ^ 41" "0 \<le> c" "c \<le> 2 ^ 40"
  shows "sint (x + word_of_int c) = sint x + c"
  by (rule sint64_add) (use assms in simp_all)

lemma cl_round:
  fixes x :: "64 signed word"
  assumes a: "0 \<le> sint x" "sint x \<le> 2 ^ 63 - 2 ^ 41"
  shows "0 \<le> sint (0xA + x && 0xFFFFFFFFFFFFFFF8)" "sint (0xA + x && 0xFFFFFFFFFFFFFFF8) \<le> sint x + 10"
proof -
  define y where "y = 0xA + x"
  have sy: "sint y = sint x + 10"
    using cl_plus[OF a, of 10] unfolding y_def by (simp add: add.commute)
  have nm: "\<not> msb y"
    using sy a by (simp add: word_msb_sint)
  have nm2: "\<not> msb (y && 0xFFFFFFFFFFFFFFF8)"
    using nm by (simp add: msb_word_iff_bit bit_simps)
  have e1: "sint (y && 0xFFFFFFFFFFFFFFF8) = uint (y && 0xFFFFFFFFFFFFFFF8)"
    by (rule sint_eq_uint[OF nm2])
  have e2: "sint y = uint y"
    by (rule sint_eq_uint[OF nm])
  have le: "uint (y && 0xFFFFFFFFFFFFFFF8) \<le> uint y"
    using word_and_le2[of y "0xFFFFFFFFFFFFFFF8"] by (simp add: word_le_def)
  show "0 \<le> sint (0xA + x && 0xFFFFFFFFFFFFFFF8)"
    unfolding y_def[symmetric] e1 by simp
  show "sint (0xA + x && 0xFFFFFFFFFFFFFFF8) \<le> sint x + 10"
    unfolding y_def[symmetric] e1 using le e2 sy by simp
qed

lemma cl_addu:
  fixes x :: "64 signed word" and v :: ulg
  assumes "0 \<le> sint x" "sint x \<le> 2 ^ 63 - 2 ^ 41" and u: "uint v < 2 ^ 32"
  shows "sint (x + UCAST(addr_bitsize \<rightarrow> 64 signed) v) = sint x + uint v"
proof -
  have "UCAST(addr_bitsize \<rightarrow> 64 signed) v = word_of_int (uint v)"
    by (rule ucast_eq)
  then show ?thesis
    using cl_plus[OF assms(1,2), of "uint v"] u by simp
qed

lemma lsb3: "fin < 2 \<Longrightarrow> lsb_bits 3 (fin + 2 * ty) = lsb_bits 1 fin @ lsb_bits 2 ty"
proof -
  assume f: "fin < 2"
  have "lsb_bits 3 (fin + 2 * ty) = odd (fin + 2 * ty) # lsb_bits 2 ((fin + 2 * ty) div 2)"
    using lsb_bits_Suc[of 2 "fin + 2 * ty"] by simp
  moreover have "(fin + 2 * ty) div 2 = ty"
    using f by simp
  moreover have "lsb_bits 1 fin = [odd fin]"
    using lsb_bits_Suc[of 0 fin] by (simp add: lsb_bits_def)
  ultimately show ?thesis
    by simp
qed

definition cerase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "cerase y = (berase y)\<lparr>compressed_len_'' := 0\<rparr>"

definition cframe :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "cframe s t \<longleftrightarrow> cerase t = cerase s \<and>
     (\<forall>p. \<not> in_buf (outbuf_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow>
        heap_w8 t p = heap_w8 s p)"

lemma cerase_cl [simp]: "cerase (compressed_len_''_update f y) = cerase y"
  by (simp add: cerase_def berase_def)

lemma bframe_cframe: "bframe s t \<Longrightarrow> cframe s t"
  unfolding bframe_def cframe_def cerase_def by simp

lemma cframe_cl [simp]: "cframe s (compressed_len_''_update f t) = cframe s t"
  "cframe (compressed_len_''_update f s) t = cframe s t"
  unfolding cframe_def by simp_all

lemma cerase_sel:
  assumes "cerase t = cerase s"
  shows "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
proof -
  have "outbuf_'' (cerase t) = outbuf_'' (cerase s)" "dst_'' (cerase t) = dst_'' (cerase s)"
    "dst_cap_'' (cerase t) = dst_cap_'' (cerase s)"
    using assms by simp_all
  then show "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    by (simp_all add: cerase_def berase_def)
qed

lemma cframe_trans: "cframe s u \<Longrightarrow> cframe u t \<Longrightarrow> cframe s t"
  unfolding cframe_def using cerase_sel by (metis (no_types, lifting))

lemma bw_ok_cl [simp]: "bw_ok B (compressed_len_''_update f t) = bw_ok B t"
  by (simp add: bw_ok_def ob_ok_def obr_def pend_def dst_hold_def)

lemma omem_ok_cl [simp]: "omem_ok (compressed_len_''_update f t) = omem_ok t"
  by (simp add: omem_ok_def valid_buf_def)

lemma win_cl [simp]: "win_ok (compressed_len_''_update f t) b n = win_ok t b n"
  "wbytes (compressed_len_''_update f t) b n = wbytes t b n"
  by (simp_all add: win_ok_def wbytes_def)

lemma bframe_cl_eq: "bframe s t \<Longrightarrow> compressed_len_'' t = compressed_len_'' s"
proof -
  assume "bframe s t"
  then have "compressed_len_'' (berase t) = compressed_len_'' (berase s)"
    unfolding bframe_def by simp
  then show ?thesis
    by (simp add: berase_def)
qed

theorem fb_stored_correct:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s" and e: "0 \<le> eof" "eof \<le> 1"
    and w: "win_ok s (nat buf) (unat sl)" and b0: "0 \<le> buf" and bn: "nat buf + unat sl < 2 ^ 32"
    and n16: "unat sl < 65536" and c: "0 \<le> sint (compressed_len_'' s)" "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 42"
  shows "fb_stored buf sl eof \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ blk_bits (length B) (nat eof) (Stored (wbytes s (nat buf) (unat sl)))) t \<and> cframe s t \<and> omem_ok t \<and>
    0 \<le> sint (compressed_len_'' t) \<and> sint (compressed_len_'' t) \<le> sint (compressed_len_'' s) + 8 * uint sl + 42\<rbrace>"
  unfolding fb_stored_def
  apply runs_to_vcg
  subgoal using e by (simp add: INT_MAX_def)
  subgoal using e by (simp add: INT_MAX_def)
  apply (rule runs_to_weaken[OF send_bits'_correct[OF bw m]])
  subgoal using e by simp
  subgoal using e by simp
  subgoal by simp
  subgoal by simp
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for t1
  proof -
    have bw1: "bw_ok (B @ lsb_bits 3 (nat eof)) t1" and f1: "bframe s t1" and m1: "omem_ok t1"
      using p by simp_all
    have cl1: "compressed_len_'' t1 = compressed_len_'' s"
      by (rule bframe_cl_eq[OF f1])
    define x where "x = compressed_len_'' t1"
    have x0: "0 \<le> sint x" and x1: "sint x \<le> 2 ^ 63 - 2 ^ 41"
      using c unfolding x_def cl1 by simp_all
    have s3: "sint (x + 3) = sint x + 3"
      using cl_plus[OF x0 x1, of 3] by simp
    have r0: "0 \<le> sint (0xA + x && 0xFFFFFFFFFFFFFFF8)" and r1: "sint (0xA + x && 0xFFFFFFFFFFFFFFF8) \<le> sint x + 10"
      using cl_round[OF x0 x1] by simp_all
    have u4: "unat (sl + 4) = unat sl + 4"
      using n16 by (subst unat_add_lem[THEN iffD1]) simp_all
    have u8: "unat (sl + 4 << 3) = 8 * (unat sl + 4)"
    proof -
      have e: "sl + 4 << 3 = (sl + 4) * 8"
        by (simp add: shiftl_t2n mult.commute)
      have "unat ((sl + 4) * 8) = unat (sl + 4) * unat (8 :: ulg)"
        using u4 n16 by (intro unat_mult_lem[THEN iffD1]) simp
      then show ?thesis
        unfolding e using u4 by simp
    qed
    have u: "uint (sl + 4 << 3) < 2 ^ 32"
    proof -
      have e1: "uint (sl + 4 << 3) = int (unat (sl + 4 << 3))"
        by (rule uint_nat)
      have "8 * (unat sl + 4) < (2::nat) ^ 32"
        using n16 by simp
      then have "int (8 * (unat sl + 4)) < int (2 ^ 32)"
        by (simp only: of_nat_less_iff)
      then show ?thesis
        unfolding e1 u8 by simp
    qed
    have lv: "ll_val (sl + 4 << 3) = uint (sl + 4 << 3)"
      using u by (intro ll_val_eq) simp
    have r2: "sint (0xA + x && 0xFFFFFFFFFFFFFFF8) \<le> 2 ^ 63 - 2 ^ 41"
      using r1 c unfolding x_def cl1 by simp
    have sa: "sint ((0xA + x && 0xFFFFFFFFFFFFFFF8) + UCAST(addr_bitsize \<rightarrow> 64 signed) (sl + 4 << 3)) =
        sint (0xA + x && 0xFFFFFFFFFFFFFFF8) + uint (sl + 4 << 3)"
      by (rule cl_addu[OF r0 r2 u])
    define t2 where "t2 = compressed_len_''_update ((\<lambda>a. a + UCAST(addr_bitsize \<rightarrow> 64 signed) (sl + 4 << 3)) \<circ> (\<lambda>a. 0xA + a && 0xFFFFFFFFFFFFFFF8)) t1"
    have cl2: "compressed_len_'' t2 = (0xA + x && 0xFFFFFFFFFFFFFFF8) + UCAST(addr_bitsize \<rightarrow> 64 signed) (sl + 4 << 3)"
      unfolding t2_def x_def by simp
    have bw2: "bw_ok (B @ lsb_bits 3 (nat eof)) t2" and m2: "omem_ok t2"
      unfolding t2_def using bw1 m1 by simp_all
    have w2: "win_ok t2 (nat buf) (unat sl)" and wb2: "wbytes t2 (nat buf) (unat sl) = wbytes s (nat buf) (unat sl)"
      unfolding t2_def using bframe_win[OF f1 w] by simp_all
    have ub: "unat (u32_of_long (word_of_int buf) :: 32 word) = nat buf"
      using b0 bn by (intro unat_u32_of_long) simp_all
    have ln: "unat (u32_of_ulg sl :: 32 word) = unat sl"
      using n16 by (intro unat_u32_of_ulg) simp
    have hdr: "lsb_bits 3 (nat eof) = lsb_bits 1 (nat eof) @ lsb_bits 2 0"
      using lsb3[of "nat eof" 0] e by simp
    show ?thesis
      apply runs_to_vcg
      subgoal using s3 x0 x1 unfolding x_def by simp
      subgoal using s3 x0 x1 unfolding x_def by simp
      subgoal using x0 x1 unfolding x_def by simp
      subgoal using x0 x1 unfolding x_def by simp
      subgoal using r0 u lv uint_ge_0[of "sl + 4 << 3"] unfolding x_def LONG_MAX_def by linarith
      subgoal using r2 u lv unfolding x_def by (simp add: LONG_MAX_def)
      apply (fold t2_def)
      apply (rule runs_to_weaken[OF copy_block'_correct[OF bw2 m2 w2 bn n16 ub ln]])
      apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for t3
      proof -
        have bw3: "bw_ok ((B @ lsb_bits 3 (nat eof)) @ enc_stored (length B + 3) (wbytes s (nat buf) (unat sl))) t3"
          and f3: "bframe t2 t3" and m3: "omem_ok t3"
          using q wb2 by simp_all
        have cl3: "compressed_len_'' t3 = compressed_len_'' t2"
          by (rule bframe_cl_eq[OF f3])
        have u8i: "uint (sl + 4 << 3) = 8 * uint sl + 32"
          unfolding uint_nat by (simp only: u8) simp
        have "bw_ok (B @ blk_bits (length B) (nat eof) (Stored (wbytes s (nat buf) (unat sl)))) t3"
          using bw3 unfolding blk_bits_def hdr by simp
        moreover have "cframe s t3"
        proof -
          have "cframe s t1"
            by (rule bframe_cframe[OF f1])
          then have "cframe s t2"
            unfolding t2_def by simp
          then show ?thesis
            using cframe_trans bframe_cframe[OF f3] by blast
        qed
        moreover have "0 \<le> sint (compressed_len_'' t3)" "sint (compressed_len_'' t3) \<le> sint (compressed_len_'' s) + 8 * uint sl + 42"
          unfolding cl3 cl2 sa using r0 r1 u u8i unfolding x_def cl1 by simp_all
        ultimately show ?thesis
          using m3 by simp
      qed
      done
  qed
  done

text \<open>The empty stored block that \<open>flush_block\<close> appends to pad the output to a byte boundary
  (\<open>--rsyncable\<close>).\<close>

theorem fb_pad_correct:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s"
    and c: "0 \<le> sint (compressed_len_'' s)" "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 41"
  shows "fb_pad buf \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ blk_bits (length B) 0 (Stored [])) t \<and>
    cframe s t \<and> omem_ok t \<and> 0 \<le> sint (compressed_len_'' t) \<and>
    sint (compressed_len_'' t) \<le> sint (compressed_len_'' s) + 10\<rbrace>"
  unfolding fb_pad_def
  apply runs_to_vcg
  subgoal by (simp add: INT_MAX_def)
  apply (rule runs_to_weaken[OF send_bits'_correct[OF bw m]])
  subgoal by simp
  subgoal by simp
  subgoal by simp
  subgoal by simp
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for t1
  proof -
    have bw1: "bw_ok (B @ lsb_bits 3 0) t1" and f1: "bframe s t1" and m1: "omem_ok t1"
      using p by simp_all
    have cl1: "compressed_len_'' t1 = compressed_len_'' s"
      by (rule bframe_cl_eq[OF f1])
    define x where "x = compressed_len_'' t1"
    have x0: "0 \<le> sint x" and x1: "sint x \<le> 2 ^ 63 - 2 ^ 41"
      using c unfolding x_def cl1 by simp_all
    have s3: "sint (x + 3) = sint x + 3"
      using cl_plus[OF x0 x1, of 3] by simp
    have r0: "0 \<le> sint (0xA + x && 0xFFFFFFFFFFFFFFF8)" and r1: "sint (0xA + x && 0xFFFFFFFFFFFFFFF8) \<le> sint x + 10"
      using cl_round[OF x0 x1] by simp_all
    define t2 where "t2 = compressed_len_''_update (\<lambda>a. 0xA + a && 0xFFFFFFFFFFFFFFF8) t1"
    have bw2: "bw_ok (B @ lsb_bits 3 0) t2" and m2: "omem_ok t2"
      unfolding t2_def using bw1 m1 by simp_all
    define b where "b = unat (u32_of_long (word_of_int buf) :: 32 word)"
    have w2: "win_ok t2 b 0"
      by (simp add: win_ok_def)
    have bn: "b + 0 < 2 ^ 32"
      unfolding b_def using unat_lt2p[of "u32_of_long (word_of_int buf) :: 32 word"] by simp
    have hdr: "lsb_bits 3 0 = lsb_bits 1 0 @ lsb_bits 2 0"
      using lsb3[of 0 0] by simp
    show ?thesis
      apply runs_to_vcg
      subgoal using s3 x0 x1 unfolding x_def by simp
      subgoal using s3 x0 x1 unfolding x_def by simp
      subgoal using x0 x1 unfolding x_def by simp
      subgoal using x0 x1 unfolding x_def by simp
      apply (fold t2_def)
      apply (rule runs_to_weaken[OF copy_block'_correct[OF bw2 m2 w2 bn _ b_def[symmetric], of 0]])
      subgoal by simp
      subgoal by simp
      apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for t3
      proof -
        have bw3: "bw_ok ((B @ lsb_bits 3 0) @ enc_stored (length B + 3) []) t3"
          and f3: "bframe t2 t3" and m3: "omem_ok t3"
          using q by (simp_all add: wbytes_def)
        have cl3: "compressed_len_'' t3 = 0xA + x && 0xFFFFFFFFFFFFFFF8"
          using bframe_cl_eq[OF f3] unfolding t2_def x_def by simp
        have "bw_ok (B @ blk_bits (length B) 0 (Stored [])) t3"
          using bw3 unfolding blk_bits_def hdr by simp
        moreover have "cframe s t3"
        proof -
          have "cframe s t1"
            by (rule bframe_cframe[OF f1])
          then have "cframe s t2"
            unfolding t2_def by simp
          then show ?thesis
            using cframe_trans bframe_cframe[OF f3] by blast
        qed
        ultimately show ?thesis
          using m3 r0 r1 unfolding cl3 x_def cl1 by simp
      qed
      done
  qed
  done

lemma tok_bframe:
  assumes f: "bframe s t" and k: "\<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k)"
    "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)"
  shows "tok t k = tok s k"
proof -
  note sel = bframe_sel[OF f]
  have fbe: "fbit t = fbit s"
    by (rule ext) (simp add: fbit_def sel)
  have fb: "fbit t j = fbit s j" for j
    unfolding fbe ..
  have mc: "mc t j = mc s j" for j
    unfolding mc_def fbe ..
  have h: "heap_w8 t (inbuf_'' s +\<^sub>p int k) = heap_w8 s (inbuf_'' s +\<^sub>p int k)"
    using f k unfolding bframe_def by blast
  show ?thesis
    unfolding tok_def fb mc sel h by simp
qed

lemma cb_pre_bframe:
  assumes f: "bframe s t" and p: "cb_pre lt dt a b s"
  shows "cb_pre lt dt a b t" "buf_toks t (unat (last_lit_'' t)) = buf_toks s (unat (last_lit_'' s))"
proof -
  note sel = bframe_sel[OF f]
  have e: "berase t = berase s"
    using f unfolding bframe_def by blast
  note sel2 = berase_sel[OF e]
  have mem: "\<forall>k < unat (last_lit_'' s). IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)"
    using p unfolding cb_pre_def by (elim conjE) assumption
  have tk: "\<forall>k < unat (last_lit_'' s). tok t k = tok s k"
    using tok_bframe[OF f] mem by blast
  have fbe: "fbit t = fbit s"
    by (rule ext) (simp add: fbit_def sel)
  have fb: "fbit t j = fbit s j" for j
    unfolding fbe ..
  have mc: "mc t j = mc s j" for j
    unfolding mc_def fbe ..
  show "buf_toks t (unat (last_lit_'' t)) = buf_toks s (unat (last_lit_'' s))"
    unfolding buf_toks_def sel using tk by simp
  show "cb_pre lt dt a b t"
    using p tk unfolding cb_pre_def tables_ok_bframe[OF f] etabs_ok_bframe[OF f] tree_ok_bframe[OF f] sel sel2 fb mc
    by (timed 30 \<open>simp\<close>)
qed

lemma bframe_descs: "bframe s t \<Longrightarrow> descs_'' t = descs_'' s"
proof -
  assume "bframe s t"
  then have "descs_'' (berase t) = descs_'' (berase s)"
    unfolding bframe_def by simp
  then show ?thesis
    by (simp add: berase_def)
qed

lemma bframe_lens: "bframe s t \<Longrightarrow> opt_len_'' t = opt_len_'' s \<and> static_len_'' t = static_len_'' s"
proof -
  assume "bframe s t"
  then have "opt_len_'' (berase t) = opt_len_'' (berase s)" "static_len_'' (berase t) = static_len_'' (berase s)"
    unfolding bframe_def by simp_all
  then show ?thesis
    by (simp add: berase_def)
qed

theorem fb_static_correct:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s" and e: "0 \<le> eof" "eof \<le> 1"
    and pre: "cb_pre fixed_lit_lens fixed_dist_lens 634 922 s"
    and c: "0 \<le> sint (compressed_len_'' s)" "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 42"
    and ol: "uint (static_len_'' s) < 2 ^ 30"
  shows "fb_static eof \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ blk_bits (length B) (nat eof) (Fixed (buf_toks s (unat (last_lit_'' s))))) t \<and> cframe s t \<and> omem_ok t \<and>
    0 \<le> sint (compressed_len_'' t) \<and> sint (compressed_len_'' t) = sint (compressed_len_'' s) + uint (static_len_'' s) + 3\<rbrace>"
  unfolding fb_static_def
  apply runs_to_vcg
  subgoal using e by simp
  subgoal using e by simp
  apply (rule runs_to_weaken[OF send_bits'_correct[OF bw m]])
  subgoal using e by simp
  subgoal using e by simp
  subgoal by simp
  subgoal by simp
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for t1
  proof -
    have bw1: "bw_ok (B @ lsb_bits 3 (nat (2 + eof))) t1" and f1: "bframe s t1" and m1: "omem_ok t1"
      using p by simp_all
    have pre1: "cb_pre fixed_lit_lens fixed_dist_lens 634 922 t1"
      and tk1: "buf_toks t1 (unat (last_lit_'' t1)) = buf_toks s (unat (last_lit_'' s))"
      using cb_pre_bframe[OF f1 pre] by simp_all
    have hdr: "lsb_bits 3 (nat (2 + eof)) = lsb_bits 1 (nat eof) @ lsb_bits 2 1"
      using lsb3[of "nat eof" 1] e by (simp add: nat_add_distrib)
    show ?thesis
      apply (rule runs_to_bind, rule runs_to_weaken[OF compress_block'_correct[OF bw1 m1 pre1]])
      apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for t2
      proof -
        have bw2: "bw_ok ((B @ lsb_bits 3 (nat (2 + eof))) @ enc_codes fixed_lit_lens fixed_dist_lens (buf_toks s (unat (last_lit_'' s)))) t2"
          and f2: "bframe t1 t2" and m2: "omem_ok t2"
          using q tk1 by simp_all
        have cl2: "compressed_len_'' t2 = compressed_len_'' s"
          using bframe_cl_eq[OF f2] bframe_cl_eq[OF f1] by simp
        define x where "x = compressed_len_'' s"
        have x0: "0 \<le> sint x" and x1: "sint x \<le> 2 ^ 63 - 2 ^ 41"
          using c unfolding x_def by simp_all
        have vs: "static_len_'' t2 = static_len_'' s"
          using bframe_lens[OF f2] bframe_lens[OF f1] by simp
        define v where "v = static_len_'' t2"
        have v30: "uint v < 2 ^ 30"
          using ol unfolding v_def vs .
        have l3: "ll3 v = word_of_int (uint v + 3)" and lv: "ll3_val v = uint v + 3"
          using ll3_eq[OF v30] by simp_all
        have u: "uint v + 3 < 2 ^ 32"
          using v30 by simp
        have sa: "sint (x + ll3 v) = sint x + (uint v + 3)"
          unfolding l3 using cl_plus[OF x0 x1, of "uint v + 3"] u by simp
        have fr: "cframe s t2"
          using bframe_cframe[OF bframe_trans[OF f1 f2]] .
        show ?thesis
          apply runs_to_vcg
          subgoal using x0 u lv uint_ge_0[of v] unfolding cl2 x_def[symmetric] v_def[symmetric] LONG_MAX_def by linarith
          subgoal using x1 u lv unfolding cl2 x_def[symmetric] v_def[symmetric] LONG_MAX_def by simp
          subgoal using bw2 unfolding blk_bits_def hdr by simp
          subgoal using fr by simp
          subgoal using m2 by simp
          subgoal using sa x0 uint_ge_0[of v] unfolding cl2 x_def[symmetric] v_def[symmetric] by simp
          subgoal using sa vs unfolding cl2 x_def[symmetric] v_def[symmetric] by simp
          done
      qed
      done
  qed
  done

theorem fb_dyn_correct:
  fixes s :: lifted_globals and lc dc mbi :: int
  defines "lt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[k]))) [0..<nat lc]"
    and "dt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[573 + k]))) [0..<nat dc]"
    and "bt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[952 + k]))) [0..<19]"
  assumes bw: "bw_ok B s" and m: "omem_ok s" and e: "0 \<le> eof" "eof \<le> 1"
    and c: "0 \<le> sint (compressed_len_'' s)" "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 42"
    and ol: "uint (opt_len_'' s) < 2 ^ 30"
    and lcd: "sint (max_code_C (descs_'' s.[0])) + 1 = lc" "sint (max_code_C (descs_'' s.[1])) + 1 = dc"
    and lc: "257 \<le> lc" "lc \<le> 286" and dc: "1 \<le> dc" "dc \<le> 30" and mb: "3 \<le> mbi" "mbi \<le> 18"
    and lL: "\<forall>x \<in> set lt. x < 16" and lD: "\<forall>x \<in> set dt. x < 16"
    and gL: "unat (len_C (trees_'' s.[nat lc])) = 65535" and gD: "unat (len_C (trees_'' s.[573 + nat dc])) = 65535"
    and b8: "\<forall>x \<in> set bt. x < 8" and trb: "tree_ok bt 952 s"
    and vi: "\<forall>it \<in> set (rle lt @ rle dt). bt ! fst it \<noteq> 0"
    and pre: "cb_pre lt dt 0 573 s"
  shows "fb_dyn eof mbi \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ blk_bits (length B) (nat eof) (Dyn (nat (mbi + 1)) bt lt dt (rle lt @ rle dt)
      (buf_toks s (unat (last_lit_'' s))))) t \<and> cframe s t \<and> omem_ok t \<and>
    0 \<le> sint (compressed_len_'' t) \<and> sint (compressed_len_'' t) = sint (compressed_len_'' s) + uint (opt_len_'' s) + 3\<rbrace>"
  unfolding fb_dyn_def
  apply runs_to_vcg
  subgoal using e by simp
  subgoal using e by simp
  apply (rule runs_to_weaken[OF send_bits'_correct[OF bw m]])
  subgoal using e by simp
  subgoal using e by simp
  subgoal by simp
  subgoal by simp
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for t1
  proof -
    have bw1: "bw_ok (B @ lsb_bits 3 (nat (4 + eof))) t1" and f1: "bframe s t1" and m1: "omem_ok t1"
      using p by simp_all
    have d1: "descs_'' t1 = descs_'' s"
      by (rule bframe_descs[OF f1])
    have tr1: "trees_'' t1 = trees_'' s"
      using bframe_sel(1)[OF f1] .
    have sL: "sint (max_code_C (descs_'' t1.[0]) + 1) = lc"
      unfolding d1 using sint_add_small[of "max_code_C (descs_'' s.[0])" 1] lcd lc by simp
    have sD: "sint (max_code_C (descs_'' t1.[Suc 0]) + 1) = dc"
      unfolding d1 using sint_add_small[of "max_code_C (descs_'' s.[1])" 1] lcd dc by simp
    have trb1: "tree_ok bt 952 t1"
      using trb tree_ok_bframe[OF f1] by simp
    have hdr: "lsb_bits 3 (nat (4 + eof)) = lsb_bits 1 (nat eof) @ lsb_bits 2 2"
      using lsb3[of "nat eof" 2] e by (simp add: nat_add_distrib add.commute)
    note SAT = send_all_trees'_correct[of lc dc "mbi + 1" t1, unfolded tr1, folded lt_def dt_def bt_def,
      OF lc dc _ _ lL lD gL gD b8 trb1 vi bw1 m1]
    show ?thesis
      apply runs_to_vcg
      subgoal using lcd lc unfolding d1 by (simp add: INT_MAX_def)
      subgoal using lcd lc unfolding d1 by (simp add: INT_MAX_def)
      subgoal using lcd dc unfolding d1 by (simp add: INT_MAX_def)
      subgoal using lcd dc unfolding d1 by (simp add: INT_MAX_def)
      subgoal using mb by (simp add: INT_MAX_def)
      subgoal using mb by (simp add: INT_MAX_def)
      unfolding sL sD
      apply (rule runs_to_weaken[OF SAT])
      subgoal using mb by simp
      subgoal using mb by simp
      apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for t2
      proof -
        have bw2: "bw_ok ((B @ lsb_bits 3 (nat (4 + eof))) @ dyn_bits (nat (mbi + 1)) bt lt dt (rle lt @ rle dt)) t2"
          and f2: "bframe t1 t2" and m2: "omem_ok t2"
          using q by simp_all
        have f12: "bframe s t2"
          using bframe_trans[OF f1 f2] .
        have pre2: "cb_pre lt dt 0 573 t2"
          and tk2: "buf_toks t2 (unat (last_lit_'' t2)) = buf_toks s (unat (last_lit_'' s))"
          using cb_pre_bframe[OF f12 pre] by simp_all
        show ?thesis
          apply (rule runs_to_bind, rule runs_to_weaken[OF compress_block'_correct[OF bw2 m2 pre2]])
          apply (timed 20 \<open>clarsimp\<close>)
          subgoal premises r for t3
          proof -
            have bw3: "bw_ok (((B @ lsb_bits 3 (nat (4 + eof))) @ dyn_bits (nat (mbi + 1)) bt lt dt (rle lt @ rle dt)) @
                enc_codes lt dt (buf_toks s (unat (last_lit_'' s)))) t3"
              and f3: "bframe t2 t3" and m3: "omem_ok t3"
              using r tk2 by simp_all
            have cl3: "compressed_len_'' t3 = compressed_len_'' s"
              using bframe_cl_eq[OF f3] bframe_cl_eq[OF f12] by simp
            define x where "x = compressed_len_'' s"
            have x0: "0 \<le> sint x" and x1: "sint x \<le> 2 ^ 63 - 2 ^ 41"
              using c unfolding x_def by simp_all
            have vs: "opt_len_'' t3 = opt_len_'' s"
              using bframe_lens[OF f3] bframe_lens[OF f12] by simp
            define v where "v = opt_len_'' t3"
            have v30: "uint v < 2 ^ 30"
              using ol unfolding v_def vs .
            have l3: "ll3 v = word_of_int (uint v + 3)" and lv: "ll3_val v = uint v + 3"
              using ll3_eq[OF v30] by simp_all
            have u: "uint v + 3 < 2 ^ 32"
              using v30 by simp
            have sa: "sint (x + ll3 v) = sint x + (uint v + 3)"
              unfolding l3 using cl_plus[OF x0 x1, of "uint v + 3"] u by simp
            have fr: "cframe s t3"
              using bframe_cframe[OF bframe_trans[OF f12 f3]] .
            show ?thesis
              apply runs_to_vcg
              subgoal using x0 u lv uint_ge_0[of v] unfolding cl3 x_def[symmetric] v_def[symmetric] LONG_MAX_def by linarith
              subgoal using x1 u lv unfolding cl3 x_def[symmetric] v_def[symmetric] LONG_MAX_def by simp
              subgoal using bw3 unfolding blk_bits_def hdr by simp
              subgoal using fr by simp
              subgoal using m3 by simp
              subgoal using sa x0 uint_ge_0[of v] unfolding cl3 x_def[symmetric] v_def[symmetric] by simp
              subgoal using sa vs unfolding cl3 x_def[symmetric] v_def[symmetric] by simp
              done
          qed
          done
      qed
      done
  qed
  done

subsection \<open>Frames for the compressor loop\<close>

text \<open>The state components that \<open>flush_block\<close> leaves alone and the LZ77 loop relies on.\<close>

definition lz_sel :: "lifted_globals \<Rightarrow> _" where
  "lz_sel y = ((window_'' y, prev_'' y, inbuf_'' y, d_buf_'' y, outbuf_'' y, dst_'' y, dst_cap_'' y),
     (src_'' y, src_len_'' y, src_pos_'' y, crc_'' y, bytes_in_'' y),
     (strstart_'' y, lookahead_'' y, block_start_'' y, match_start_'' y, prev_length_'' y, ins_h_'' y, eofile_'' y),
     heap_w16 y, (\<lambda>p. IS_VALID(8 word) y p), (\<lambda>p. IS_VALID(16 word) y p),
     (length_code_'' y, dist_code_'' y, base_length_'' y, base_dist_'' y), heap_w32 y, (\<lambda>p. IS_VALID(32 word) y p),
     (rsync_'' y, rsync_chunk_end_'' y))"

definition dframe :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dframe s t \<longleftrightarrow> lz_sel t = lz_sel s \<and>
     (\<forall>p. \<not> in_buf (outbuf_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow>
        heap_w8 t p = heap_w8 s p)"

lemma etabs_lz: "lz_sel t = lz_sel s \<Longrightarrow> etabs_ok t \<longleftrightarrow> etabs_ok s"
  by (rule etabs_ok_cong) (simp_all add: lz_sel_def fun_eq_iff)

lemma etabs_bt: "bt_erase t = bt_erase (descs_''_update f s) \<Longrightarrow> etabs_ok t \<longleftrightarrow> etabs_ok s"
proof (rule etabs_ok_cong)
  assume e: "bt_erase t = bt_erase (descs_''_update f s)"
  show "heap_w32 t = heap_w32 s"
    using arg_cong[OF e, of heap_w32] by (simp add: bt_erase_def)
  show "IS_VALID(32 word) t = IS_VALID(32 word) s"
    using arg_cong[OF e, of "\<lambda>y. IS_VALID(32 word) y"] by (simp add: bt_erase_def)
qed

lemma dframe_refl [simp]: "dframe s s"
  by (simp add: dframe_def)

lemma lz_sel_outbuf: "lz_sel t = lz_sel s \<Longrightarrow> outbuf_'' t = outbuf_'' s \<and> dst_'' t = dst_'' s \<and> dst_cap_'' t = dst_cap_'' s"
  by (simp add: lz_sel_def)

lemma dframe_trans: "dframe s u \<Longrightarrow> dframe u t \<Longrightarrow> dframe s t"
  unfolding dframe_def using lz_sel_outbuf by (metis (no_types, lifting))

lemma bframe_dframe: "bframe s t \<Longrightarrow> dframe s t"
proof -
  assume f: "bframe s t"
  then have "lz_sel (berase t) = lz_sel (berase s)"
    unfolding bframe_def by simp
  then have "lz_sel t = lz_sel s"
    by (simp add: lz_sel_def berase_def)
  then show ?thesis
    using f unfolding bframe_def dframe_def by simp
qed

lemma cframe_dframe: "cframe s t \<Longrightarrow> dframe s t"
proof -
  assume f: "cframe s t"
  then have "lz_sel (cerase t) = lz_sel (cerase s)"
    unfolding cframe_def by simp
  then have "lz_sel t = lz_sel s"
    by (simp add: lz_sel_def cerase_def berase_def)
  then show ?thesis
    using f unfolding cframe_def dframe_def by simp
qed

lemma dframe_cl [simp]: "dframe s (compressed_len_''_update f t) = dframe s t"
  by (simp add: dframe_def lz_sel_def)

lemma ib_sel:
  assumes "ib_erase t = ib_erase s"
  shows "lz_sel t = lz_sel s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "descs_'' t = descs_'' s" "flag_buf_'' t = flag_buf_'' s"
    "\<And>i. i < 991 \<Longrightarrow> len_C (trees_'' t.[i]) = len_C (trees_'' s.[i])"
    "\<And>i. i < 991 \<Longrightarrow> code_C (trees_'' t.[i]) = code_C (trees_'' s.[i])"
proof -
  have "lz_sel (ib_erase t) = lz_sel (ib_erase s)" "heap_w8 (ib_erase t) = heap_w8 (ib_erase s)"
    "outcnt_'' (ib_erase t) = outcnt_'' (ib_erase s)" "gz_dst_len_'' (ib_erase t) = gz_dst_len_'' (ib_erase s)"
    "gz_dst_overflow_'' (ib_erase t) = gz_dst_overflow_'' (ib_erase s)" "bi_buf_'' (ib_erase t) = bi_buf_'' (ib_erase s)"
    "bi_valid_'' (ib_erase t) = bi_valid_'' (ib_erase s)" "compressed_len_'' (ib_erase t) = compressed_len_'' (ib_erase s)"
    "descs_'' (ib_erase t) = descs_'' (ib_erase s)" "flag_buf_'' (ib_erase t) = flag_buf_'' (ib_erase s)"
    "trees_'' (ib_erase t) = trees_'' (ib_erase s)"
    using assms by simp_all
  then have e: "lz_sel t = lz_sel s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "descs_'' t = descs_'' s" "flag_buf_'' t = flag_buf_'' s"
    and tr: "(ARRAY i. freq_C_update (\<lambda>_. 0) (trees_'' t.[i]) :: ct_data_C[991]) = (ARRAY i. freq_C_update (\<lambda>_. 0) (trees_'' s.[i]))"
    by (simp_all add: ib_erase_def lz_sel_def)
  show "lz_sel t = lz_sel s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "descs_'' t = descs_'' s" "flag_buf_'' t = flag_buf_'' s"
    using e by simp_all
  fix i :: nat
  assume i: "i < 991"
  have q: "freq_C_update (\<lambda>_. 0) (trees_'' t.[i]) = freq_C_update (\<lambda>_. 0) (trees_'' s.[i])"
    using arg_cong[OF tr, of "\<lambda>A. A.[i]"] i by simp
  show "len_C (trees_'' t.[i]) = len_C (trees_'' s.[i])"
    using arg_cong[OF q, of len_C] by simp
  show "code_C (trees_'' t.[i]) = code_C (trees_'' s.[i])"
    using arg_cong[OF q, of code_C] by simp
qed

lemma blk_init_cl [simp]: "blk_init (compressed_len_''_update f t) = blk_init t"
  by (simp add: blk_init_def)

lemma bw_ok_sel:
  assumes "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s" "outcnt_'' t = outcnt_'' s"
    "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "heap_w8 t = heap_w8 s"
    "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
  shows "bw_ok B t = bw_ok B s"
  unfolding bw_ok_def ob_ok_def obr_def pend_def dst_hold_def assms ..

lemma omem_ok_sel:
  assumes "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
  shows "omem_ok t = omem_ok s"
  unfolding omem_ok_def valid_buf_def assms ..

lemma lz_sel_valid: "lz_sel t = lz_sel s \<Longrightarrow> IS_VALID(8 word) t p = IS_VALID(8 word) s p"
  by (simp add: lz_sel_def fun_eq_iff)

definition fbt_out :: "lifted_globals \<Rightarrow> bool list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fbt_out s B pad eof t \<longleftrightarrow>
     (bw_ok (B @ (if eof \<noteq> 0 then replicate ((8 - length B mod 8) mod 8) False else [])) t \<and>
      sint (compressed_len_'' t) = sint (compressed_len_'' s) + (if eof \<noteq> 0 then 7 else 0)) \<or>
     (eof = 0 \<and> pad \<noteq> 0 \<and> bw_ok (B @ blk_bits (length B) 0 (Stored [])) t \<and>
      0 \<le> sint (compressed_len_'' t) \<and> sint (compressed_len_'' t) \<le> sint (compressed_len_'' s) + 10)"

theorem fb_tail_correct:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s"
    and c: "0 \<le> sint (compressed_len_'' s)" "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 41"
  shows "fb_tail buf pad eof \<bullet> s \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> fbt_out s B pad eof t \<and> omem_ok t \<and>
    dframe s t \<and> blk_init t \<and> descs_'' t = descs_'' s \<and>
    (\<forall>i < 991. len_C (trees_'' t.[i]) = len_C (trees_'' s.[i]) \<and> code_C (trees_'' t.[i]) = code_C (trees_'' s.[i])) \<and>
    (\<forall>i < 991. \<not> dyn_sym i \<longrightarrow> freq_C (trees_'' t.[i]) = freq_C (trees_'' s.[i])) \<and>
    (eof \<noteq> 0 \<longrightarrow> bi_valid_'' t = 0)\<rbrace>"
  unfolding fb_tail_def
  apply (rule runs_to_bind, rule runs_to_weaken[OF init_block'_correct])
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for t1
  proof -
    have ie: "ib_erase t1 = ib_erase s"
      using p by simp
    note sel = ib_sel[OF ie]
    have ob: "outbuf_'' t1 = outbuf_'' s" "dst_'' t1 = dst_'' s" "dst_cap_'' t1 = dst_cap_'' s"
      using lz_sel_outbuf[OF sel(1)] by simp_all
    have bw1: "bw_ok B t1"
      using bw bw_ok_sel[OF ob sel(3) sel(4) sel(5) sel(2) sel(6) sel(7)] by simp
    have m1: "omem_ok t1"
      using m omem_ok_sel[OF ob lz_sel_valid[OF sel(1)]] by simp
    have bi1: "blk_init t1"
      using p unfolding blk_init_def by simp
    have fr1: "dframe s t1"
      unfolding dframe_def using sel(1,2) by simp
    have tr1: "\<forall>i < 991. len_C (trees_'' t1.[i]) = len_C (trees_'' s.[i]) \<and> code_C (trees_'' t1.[i]) = code_C (trees_'' s.[i])"
      using sel(11,12) by simp
    have fq1: "\<forall>i < 991. \<not> dyn_sym i \<longrightarrow> freq_C (trees_'' t1.[i]) = freq_C (trees_'' s.[i])"
      using p by simp
    have cl1: "compressed_len_'' t1 = compressed_len_'' s"
      using sel(8) .
    have x0: "0 \<le> sint (compressed_len_'' t1)" and x1: "sint (compressed_len_'' t1) \<le> 2 ^ 63 - 2 ^ 41"
      using c unfolding cl1 by simp_all
    show ?thesis
    proof (cases "eof = 0")
      case False
      show ?thesis
        using False
        apply simp
        apply (simp only: bind_assoc)
        apply (rule runs_to_bind, rule runs_to_weaken[OF bi_windup'_correct[OF bw1 m1]])
        apply (timed 20 \<open>clarsimp\<close>)
        subgoal premises q for t2
        proof -
          have bw2: "bw_ok (B @ replicate ((8 - length B mod 8) mod 8) False) t2" and f2: "bframe t1 t2" and m2: "omem_ok t2"
            and bv2: "bi_valid_'' t2 = 0"
            using q by simp_all
          have cl2: "compressed_len_'' t2 = compressed_len_'' s"
            using bframe_cl_eq[OF f2] cl1 by simp
          have s7: "sint (compressed_len_'' s + 7) = sint (compressed_len_'' s) + 7"
            using cl_plus[OF c, of 7] by simp
          have fr2: "dframe s t2"
            using dframe_trans[OF fr1 bframe_dframe[OF f2]] .
          have e2: "berase t2 = berase t1"
            using f2 unfolding bframe_def by blast
          have bs: "blk_init t2 \<and> descs_'' t2 = descs_'' s \<and> trees_'' t2 = trees_'' t1"
          proof -
            have "blk_init (berase t2) = blk_init (berase t1)" "descs_'' (berase t2) = descs_'' (berase t1)"
              "trees_'' (berase t2) = trees_'' (berase t1)"
              using e2 by simp_all
            then show ?thesis
              using bi1 sel(9) by (simp add: berase_def blk_init_def)
          qed
          show ?thesis
            apply runs_to_vcg
            using c bw2 m2 fr2 bs tr1 fq1 s7 bv2 False cl2 by (simp_all add: word_sle_def fbt_out_def)
        qed
        done
    next
      case e0: True
      show ?thesis
      proof (cases "pad = 0")
        case True
        show ?thesis
          using e0 True
          apply simp
          apply runs_to_vcg
          using c bw1 m1 fr1 bi1 sel(9) tr1 fq1 cl1 by (simp_all add: word_sle_def fbt_out_def)
      next
        case p1: False
        show ?thesis
          using e0 p1
          apply simp
          apply runs_to_vcg
          subgoal using smod_int_range[of 8 "sint (compressed_len_'' t1)"] by (auto simp: LONG_MAX_def)
          subgoal using smod_int_range[of 8 "sint (compressed_len_'' t1)"] by (auto simp: LONG_MAX_def)
          apply (rule runs_to_weaken[OF fb_pad_correct[OF bw1 m1 x0 x1]])
          subgoal premises q for r t3
          proof -
            have cf: "cframe t1 t3" and r: "r = Result ()"
              using q by simp_all
            have e3: "cerase t3 = cerase t1"
              using cf unfolding cframe_def by blast
            have bs: "blk_init t3 \<and> descs_'' t3 = descs_'' s \<and> trees_'' t3 = trees_'' t1"
            proof -
              have "blk_init (cerase t3) = blk_init (cerase t1)" "descs_'' (cerase t3) = descs_'' (cerase t1)"
                "trees_'' (cerase t3) = trees_'' (cerase t1)"
                using e3 by simp_all
              then show ?thesis
                using bi1 sel(9) by (simp add: cerase_def berase_def blk_init_def)
            qed
            have fr3: "dframe s t3"
              using dframe_trans[OF fr1 cframe_dframe[OF cf]] .
            show ?thesis
              unfolding r
              apply simp
              apply runs_to_vcg
              using q bs fr3 tr1 fq1 e0 p1 cl1 by (simp_all add: word_sle_def fbt_out_def)
          qed
          apply runs_to_vcg
          using c bw1 m1 fr1 bi1 sel(9) tr1 fq1 e0 cl1 by (simp_all add: word_sle_def fbt_out_def)
      qed
    qed
  qed
  done

subsection \<open>The token state of the current block\<close>

fun tk_lsym :: "token \<Rightarrow> nat" where
  "tk_lsym (Lit b) = unat b"
| "tk_lsym (Copy l d) = 257 + len_code l"

fun tk_dsym :: "token \<Rightarrow> nat option" where
  "tk_dsym (Lit b) = None"
| "tk_dsym (Copy l d) = Some (dist_code d)"

definition fl_st :: "lifted_globals \<Rightarrow> lifted_globals" where
  "fl_st s = flag_buf_''_update (\<lambda>a. Arrays.update a (unat (last_flags_'' s)) (flags_'' s)) s"

definition cur_toks :: "lifted_globals \<Rightarrow> token list" where
  "cur_toks s = buf_toks (fl_st s) (unat (last_lit_'' s))"

definition tok_mem :: "lifted_globals \<Rightarrow> bool" where
  "tok_mem X \<longleftrightarrow> unat (last_lit_'' X) \<le> 32768 \<and>
     (\<forall>k < unat (last_lit_'' X). IS_VALID(8 word) X (inbuf_'' X +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' X) 32768 (inbuf_'' X +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' X) (unat (dst_cap_'' X)) (inbuf_'' X +\<^sub>p int k)) \<and>
     (\<forall>k < unat (last_lit_'' X). fbit X k \<longrightarrow> IS_VALID(16 word) X (d_buf_'' X +\<^sub>p int (mc X k)) \<and>
        unat (heap_w16 X (d_buf_'' X +\<^sub>p int (mc X k))) < 32768)"

definition freq_ok :: "lifted_globals \<Rightarrow> bool" where
  "freq_ok s \<longleftrightarrow>
     (\<forall>i < 286. unat (freq_C (trees_'' s.[i])) =
        length (filter (\<lambda>t. tk_lsym t = i) (cur_toks s)) + (if i = 256 then 1 else 0)) \<and>
     (\<forall>i < 30. unat (freq_C (trees_'' s.[573 + i])) = length (filter (\<lambda>t. tk_dsym t = Some i) (cur_toks s))) \<and>
     (\<forall>i < 19. freq_C (trees_'' s.[952 + i]) = 0)"

definition fb_pre :: "lifted_globals \<Rightarrow> bool" where
  "fb_pre s \<longleftrightarrow> tables_ok s \<and> static_ok s \<and> descs_ok s \<and> last_flags_'' s < 0x1000 \<and>
     tok_mem (fl_st s) \<and> freq_ok s \<and> etabs_ok s \<and>
     opt_len_'' s = 0 \<and> static_len_'' s = 0"

lemma tok_valid:
  assumes "tok_mem X" "k < unat (last_lit_'' X)"
  shows "valid_token (tok X k)"
proof -
  have "fbit X k \<longrightarrow> unat (heap_w16 X (d_buf_'' X +\<^sub>p int (mc X k))) < 32768"
    using assms unfolding tok_mem_def by blast
  moreover have "unat (heap_w8 X (inbuf_'' X +\<^sub>p int k)) < 256"
    using unat_lt2p[of "heap_w8 X (inbuf_'' X +\<^sub>p int k)"] by simp
  ultimately show ?thesis
    unfolding tok_def valid_token_def by (timed 20 \<open>auto\<close>)
qed

lemma len_code_lt:
  assumes "valid_token (Copy l d)"
  shows "len_code l < 29"
proof -
  have "l \<in> set [3..<259]"
    using assms unfolding valid_token_def set_upt by simp
  then show ?thesis
    using bspec[OF len_code_table] by blast
qed

lemma dist_code_lt:
  assumes "valid_token (Copy l d)"
  shows "dist_code d < 30"
proof -
  have "d \<in> set [1..<32769]"
    using assms unfolding valid_token_def set_upt by simp
  then show ?thesis
    using bspec[OF dist_code_table] by blast
qed

lemma lsym_lt: "valid_token t \<Longrightarrow> tk_lsym t < 286"
proof (cases t)
  case (Lit b)
  then show ?thesis
    using unat_lt2p[of b] by simp
next
  case (Copy l d)
  assume "valid_token t"
  then show ?thesis
    using len_code_lt Copy by (timed 20 \<open>fastforce\<close>)
qed

lemma freq_nz:
  assumes f: "freq_ok s" and t: "t \<in> set (cur_toks s)" and v: "valid_token t"
  shows "freq_C (trees_'' s.[tk_lsym t]) \<noteq> 0"
    "\<And>i. tk_dsym t = Some i \<Longrightarrow> i < 30 \<and> freq_C (trees_'' s.[573 + i]) \<noteq> 0"
proof -
  have l: "tk_lsym t < 286"
    by (rule lsym_lt[OF v])
  have "0 < length (filter (\<lambda>x. tk_lsym x = tk_lsym t) (cur_toks s))"
    using t by (timed 20 \<open>auto simp: length_filter_conv_card card_gt_0_iff in_set_conv_nth\<close>)
  then have "unat (freq_C (trees_'' s.[tk_lsym t])) \<noteq> 0"
    using f l unfolding freq_ok_def by (timed 20 \<open>auto\<close>)
  then show "freq_C (trees_'' s.[tk_lsym t]) \<noteq> 0"
    by (metis unat_0)
  fix i
  assume d: "tk_dsym t = Some i"
  have i30: "i < 30"
    using d v by (cases t) (timed 20 \<open>auto dest: dist_code_lt\<close>)+
  have "0 < length (filter (\<lambda>x. tk_dsym x = Some i) (cur_toks s))"
    using t d by (timed 20 \<open>auto simp: length_filter_conv_card card_gt_0_iff in_set_conv_nth\<close>)
  then have "unat (freq_C (trees_'' s.[573 + i])) \<noteq> 0"
    using f i30 unfolding freq_ok_def by (timed 20 \<open>auto\<close>)
  then show "i < 30 \<and> freq_C (trees_'' s.[573 + i]) \<noteq> 0"
    using i30 by (metis unat_0)
qed

lemma tree_ok_frame:
  assumes "tree_ok ls tr s" "\<forall>k < length ls. trees_'' t.[nat tr + k] = trees_'' s.[nat tr + k]"
  shows "tree_ok ls tr t"
  using assms unfolding tree_ok_def by (timed 20 \<open>auto\<close>)

lemma bt_sel:
  assumes "bt_erase t = bt_erase (descs_''_update F s)"
  shows "lz_sel t = lz_sel s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "flag_buf_'' t = flag_buf_'' s" "last_lit_'' t = last_lit_'' s"
    "descs_'' t = F (descs_'' s)" "heap_w16 t = heap_w16 s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s"
    "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "window_'' t = window_'' s"
proof -
  let ?X = "descs_''_update F s"
  have "lz_sel (bt_erase t) = lz_sel (bt_erase ?X)" "heap_w8 (bt_erase t) = heap_w8 (bt_erase ?X)"
    "outcnt_'' (bt_erase t) = outcnt_'' (bt_erase ?X)" "gz_dst_len_'' (bt_erase t) = gz_dst_len_'' (bt_erase ?X)"
    "gz_dst_overflow_'' (bt_erase t) = gz_dst_overflow_'' (bt_erase ?X)" "bi_buf_'' (bt_erase t) = bi_buf_'' (bt_erase ?X)"
    "bi_valid_'' (bt_erase t) = bi_valid_'' (bt_erase ?X)" "compressed_len_'' (bt_erase t) = compressed_len_'' (bt_erase ?X)"
    "flag_buf_'' (bt_erase t) = flag_buf_'' (bt_erase ?X)" "last_lit_'' (bt_erase t) = last_lit_'' (bt_erase ?X)"
    "descs_'' (bt_erase t) = descs_'' (bt_erase ?X)"
    using assms by (timed 60 \<open>simp_all\<close>)
  then show sel: "lz_sel t = lz_sel s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "flag_buf_'' t = flag_buf_'' s" "last_lit_'' t = last_lit_'' s"
    "descs_'' t = F (descs_'' s)"
    by (timed 60 \<open>simp_all add: bt_erase_def lz_sel_def\<close>)
  show "heap_w16 t = heap_w16 s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s"
    "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "window_'' t = window_'' s"
    using sel(1) by (timed 20 \<open>simp_all add: lz_sel_def fun_eq_iff\<close>)
qed

lemma tok_eq:
  assumes "flag_buf_'' t = flag_buf_'' s" "heap_w8 t = heap_w8 s" "heap_w16 t = heap_w16 s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s"
  shows "tok t = tok s" "fbit t = fbit s" "mc t = mc s"
proof -
  show fb: "fbit t = fbit s"
    by (rule ext) (simp add: fbit_def assms)
  show m: "mc t = mc s"
    by (rule ext) (simp add: mc_def fb)
  show "tok t = tok s"
    by (rule ext) (simp add: tok_def fb m assms)
qed

lemma tok_mem_eq:
  assumes "flag_buf_'' t = flag_buf_'' s" "heap_w8 t = heap_w8 s" "heap_w16 t = heap_w16 s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "last_lit_'' t = last_lit_'' s"
    "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
  shows "tok_mem t = tok_mem s"
  unfolding tok_mem_def tok_eq[OF assms(1-5)] assms ..

lemma bt_res_unf:
  assumes "bt_res s d mxc t" "sint (dyn_tree_C (descs_'' s.[nat d])) = tr" "sint (elems_C (descs_'' s.[nat d])) = E"
    "nat (sint (max_length_C (descs_'' s.[nat d]))) = mx"
  defines "ls \<equiv> map (\<lambda>k. unat (len_C (trees_'' t.[nat tr + k]))) [0..<Suc (nat mxc)]"
  shows "0 \<le> mxc \<and> mxc < E \<and>
     bt_erase t = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mxc))) s) \<and>
     (\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' t.[i] = trees_'' s.[i]) \<and>
     (\<forall>k < nat E. nat mxc < k \<longrightarrow> len_C (trees_'' t.[nat tr + k]) = 0) \<and>
     kraft mx ls = 2 ^ mx \<and> (\<forall>x \<in> set ls. x \<le> mx) \<and> mx \<le> 15 \<and>
     (\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxc \<and> ls ! k \<noteq> 0) \<and>
     tree_ok ls tr t"
  using assms(1) unfolding bt_res_def Let_def assms(2-4) ls_def .

lemma descs_vals:
  assumes "descs_ok s"
  shows "sint (dyn_tree_C (descs_'' s.[nat 0])) = 0" "sint (elems_C (descs_'' s.[nat 0])) = 286"
    "nat (sint (max_length_C (descs_'' s.[nat 0]))) = 15"
    "sint (dyn_tree_C (descs_'' s.[nat 1])) = 573" "sint (elems_C (descs_'' s.[nat 1])) = 30"
    "nat (sint (max_length_C (descs_'' s.[nat 1]))) = 15"
  using assms unfolding descs_ok_def by simp_all

lemma static_tree_ok:
  assumes "static_ok t"
  shows "tree_ok fixed_lit_lens 634 t" "tree_ok fixed_dist_lens 922 t"
proof -
  have l15: "\<forall>x \<in> set fixed_lit_lens. x \<le> 15"
    by (rule fixed_lit_le15)
  have d5: "\<forall>k < 30. fixed_dist_lens ! k = 5"
    by (simp add: fixed_dist_lens_def del: replicate_numeral)
  show "tree_ok fixed_lit_lens 634 t"
    unfolding tree_ok_def using assms l15 length_fixed(1) unfolding static_ok_def by (timed 20 \<open>auto\<close>)
  show "tree_ok fixed_dist_lens 922 t"
    unfolding tree_ok_def using assms d5 length_fixed(2) unfolding static_ok_def by (timed 20 \<open>auto\<close>)
qed

lemma cb_preI:
  assumes "tables_ok X" "tree_ok lt ltree X" "tree_ok dt dtree X" "257 \<le> length lt" "lt ! 256 \<noteq> 0" "ltree < 735"
    "tok_mem X" "\<forall>k < unat (last_lit_'' X). codes_cover lt dt (tok X k)" "etabs_ok X"
  shows "cb_pre lt dt ltree dtree X"
  using assms unfolding cb_pre_def tok_mem_def by blast

lemma cframe_keep:
  assumes "cframe s t"
  shows "tables_ok t = tables_ok s" "static_ok t = static_ok s" "descs_ok t = descs_ok s"
proof -
  have e: "cerase t = cerase s"
    using assms unfolding cframe_def by blast
  have "length_code_'' (cerase t) = length_code_'' (cerase s)" "dist_code_'' (cerase t) = dist_code_'' (cerase s)"
    "base_length_'' (cerase t) = base_length_'' (cerase s)" "base_dist_'' (cerase t) = base_dist_'' (cerase s)"
    "trees_'' (cerase t) = trees_'' (cerase s)" "descs_'' (cerase t) = descs_'' (cerase s)"
    using e by simp_all
  then have q: "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s"
    "base_length_'' t = base_length_'' s" "base_dist_'' t = base_dist_'' s"
    "trees_'' t = trees_'' s" "descs_'' t = descs_'' s"
    by (simp_all add: cerase_def berase_def)
  show "tables_ok t = tables_ok s" "static_ok t = static_ok s" "descs_ok t = descs_ok s"
    unfolding tables_ok_def static_ok_def descs_ok_def q by simp_all
qed

definition fb_bits :: "bool list \<Rightarrow> int \<Rightarrow> blk \<Rightarrow> bool list" where
  "fb_bits B eof b = (let B' = B @ blk_bits (length B) (nat eof) b in
     B' @ (if eof \<noteq> 0 then replicate ((8 - length B' mod 8) mod 8) False else []))"

definition tok_len :: "token \<Rightarrow> nat" where
  "tok_len t = (case t of Lit b \<Rightarrow> 1 | Copy l d \<Rightarrow> l)"

definition toks_len :: "token list \<Rightarrow> nat" where
  "toks_len ts = sum_list (map tok_len ts)"

lemma toks_len_simps [simp]:
  "toks_len [] = 0" "toks_len (t # ts) = tok_len t + toks_len ts" "toks_len (ts @ us) = toks_len ts + toks_len us"
  by (simp_all add: toks_len_def)

lemma length_wbytes [simp]: "length (wbytes s b n) = n"
  by (simp add: wbytes_def)

lemma toks_len_map_Lit: "toks_len (map Lit xs) = length xs"
  by (induction xs) (simp_all add: tok_len_def)

lemma toks_len_tok_le: "toks_len (map (tok s) [0..<n]) \<le> 258 * n"
proof (induction n)
  case 0
  then show ?case
    by simp
next
  case (Suc n)
  have "tok_len (tok s n) \<le> 258"
    using unat_lt2p[of "heap_w8 s (inbuf_'' s +\<^sub>p int n)"] unfolding tok_len_def tok_def by simp
  then show ?case
    using Suc by simp
qed

lemma lz_copy_len: "length (lz_copy n d out) = length out + n"
  by (induction n arbitrary: out) simp_all

lemma lz_decode_len: "lz_decode ts out = Some r \<Longrightarrow> length r = length out + toks_len ts"
proof (induction ts arbitrary: out)
  case Nil
  then show ?case
    by simp
next
  case (Cons t ts)
  then show ?case
    by (cases t) (auto simp: tok_len_def lz_copy_len split: if_splits)
qed

lemma sum_ind:
  fixes a n :: nat
  shows "a < n \<Longrightarrow> (\<Sum>k<n. if k = a then 1 else 0 :: nat) = 1"
proof (induction n)
  case 0
  then show ?case
    by simp
next
  case (Suc n)
  show ?case
  proof (cases "a < n")
    case True
    then show ?thesis
      using Suc.IH by simp
  next
    case False
    then have an: "a = n"
      using Suc.prems by simp
    have "(\<Sum>k<n. if k = a then 1 else 0 :: nat) = 0"
      using an by (intro sum.neutral) auto
    then show ?thesis
      using an by simp
  qed
qed

lemma sum_count_eq:
  fixes f :: "'a \<Rightarrow> nat" and n :: nat
  assumes "\<forall>t \<in> set ts. f t < n"
  shows "(\<Sum>k<n. length (filter (\<lambda>t. f t = k) ts)) = length ts"
  using assms
proof (induction ts)
  case Nil
  then show ?case
    by simp
next
  case (Cons a ts)
  have "(\<Sum>k<n. length (filter (\<lambda>t. f t = k) (a # ts))) =
      (\<Sum>k<n. (if k = f a then 1 else 0) + length (filter (\<lambda>t. f t = k) ts))"
    by (intro sum.cong) auto
  also have "\<dots> = 1 + length ts"
    using Cons sum_ind[of "f a" n] by (simp add: sum.distrib)
  finally show ?case
    by simp
qed

lemma sum_count_opt:
  fixes g :: "'a \<Rightarrow> nat option" and n :: nat
  assumes "\<forall>t \<in> set ts. \<forall>k. g t = Some k \<longrightarrow> k < n"
  shows "(\<Sum>k<n. length (filter (\<lambda>t. g t = Some k) ts)) = length (filter (\<lambda>t. g t \<noteq> None) ts)"
  using assms
proof (induction ts)
  case Nil
  then show ?case
    by simp
next
  case (Cons a ts)
  show ?case
  proof (cases "g a")
    case None
    then show ?thesis
      using Cons by simp
  next
    case (Some j)
    have "(\<Sum>k<n. length (filter (\<lambda>t. g t = Some k) (a # ts))) =
        (\<Sum>k<n. (if k = j then 1 else 0) + length (filter (\<lambda>t. g t = Some k) ts))"
      using Some by (intro sum.cong) auto
    also have "\<dots> = 1 + length (filter (\<lambda>t. g t \<noteq> None) ts)"
      using Cons Some sum_ind[of j n] by (simp add: sum.distrib)
    finally show ?thesis
      using Some by simp
  qed
qed

lemma toks_cost:
  assumes "\<forall>t \<in> set ts. valid_token t"
  shows "14 * length ts + 18 * length (filter (\<lambda>t. tk_dsym t \<noteq> None) ts) \<le> 14 * toks_len ts"
  using assms
proof (induction ts)
  case Nil
  then show ?case
    by simp
next
  case (Cons a ts)
  then show ?case
    by (cases a) (auto simp: tok_len_def valid_token_def)
qed

lemma uint_wi_eq:
  fixes X :: int
  assumes "0 \<le> X" "X < 2 ^ 30"
  shows "uint (word_of_int X :: ulg) = X"
proof -
  have "(2::int) ^ 30 \<le> 2 ^ LENGTH(addr_bitsize)"
    by simp
  then show ?thesis
    unfolding uint_word_of_int using assms by simp
qed

lemma lenb_mono:
  fixes a b :: ulg
  assumes a: "uint a < 2 ^ 30" and b: "uint b < 2 ^ 30" and l: "(0xA + a >> 3) < (0xA + b >> 3)"
  shows "uint a \<le> uint b"
proof -
  have "int (unat a) < 1073741824" "int (unat b) < 1073741824"
    using a b by simp_all
  then have ua: "unat a < 1073741824" and ub: "unat b < 1073741824"
    by linarith+
  have ea: "unat (0xA + a) = 10 + unat a" and eb: "unat (0xA + b) = 10 + unat b"
    using ua ub by (simp_all add: unat_add_lem[THEN iffD1])
  have "(10 + unat a) div 8 < (10 + unat b) div 8"
    using l unfolding word_less_nat_alt shiftr_div_2n' ea eb by simp
  then have "unat a \<le> unat b"
    using div_le_mono[of "10 + unat b" "10 + unat a" 8] by linarith
  then have "a \<le> b"
    by (simp add: word_le_nat_alt)
  then show ?thesis
    by (simp add: word_le_def)
qed

text \<open>The block \<open>b\<close> written by \<open>flush_block\<close>, followed by an empty stored block if \<open>x\<close>
  (padding to a byte boundary for \<open>--rsyncable\<close>).\<close>

definition fb_post :: "lifted_globals \<Rightarrow> bool list \<Rightarrow> int \<Rightarrow> ulg \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fb_post s B buf sl pad eof t \<longleftrightarrow> (\<exists>b x. blk_ok b \<and>
     (blk_toks b = cur_toks s \<or> (buf \<noteq> - 1 \<and> b = Stored (wbytes s (nat buf) (unat sl)))) \<and>
     (x \<longrightarrow> eof = 0 \<and> pad \<noteq> 0) \<and>
     bw_ok (fb_bits B eof b @ (if x then blk_bits (length (fb_bits B eof b)) 0 (Stored []) else [])) t \<and>
     sint (compressed_len_'' t) \<le> sint (compressed_len_'' s) + 14 * int (toks_len (blk_toks b)) + 128 +
       (if x then 128 else 0)) \<and>
     omem_ok t \<and> dframe s t \<and> blk_init t \<and> tables_ok t \<and> static_ok t \<and> descs_ok t \<and>
     0 \<le> sint (compressed_len_'' t) \<and>
     (eof \<noteq> 0 \<longrightarrow> bi_valid_'' t = 0)"

lemma tail_step:
  fixes u :: lifted_globals
  assumes bwu: "bw_ok (B @ blk_bits (length B) (nat eof) b) u" and m: "omem_ok u" and fr: "dframe s u"
    and tb: "tables_ok u" and st: "static_ok u" and ds: "descs_ok u"
    and cu: "0 \<le> sint (compressed_len_'' u)"
      "sint (compressed_len_'' u) \<le> sint (compressed_len_'' s) + 14 * int (toks_len (blk_toks b)) + 121"
    and cs: "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 50"
    and bo: "blk_ok b" and bt: "blk_toks b = cur_toks s \<or> (buf \<noteq> - 1 \<and> b = Stored (wbytes s (nat buf) (unat sl)))"
  shows "fb_tail buf pad eof \<bullet> u \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> fb_post s B buf sl pad eof t\<rbrace>"
proof -
  have tlb: "toks_len (blk_toks b) \<le> 2 ^ 44"
  proof (cases "blk_toks b = cur_toks s")
    case True
    have "toks_len (cur_toks s) \<le> 258 * unat (last_lit_'' s)"
      unfolding cur_toks_def buf_toks_def using toks_len_tok_le by simp
    moreover have "unat (last_lit_'' s) < 4294967296"
      using unat_lt2p[of "last_lit_'' s"] by simp
    ultimately have "toks_len (cur_toks s) \<le> 1108101562368"
      by linarith
    then show ?thesis
      unfolding True by simp
  next
    case False
    then have b: "b = Stored (wbytes s (nat buf) (unat sl))"
      using bt by blast
    then have "toks_len (blk_toks b) = length (wbytes s (nat buf) (unat sl))"
      by (simp add: toks_len_map_Lit del: length_wbytes)
    moreover have "length (wbytes s (nat buf) (unat sl)) < 65536"
      using bo b by (simp del: length_wbytes)
    ultimately show ?thesis
      by simp
  qed
  have tlb': "int (toks_len (blk_toks b)) \<le> 17592186044416"
    using tlb by simp
  have cs': "sint (compressed_len_'' s) \<le> 9222246136947933184"
    using cs by simp
  have "sint (compressed_len_'' u) \<le> 9223369837831520256"
    using cu(2) cs' tlb' by linarith
  then have cu1: "sint (compressed_len_'' u) \<le> 2 ^ 63 - 2 ^ 41"
    by simp
  show ?thesis
    apply (rule runs_to_weaken[OF fb_tail_correct[OF bwu m cu(1) cu1]])
    apply (timed 20 \<open>clarsimp\<close>)
    subgoal premises p for t
    proof -
      have fo: "fbt_out u (B @ blk_bits (length B) (nat eof) b) pad eof t"
        using p by simp
      obtain x where bw: "bw_ok (fb_bits B eof b @ (if x then blk_bits (length (fb_bits B eof b)) 0 (Stored []) else [])) t"
        and xc: "x \<longrightarrow> eof = 0 \<and> pad \<noteq> 0" and cl0: "0 \<le> sint (compressed_len_'' t)"
        and cl: "sint (compressed_len_'' t) \<le> sint (compressed_len_'' u) + 7 + (if x then 10 else 0)"
      proof -
        consider (a) "bw_ok (B @ blk_bits (length B) (nat eof) b @
              (if eof \<noteq> 0 then replicate ((8 - length (B @ blk_bits (length B) (nat eof) b) mod 8) mod 8) False else [])) t"
            "sint (compressed_len_'' t) = sint (compressed_len_'' u) + (if eof \<noteq> 0 then 7 else 0)"
          | (b) "eof = 0" "pad \<noteq> 0"
            "bw_ok (B @ blk_bits (length B) (nat eof) b @ blk_bits (length (B @ blk_bits (length B) (nat eof) b)) 0 (Stored [])) t"
            "0 \<le> sint (compressed_len_'' t)" "sint (compressed_len_'' t) \<le> sint (compressed_len_'' u) + 10"
          using fo unfolding fbt_out_def by auto
        then show ?thesis
        proof cases
          case a
          show ?thesis
            by (rule that[of False]) (use a cu(1) in \<open>simp_all add: fb_bits_def Let_def\<close>)
        next
          case b
          show ?thesis
            by (rule that[of True]) (use b in \<open>simp_all add: fb_bits_def Let_def\<close>)
        qed
      qed
      have fr2: "dframe u t"
        using p by simp
      have lz: "lz_sel t = lz_sel u"
        using fr2 unfolding dframe_def by blast
      have tq: "length_code_'' t = length_code_'' u" "dist_code_'' t = dist_code_'' u"
        "base_length_'' t = base_length_'' u" "base_dist_'' t = base_dist_'' u"
        using lz by (simp_all add: lz_sel_def)
      have tbt: "tables_ok t"
        using tb unfolding tables_ok_def tq .
      have lc: "\<forall>i<991. len_C (trees_'' t.[i]) = len_C (trees_'' u.[i]) \<and> code_C (trees_'' t.[i]) = code_C (trees_'' u.[i])"
        using p by simp
      have stt: "static_ok t"
        using st lc unfolding static_ok_def by simp
      have dst: "descs_ok t"
        using ds p unfolding descs_ok_def by simp
      have clb: "sint (compressed_len_'' t) \<le> sint (compressed_len_'' s) + 14 * int (toks_len (blk_toks b)) + 128 +
          (if x then 128 else 0)"
        using cl cu by (cases x) simp_all
      have ex: "\<exists>b x. blk_ok b \<and>
          (blk_toks b = cur_toks s \<or> (buf \<noteq> - 1 \<and> b = Stored (wbytes s (nat buf) (unat sl)))) \<and>
          (x \<longrightarrow> eof = 0 \<and> pad \<noteq> 0) \<and>
          bw_ok (fb_bits B eof b @ (if x then blk_bits (length (fb_bits B eof b)) 0 (Stored []) else [])) t \<and>
          sint (compressed_len_'' t) \<le> sint (compressed_len_'' s) + 14 * int (toks_len (blk_toks b)) + 128 +
            (if x then 128 else 0)"
        using bo bt xc bw clb by blast
      show ?thesis
        unfolding fb_post_def using ex p dframe_trans[OF fr fr2] tbt stt dst cl0
        by (timed 30 \<open>auto\<close>)
    qed
    done
qed

definition fsel :: "lifted_globals \<Rightarrow> _" where
  "fsel y = (lz_sel y, heap_w8 y, outcnt_'' y, gz_dst_len_'' y, gz_dst_overflow_'' y, bi_buf_'' y, bi_valid_'' y,
     compressed_len_'' y, flag_buf_'' y, last_lit_'' y)"

lemma bt_fsel: "bt_erase t = bt_erase (descs_''_update F s) \<Longrightarrow> fsel t = fsel s"
  using bt_sel[of t F s] unfolding fsel_def by simp

lemma fsel_facts:
  assumes "fsel t = fsel s"
  shows "bw_ok B t = bw_ok B s" "omem_ok t = omem_ok s" "tok_mem t = tok_mem s" "tok t = tok s"
    "tables_ok t = tables_ok s" "dframe s t" "compressed_len_'' t = compressed_len_'' s"
    "last_lit_'' t = last_lit_'' s" "win_ok t b k = win_ok s b k" "wbytes t b k = wbytes s b k"
proof -
  have q: "lz_sel t = lz_sel s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "flag_buf_'' t = flag_buf_'' s" "last_lit_'' t = last_lit_'' s"
    using assms unfolding fsel_def by simp_all
  have l: "window_'' t = window_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s"
    "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s"
    "base_length_'' t = base_length_'' s" "base_dist_'' t = base_dist_'' s"
    using q(1) by (simp_all add: lz_sel_def fun_eq_iff)
  show "bw_ok B t = bw_ok B s"
    by (rule bw_ok_sel) (simp_all add: q l)
  show "omem_ok t = omem_ok s"
    by (rule omem_ok_sel) (simp_all add: l)
  show "tok_mem t = tok_mem s"
    by (rule tok_mem_eq) (simp_all add: q l)
  show "tok t = tok s"
    by (rule tok_eq) (simp_all add: q l)
  show "tables_ok t = tables_ok s"
    unfolding tables_ok_def l ..
  show "dframe s t"
    unfolding dframe_def using q by simp
  show "compressed_len_'' t = compressed_len_'' s" "last_lit_'' t = last_lit_'' s"
    using q by simp_all
  show "win_ok t b k = win_ok s b k"
    unfolding win_ok_def l ..
  show "wbytes t b k = wbytes s b k"
    unfolding wbytes_def l q ..
qed

lemma uint_wi_small:
  fixes X :: int
  assumes "0 \<le> X" "X < 2 ^ 30"
  shows "uint (word_of_int X :: ulg) < 2 ^ 30"
proof -
  have "uint (word_of_int X :: ulg) \<le> X"
    unfolding uint_word_of_int using assms(1) by (rule zmod_le_nonneg_dividend)
  then show ?thesis
    using assms(2) by linarith
qed

theorem flush_block'_correct:
  fixes s :: lifted_globals and buf :: int and sl :: ulg
  assumes pre: "fb_pre s" and bw: "bw_ok B s" and m: "omem_ok s"
    and e: "0 \<le> eof" "eof \<le> 1"
    and c: "0 \<le> sint (compressed_len_'' s)" "sint (compressed_len_'' s) \<le> 2 ^ 63 - 2 ^ 50"
    and st: "buf \<noteq> - 1 \<Longrightarrow> 0 \<le> buf \<and> win_ok s (nat buf) (unat sl) \<and> nat buf + unat sl < 2 ^ 32 \<and> unat sl < 65536"
  shows "flush_block' buf sl pad eof \<bullet> s \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> fb_post s B buf sl pad eof t\<rbrace>"
proof -
  define s1 where "s1 = fl_st s"
  define n where "n = unat (last_lit_'' s)"
  have tb: "tables_ok s" and sto: "static_ok s" and ds: "descs_ok s" and lf: "last_flags_'' s < 0x1000"
    and tm1: "tok_mem s1" and fq: "freq_ok s" and et: "etabs_ok s"
    using pre unfolding fb_pre_def s1_def by simp_all
  have s1sel: "trees_'' s1 = trees_'' s" "descs_'' s1 = descs_'' s" "last_lit_'' s1 = last_lit_'' s"
    "lz_sel s1 = lz_sel s" "heap_w8 s1 = heap_w8 s" "compressed_len_'' s1 = compressed_len_'' s"
    "outcnt_'' s1 = outcnt_'' s" "gz_dst_len_'' s1 = gz_dst_len_'' s" "gz_dst_overflow_'' s1 = gz_dst_overflow_'' s"
    "bi_buf_'' s1 = bi_buf_'' s" "bi_valid_'' s1 = bi_valid_'' s"
    "length_code_'' s1 = length_code_'' s" "dist_code_'' s1 = dist_code_'' s"
    "base_length_'' s1 = base_length_'' s" "base_dist_'' s1 = base_dist_'' s"
    unfolding s1_def fl_st_def lz_sel_def by simp_all
  have ob1: "outbuf_'' s1 = outbuf_'' s" "dst_'' s1 = dst_'' s" "dst_cap_'' s1 = dst_cap_'' s"
    using lz_sel_outbuf[OF s1sel(4)] by simp_all
  have et1: "etabs_ok s1"
    using et etabs_lz[OF s1sel(4)] by simp
  have ds1: "descs_ok s1" and tb1: "tables_ok s1" and st1: "static_ok s1"
    using ds tb sto unfolding descs_ok_def tables_ok_def static_ok_def s1sel by simp_all
  have bw1: "bw_ok B s1"
    using bw bw_ok_sel[OF ob1 s1sel(7) s1sel(8) s1sel(9) s1sel(5) s1sel(10) s1sel(11)] by simp
  have m1: "omem_ok s1"
    using m omem_ok_sel[OF ob1 lz_sel_valid[OF s1sel(4)]] by simp
  have ts: "cur_toks s = buf_toks s1 n"
    by (simp add: cur_toks_def s1_def n_def)
  have n1: "unat (last_lit_'' s1) = n"
    using s1sel(3) n_def by simp
  have tv: "\<forall>k < n. valid_token (tok s1 k)"
    using tok_valid[OF tm1] n1 by simp
  have tset: "\<forall>k < n. tok s1 k \<in> set (cur_toks s)"
    unfolding ts buf_toks_def by simp
  have fL: "\<forall>k < n. freq_C (trees_'' s1.[tk_lsym (tok s1 k)]) \<noteq> 0"
    using freq_nz(1)[OF fq] tset tv unfolding s1sel by blast
  have fD: "\<forall>k < n. \<forall>i. tk_dsym (tok s1 k) = Some i \<longrightarrow> i < 30 \<and> freq_C (trees_'' s1.[573 + i]) \<noteq> 0"
    using freq_nz(2)[OF fq] tset tv unfolding s1sel by blast
  have f256: "freq_C (trees_'' s1.[256]) \<noteq> 0"
  proof -
    have "unat (freq_C (trees_'' s.[256])) \<noteq> 0"
      using fq unfolding freq_ok_def by (timed 20 \<open>simp\<close>)
    then show ?thesis
      unfolding s1sel by (metis unat_0)
  qed
  have fB: "\<forall>i < 19. freq_C (trees_'' s1.[952 + i]) = 0"
    using fq unfolding freq_ok_def s1sel by blast
  have bt0: "build_tree' 0 \<bullet> s1 \<lbrace>\<lambda>r t'. r = Result () \<and> (\<exists>mxc. bt_res s1 0 mxc t') \<and> gbl_bnd s1 0 t'\<rbrace>"
    by (rule build_tree'_res) (use ds1 et1 st1 in simp_all)
  have z1: "opt_len_'' s1 = 0" "static_len_'' s1 = 0"
    using pre unfolding fb_pre_def s1_def fl_st_def by simp_all
  show ?thesis
    unfolding flush_block'_split
    apply runs_to_vcg
    subgoal using lf by simp
    apply (fold fl_st_def s1_def)
    apply (rule runs_to_weaken[OF bt0])
    apply (timed 20 \<open>clarsimp\<close>)
    subgoal premises p1 for t1 mxL
    proof -
      have bR1: "bt_res s1 0 mxL t1"
        using p1 by blast
      define lsL where "lsL = map (\<lambda>k. unat (len_C (trees_'' t1.[k]))) [0..<Suc (nat mxL)]"
      have R1: "0 \<le> mxL \<and> mxL < 286 \<and>
         bt_erase t1 = bt_erase (descs_''_update (fupdate 0 (max_code_C_update (\<lambda>_. word_of_int mxL))) s1) \<and>
         (\<forall>i < 991. 572 \<le> i \<longrightarrow> trees_'' t1.[i] = trees_'' s1.[i]) \<and>
         (\<forall>k < 286. nat mxL < k \<longrightarrow> len_C (trees_'' t1.[k]) = 0) \<and>
         kraft 15 lsL = 2 ^ 15 \<and> (\<forall>x \<in> set lsL. x \<le> 15) \<and>
         (\<forall>k < 286. freq_C (trees_'' s1.[k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxL \<and> lsL ! k \<noteq> 0) \<and>
         tree_ok lsL 0 t1"
        using bt_res_unf[OF bR1 descs_vals(1-3)[OF ds1]] unfolding lsL_def by simp
      have m0: "0 \<le> mxL" and m286: "mxL < 286"
        and be1: "bt_erase t1 = bt_erase (descs_''_update (fupdate 0 (max_code_C_update (\<lambda>_. word_of_int mxL))) s1)"
        and fr1: "\<forall>i < 991. 572 \<le> i \<longrightarrow> trees_'' t1.[i] = trees_'' s1.[i]"
        and kL: "kraft 15 lsL = 2 ^ 15" and leL: "\<forall>x \<in> set lsL. x \<le> 15"
        and nzL: "\<forall>k < 286. freq_C (trees_'' s1.[k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxL \<and> lsL ! k \<noteq> 0"
        and toL: "tree_ok lsL 0 t1"
        using R1 by blast+
      note sel1 = bt_sel[OF be1]
      have ds1t: "descs_ok t1"
        using ds1 sel1(11) unfolding descs_ok_def by (simp add: fupdate_def)
      have et1t: "etabs_ok t1"
        using et1 etabs_bt[OF be1] by simp
      have st1t: "static_ok t1"
        using st1 fr1 unfolding static_ok_def by simp
      have bt1: "build_tree' 1 \<bullet> t1 \<lbrace>\<lambda>r t'. r = Result () \<and> (\<exists>mxc. bt_res t1 1 mxc t') \<and> gbl_bnd t1 1 t'\<rbrace>"
        by (rule build_tree'_res) (use ds1t et1t st1t in simp_all)
      show ?thesis
        apply (rule runs_to_bind, rule runs_to_weaken[OF bt1])
        apply (timed 20 \<open>clarsimp\<close>)
        subgoal premises p2 for t2 mxD
        proof -
          have bR2: "bt_res t1 1 mxD t2"
            using p2 by blast
          define lsD where "lsD = map (\<lambda>k. unat (len_C (trees_'' t2.[573 + k]))) [0..<Suc (nat mxD)]"
          have R2: "0 \<le> mxD \<and> mxD < 30 \<and>
             bt_erase t2 = bt_erase (descs_''_update (fupdate 1 (max_code_C_update (\<lambda>_. word_of_int mxD))) t1) \<and>
             (\<forall>i < 991. (i < 573 \<or> 633 \<le> i) \<longrightarrow> trees_'' t2.[i] = trees_'' t1.[i]) \<and>
             (\<forall>k < 30. nat mxD < k \<longrightarrow> len_C (trees_'' t2.[573 + k]) = 0) \<and>
             kraft 15 lsD = 2 ^ 15 \<and> (\<forall>x \<in> set lsD. x \<le> 15) \<and>
             (\<forall>k < 30. freq_C (trees_'' t1.[573 + k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxD \<and> lsD ! k \<noteq> 0) \<and>
             tree_ok lsD 573 t2"
            using bt_res_unf[OF bR2 descs_vals(4-6)[OF ds1t]] unfolding lsD_def by simp
          have d0: "0 \<le> mxD" and d30: "mxD < 30"
            and be2: "bt_erase t2 = bt_erase (descs_''_update (fupdate 1 (max_code_C_update (\<lambda>_. word_of_int mxD))) t1)"
            and fr2: "\<forall>i < 991. (i < 573 \<or> 633 \<le> i) \<longrightarrow> trees_'' t2.[i] = trees_'' t1.[i]"
            and kD: "kraft 15 lsD = 2 ^ 15" and leD: "\<forall>x \<in> set lsD. x \<le> 15"
            and nzD: "\<forall>k < 30. freq_C (trees_'' t1.[573 + k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxD \<and> lsD ! k \<noteq> 0"
            and toD: "tree_ok lsD 573 t2"
            using R2 by blast+
          note sel2 = bt_sel[OF be2]
          have ds2: "descs_ok t2"
            using ds1t sel2(11) unfolding descs_ok_def by (simp add: fupdate_def)
          have dsc2: "descs_'' t2 = fupdate 1 (max_code_C_update (\<lambda>_. word_of_int mxD))
              (fupdate 0 (max_code_C_update (\<lambda>_. word_of_int mxL)) (descs_'' s1))"
            using sel2(11) sel1(11) by simp
          have mcL: "sint (max_code_C (descs_'' t2.[0])) = mxL"
            unfolding dsc2 using m0 m286 by (simp add: fupdate_def sint_of_int_eq)
          have mcD: "sint (max_code_C (descs_'' t2.[1])) = mxD"
            unfolding dsc2 using d0 d30 by (simp add: fupdate_def sint_of_int_eq)
          have tL: "\<forall>k < 573. trees_'' t2.[k] = trees_'' t1.[k]"
            using fr2 by simp
          have lsL_nth: "\<forall>k \<le> nat mxL. lsL ! k = unat (len_C (trees_'' t2.[k]))"
            unfolding lsL_def using tL m286 by (timed 20 \<open>auto simp: nth_append\<close>)
          have lsD_nth: "\<forall>k \<le> nat mxD. lsD ! k = unat (len_C (trees_'' t2.[573 + k]))"
            unfolding lsD_def by (timed 20 \<open>auto simp: nth_append\<close>)
          have leLk: "\<forall>k \<le> nat mxL. lsL ! k \<le> 15"
          proof (intro allI impI)
            fix k
            assume "k \<le> nat mxL"
            then have "k < length lsL"
              by (simp add: lsL_def)
            then show "lsL ! k \<le> 15"
              using leL nth_mem by blast
          qed
          have leDk: "\<forall>k \<le> nat mxD. lsD ! k \<le> 15"
          proof (intro allI impI)
            fix k
            assume "k \<le> nat mxD"
            then have "k < length lsD"
              by (simp add: lsD_def)
            then show "lsD ! k \<le> 15"
              using leD nth_mem by blast
          qed
          have L256: "256 \<le> nat mxL \<and> lsL ! 256 \<noteq> 0"
            using nzL f256 by simp
          have et2: "etabs_ok t2"
            using et1t etabs_bt[OF be2] by simp
          have bbt: "build_bl_tree' \<bullet> t2 \<lbrace>\<lambda>r t. \<exists>mbi mcB. r = Result mbi \<and> bbt_post t2 mbi mcB t \<and> bbt_bnd t2 t\<rbrace>"
          proof (rule build_bl_tree'_correct[OF ds2 et2])
            show "0 \<le> sint (max_code_C (descs_'' t2.[0]))" "sint (max_code_C (descs_'' t2.[0])) < 286"
              unfolding mcL using m0 m286 by simp_all
            show "0 \<le> sint (max_code_C (descs_'' t2.[1]))" "sint (max_code_C (descs_'' t2.[1])) < 30"
              unfolding mcD using d0 d30 by simp_all
            show "\<forall>k \<le> nat (sint (max_code_C (descs_'' t2.[0]))). unat (len_C (trees_'' t2.[k])) < 16"
            proof (intro allI impI)
              fix k
              assume k: "k \<le> nat (sint (max_code_C (descs_'' t2.[0])))"
              then have k': "k \<le> nat mxL"
                unfolding mcL .
              show "unat (len_C (trees_'' t2.[k])) < 16"
                using lsL_nth[rule_format, OF k'] leLk[rule_format, OF k'] by simp
            qed
            show "\<forall>k \<le> nat (sint (max_code_C (descs_'' t2.[1]))). unat (len_C (trees_'' t2.[573 + k])) < 16"
            proof (intro allI impI)
              fix k
              assume k: "k \<le> nat (sint (max_code_C (descs_'' t2.[1])))"
              then have k': "k \<le> nat mxD"
                unfolding mcD .
              show "unat (len_C (trees_'' t2.[573 + k])) < 16"
                using lsD_nth[rule_format, OF k'] leDk[rule_format, OF k'] by simp
            qed
            show "\<exists>k \<le> nat (sint (max_code_C (descs_'' t2.[0]))). unat (len_C (trees_'' t2.[k])) \<noteq> 0"
              unfolding mcL using L256 lsL_nth[rule_format, of 256] by (intro exI[of _ 256]) simp
            show "\<forall>k < 19. freq_C (trees_'' t2.[952 + k]) = 0"
              using fr2 fr1 fB by simp
            show "static_ok t2"
              using st1t fr2 unfolding static_ok_def by simp
          qed
          show ?thesis
            apply (rule runs_to_bind, rule runs_to_weaken[OF bbt])
            apply (timed 20 \<open>clarsimp\<close>)
            subgoal premises p3 for mbi t3 mcB
            proof -
              have bp3: "bbt_post t2 mbi mcB t3"
                using p3 by blast
              define LL where "LL = map (\<lambda>k. unat (len_C (trees_'' t2.[k]))) [0..<Suc (nat mxL)]"
              define DD where "DD = map (\<lambda>k. unat (len_C (trees_'' t2.[573 + k]))) [0..<Suc (nat mxD)]"
              define BT where "BT = map (\<lambda>k. unat (len_C (trees_'' t3.[952 + k]))) [0..<19]"
              have B3: "3 \<le> mbi \<and> mbi \<le> 18 \<and> BT ! (Deflate_Spec.border ! nat mbi) \<noteq> 0 \<and>
                 (\<forall>k. nat mbi < k \<and> k < 19 \<longrightarrow> BT ! (Deflate_Spec.border ! k) = 0) \<and>
                 (\<forall>x \<in> set BT. x \<le> 7) \<and> kraft 7 BT = 2 ^ 7 \<and> tree_ok BT 952 t3 \<and>
                 (\<forall>it \<in> set (rle LL @ rle DD). BT ! fst it \<noteq> 0) \<and>
                 (\<forall>i < 952. trees_'' t3.[i] = (if i = nat mxL + 1 \<or> i = 573 + nat mxD + 1
                    then len_C_update (\<lambda>_. 0xFFFF) (trees_'' t2.[i]) else trees_'' t2.[i])) \<and>
                 bt_erase t3 = bt_erase (descs_''_update (fupdate 2 (max_code_C_update (\<lambda>_. word_of_int mcB))) t2)"
                using bp3 unfolding bbt_post_def Let_def mcL mcD LL_def DD_def BT_def .
              have mb: "3 \<le> mbi" "mbi \<le> 18"
                and bz: "\<forall>k. nat mbi < k \<and> k < 19 \<longrightarrow> BT ! (Deflate_Spec.border ! k) = 0"
                and b7: "\<forall>x \<in> set BT. x \<le> 7" and kB: "kraft 7 BT = 2 ^ 7" and toB: "tree_ok BT 952 t3"
                and vi: "\<forall>it \<in> set (rle LL @ rle DD). BT ! fst it \<noteq> 0"
                and fr3: "\<forall>i < 952. trees_'' t3.[i] = (if i = nat mxL + 1 \<or> i = 573 + nat mxD + 1
                    then len_C_update (\<lambda>_. 0xFFFF) (trees_'' t2.[i]) else trees_'' t2.[i])"
                and be3: "bt_erase t3 = bt_erase (descs_''_update (fupdate 2 (max_code_C_update (\<lambda>_. word_of_int mcB))) t2)"
                using B3 by blast+
              have fs3: "fsel t3 = fsel s1"
                using bt_fsel[OF be3] bt_fsel[OF be2] bt_fsel[OF be1] by simp
              note F3 = fsel_facts[OF fs3]
              have dsc3: "descs_'' t3 = fupdate 2 (max_code_C_update (\<lambda>_. word_of_int mcB)) (descs_'' t2)"
                using bt_sel(11)[OF be3] .
              have ds3: "descs_ok t3"
                using ds2 dsc3 unfolding descs_ok_def by (simp add: fupdate_def)
              have tb3: "tables_ok t3"
                using F3(5) tb1 by simp
              have et3: "etabs_ok t3"
                using et2 etabs_bt[OF be3] by simp
              have trs: "\<forall>i < 991. 633 \<le> i \<and> i < 952 \<longrightarrow> trees_'' t3.[i] = trees_'' s1.[i]"
              proof -
                have "nat mxL < 286" "nat mxD < 30"
                  using m286 d30 by simp_all
                then show ?thesis
                  using fr3 fr2 fr1 by simp
              qed
              have st3: "static_ok t3"
                using st1 trs unfolding static_ok_def by simp
              have df3: "dframe s t3"
              proof -
                have "dframe s s1"
                  unfolding dframe_def using s1sel by simp
                then show ?thesis
                  using dframe_trans F3(6) by blast
              qed
              have bw3: "bw_ok B t3" and m3: "omem_ok t3" and tm3: "tok_mem t3"
                using F3(1-3) bw1 m1 tm1 by simp_all
              have tk3: "tok t3 = tok s1" and cl3: "compressed_len_'' t3 = compressed_len_'' s"
                and n3: "unat (last_lit_'' t3) = n"
                using F3(4,7,8) s1sel n1 by simp_all
              have toks3: "buf_toks t3 n = cur_toks s"
                unfolding ts buf_toks_def tk3 ..
              have olb: "uint (opt_len_'' t3) < 2 ^ 30 \<and> uint (static_len_'' t3) < 2 ^ 30"
              proof -
                have g0: "gbl_bnd s1 0 t1"
                  using p1 by blast
                have g1: "gbl_bnd t1 1 t2"
                  using p2 by blast
                have g2: "bbt_bnd t2 t3"
                  using p3 by blast
                obtain V0 W0 where A0: "opt_len_'' t1 = opt_len_'' s1 + word_of_int V0"
                  "static_len_'' t1 = static_len_'' s1 + word_of_int W0"
                  "0 \<le> V0" "V0 \<le> 1835000 * 286" "0 \<le> W0" "W0 \<le> 1442000 * 286"
                  using g0 descs_vals(2)[OF ds1, simplified] unfolding gbl_bnd_def Let_def by auto
                obtain V1 W1 where A1: "opt_len_'' t2 = opt_len_'' t1 + word_of_int V1"
                  "static_len_'' t2 = static_len_'' t1 + word_of_int W1"
                  "0 \<le> V1" "V1 \<le> 1835000 * 30" "0 \<le> W1" "W1 \<le> 1442000 * 30"
                  using g1 descs_vals(5)[OF ds1t, simplified] unfolding gbl_bnd_def Let_def by auto
                obtain V2 where A2: "opt_len_'' t3 = opt_len_'' t2 + word_of_int V2"
                  "static_len_'' t3 = static_len_'' t2" "0 \<le> V2" "V2 \<le> 34865071"
                  using g2 unfolding bbt_bnd_def by blast
                have "opt_len_'' t3 = word_of_int (V0 + V1 + V2)"
                  by (simp only: A2(1) A1(1) A0(1) z1 of_int_add add_0_left)
                moreover have "static_len_'' t3 = word_of_int (W0 + W1)"
                  by (simp only: A2(2) A1(2) A0(2) z1 of_int_add add_0_left)
                moreover have "uint (word_of_int (V0 + V1 + V2) :: ulg) < 2 ^ 30"
                  using A0(3,4) A1(3,4) A2(3,4) by (intro uint_wi_small) simp_all
                moreover have "uint (word_of_int (W0 + W1) :: ulg) < 2 ^ 30"
                  using A0(5,6) A1(5,6) by (intro uint_wi_small) simp_all
                ultimately show ?thesis
                  by simp
              qed
              have stb: "uint (static_len_'' t3) \<le> 14 * int (toks_len (cur_toks s)) + 66"
              proof -
                have g0: "gbl_bnd s1 0 t1"
                  using p1 by blast
                have g1: "gbl_bnd t1 1 t2"
                  using p2 by blast
                have g2: "bbt_bnd t2 t3"
                  using p3 by blast
                have stv: "sint (static_tree_C (descs_'' s1.[0])) = 634" "sint (static_tree_C (descs_'' t1.[1])) = 922"
                  using ds1 ds1t unfolding descs_ok_def by simp_all
                obtain W0 where A0: "static_len_'' t1 = static_len_'' s1 + word_of_int W0" "0 \<le> W0"
                    "W0 \<le> 1442000 * 286" "W0 \<le> 14 * (\<Sum>k<286. uint (freq_C (trees_'' s1.[k]))) + 26"
                  using g0 descs_vals(1,2)[OF ds1, simplified] stv unfolding gbl_bnd_def Let_def by auto
                obtain W1 where A1: "static_len_'' t2 = static_len_'' t1 + word_of_int W1" "0 \<le> W1"
                    "W1 \<le> 1442000 * 30" "W1 \<le> 18 * (\<Sum>k<30. uint (freq_C (trees_'' t1.[573 + k]))) + 26"
                  using g1 descs_vals(4,5)[OF ds1t, simplified] stv unfolding gbl_bnd_def Let_def by auto
                have A2: "static_len_'' t3 = static_len_'' t2"
                  using g2 unfolding bbt_bnd_def by blast
                have "static_len_'' t3 = word_of_int (W0 + W1)"
                  by (simp only: A2 A1(1) A0(1) z1 of_int_add add_0_left)
                then have sw: "uint (static_len_'' t3) = W0 + W1"
                  using A0(2,3) A1(2,3) uint_wi_eq[of "W0 + W1"] by simp
                have vts': "\<forall>t \<in> set (cur_toks s). valid_token t"
                  using tv unfolding ts buf_toks_def by simp
                have F0: "(\<Sum>k<286. uint (freq_C (trees_'' s1.[k]))) = int (length (cur_toks s)) + 1"
                proof -
                  have "(\<Sum>k<286. uint (freq_C (trees_'' s1.[k]))) =
                      (\<Sum>k<286. int (length (filter (\<lambda>t. tk_lsym t = k) (cur_toks s))) + (if k = 256 then 1 else 0))"
                  proof (intro sum.cong refl)
                    fix k :: nat
                    assume "k \<in> {..<286}"
                    then have "unat (freq_C (trees_'' s1.[k])) = length (filter (\<lambda>t. tk_lsym t = k) (cur_toks s)) + (if k = 256 then 1 else 0)"
                      using fq unfolding freq_ok_def s1sel by simp
                    from arg_cong[where f = int, OF this]
                    show "uint (freq_C (trees_'' s1.[k])) =
                        int (length (filter (\<lambda>t. tk_lsym t = k) (cur_toks s))) + (if k = 256 then 1 else 0)"
                      by simp
                  qed
                  also have "\<dots> = int (\<Sum>k<286. length (filter (\<lambda>t. tk_lsym t = k) (cur_toks s))) + 1"
                    by (simp add: sum.distrib)
                  also have "(\<Sum>k<286. length (filter (\<lambda>t. tk_lsym t = k) (cur_toks s))) = length (cur_toks s)"
                    by (rule sum_count_eq) (use vts' lsym_lt in blast)
                  finally show ?thesis .
                qed
                have F1: "(\<Sum>k<30. uint (freq_C (trees_'' t1.[573 + k]))) =
                    int (length (filter (\<lambda>t. tk_dsym t \<noteq> None) (cur_toks s)))"
                proof -
                  have "(\<Sum>k<30. uint (freq_C (trees_'' t1.[573 + k]))) =
                      (\<Sum>k<30. int (length (filter (\<lambda>t. tk_dsym t = Some k) (cur_toks s))))"
                  proof (intro sum.cong refl)
                    fix k :: nat
                    assume "k \<in> {..<30}"
                    then have "unat (freq_C (trees_'' t1.[573 + k])) = length (filter (\<lambda>t. tk_dsym t = Some k) (cur_toks s))"
                      using fr1 fq unfolding freq_ok_def s1sel by simp
                    from arg_cong[where f = int, OF this]
                    show "uint (freq_C (trees_'' t1.[573 + k])) = int (length (filter (\<lambda>t. tk_dsym t = Some k) (cur_toks s)))"
                      by simp
                  qed
                  also have "\<dots> = int (\<Sum>k<30. length (filter (\<lambda>t. tk_dsym t = Some k) (cur_toks s)))"
                    by simp
                  also have "(\<Sum>k<30. length (filter (\<lambda>t. tk_dsym t = Some k) (cur_toks s))) =
                      length (filter (\<lambda>t. tk_dsym t \<noteq> None) (cur_toks s))"
                    by (rule sum_count_opt) (use vts' freq_nz(2)[OF fq] in blast)
                  finally show ?thesis .
                qed
                have "14 * length (cur_toks s) + 18 * length (filter (\<lambda>t. tk_dsym t \<noteq> None) (cur_toks s)) \<le>
                    14 * toks_len (cur_toks s)"
                  by (rule toks_cost[OF vts'])
                then have "14 * int (length (cur_toks s)) + 18 * int (length (filter (\<lambda>t. tk_dsym t \<noteq> None) (cur_toks s))) \<le>
                    14 * int (toks_len (cur_toks s))"
                  by linarith
                then show ?thesis
                  using sw A0(4) A1(4) F0 F1 by linarith
              qed
              have Hst: "fb_stored buf sl eof \<bullet> t3 \<lbrace>\<lambda>Res v t. fb_tail buf pad eof \<bullet> t \<lbrace>\<lambda>r. fb_post s B buf sl pad eof\<rbrace>\<rbrace>"
                if bm: "buf \<noteq> - 1"
              proof -
                have b0: "0 \<le> buf" and w: "win_ok s (nat buf) (unat sl)" and bn: "nat buf + unat sl < 2 ^ 32"
                  and n16: "unat sl < 65536"
                  using st[OF bm] by simp_all
                have ws1: "win_ok s1 (nat buf) (unat sl) = win_ok s (nat buf) (unat sl)"
                  "wbytes s1 (nat buf) (unat sl) = wbytes s (nat buf) (unat sl)"
                  unfolding s1_def fl_st_def win_ok_def wbytes_def by simp_all
                have w3: "win_ok t3 (nat buf) (unat sl)" and wb3: "wbytes t3 (nat buf) (unat sl) = wbytes s (nat buf) (unat sl)"
                  using F3(9,10) ws1 w by simp_all
                have c3: "0 \<le> sint (compressed_len_'' t3)" "sint (compressed_len_'' t3) \<le> 2 ^ 63 - 2 ^ 42"
                  using c cl3 by simp_all
                show ?thesis
                  apply (rule runs_to_weaken[OF fb_stored_correct[OF bw3 m3 e w3 b0 bn n16 c3]])
                  apply (timed 20 \<open>clarsimp\<close>)
                  subgoal premises q for u
                  proof -
                    have cf: "cframe t3 u"
                      using q by simp
                    have ts3: "tables_ok u" "static_ok u" "descs_ok u"
                      using cframe_keep[OF cf] tb3 st3 ds3 by simp_all
                    have bo: "blk_ok (Stored (wbytes s (nat buf) (unat sl)))"
                      using n16 by (simp add: wbytes_def)
                    show ?thesis
                      apply (rule runs_to_weaken[OF tail_step[where sl = sl and b = "Stored (wbytes s (nat buf) (unat sl))"]])
                                  using q wb3 apply simp
                                 using q apply simp
                                using dframe_trans[OF df3 cframe_dframe[OF cf]] apply simp
                               using ts3 apply simp_all
                           using q cl3 apply simp
                          using q cl3 uint_ge_0[of sl] apply (simp add: toks_len_map_Lit; linarith)
                         using c apply simp
                       using bo apply simp
                      using bm apply simp
                      done
                  qed
                  done
              qed
              have tv3: "\<forall>k < unat (last_lit_'' t3). valid_token (tok t3 k)"
                using tv n3 tk3 by simp
              have vts: "\<forall>t \<in> set (cur_toks s). valid_token t"
                using tv unfolding ts buf_toks_def by simp
              have c3: "0 \<le> sint (compressed_len_'' t3)" "sint (compressed_len_'' t3) \<le> 2 ^ 63 - 2 ^ 42"
                using c cl3 by simp_all
              have Hsa: "fb_static eof \<bullet> t3 \<lbrace>\<lambda>Res v t. fb_tail buf pad eof \<bullet> t \<lbrace>\<lambda>r. fb_post s B buf sl pad eof\<rbrace>\<rbrace>"
              proof -
                have pre3: "cb_pre fixed_lit_lens fixed_dist_lens 634 922 t3"
                proof (rule cb_preI[OF tb3 static_tree_ok[OF st3]])
                  show "257 \<le> length fixed_lit_lens" "fixed_lit_lens ! 256 \<noteq> 0" "(634::int) < 735"
                    using length_fixed(1) fixed_lit_nth_ne[of 256] by simp_all
                  show "tok_mem t3"
                    by (rule tm3)
                  show "\<forall>k < unat (last_lit_'' t3). codes_cover fixed_lit_lens fixed_dist_lens (tok t3 k)"
                    using tv3 fixed_cover by blast
                  show "etabs_ok t3"
                    by (rule et3)
                qed
                have ol3: "uint (static_len_'' t3) < 2 ^ 30"
                  using olb by simp
                show ?thesis
                  apply (rule runs_to_weaken[OF fb_static_correct[OF bw3 m3 e pre3 c3 ol3]])
                  apply (timed 20 \<open>clarsimp\<close>)
                  subgoal premises q for u
                  proof -
                    have cf: "cframe t3 u"
                      using q by simp
                    have ts3: "tables_ok u" "static_ok u" "descs_ok u"
                      using cframe_keep[OF cf] tb3 st3 ds3 by simp_all
                    show ?thesis
                      apply (rule runs_to_weaken[OF tail_step[where sl = sl and b = "Fixed (cur_toks s)"]])
                                  using q n3 toks3 apply simp
                                 using q apply simp
                                using dframe_trans[OF df3 cframe_dframe[OF cf]] apply simp
                               using ts3 apply simp_all
                          using q cl3 apply simp
                         using q cl3 stb apply simp
                        using c apply simp
                      using vts apply simp
                      done
                  qed
                  done
              qed
              have Hdy: "fb_dyn eof mbi \<bullet> t3 \<lbrace>\<lambda>Res v t. fb_tail buf pad eof \<bullet> t \<lbrace>\<lambda>r. fb_post s B buf sl pad eof\<rbrace>\<rbrace>"
                if ob: "(0xA + opt_len_'' t3 >> 3) < (0xA + static_len_'' t3 >> 3)"
              proof -
                have osl: "uint (opt_len_'' t3) \<le> uint (static_len_'' t3)"
                  using lenb_mono[OF _ _ ob] olb by blast
                have nL: "nat mxL < 286" "256 \<le> nat mxL" and nD: "nat mxD < 30"
                  using m286 L256 d30 by simp_all
                have lenL: "length lsL = Suc (nat mxL)" and lenD: "length lsD = Suc (nat mxD)"
                  by (simp_all add: lsL_def lsD_def)
                have t3L: "\<forall>k \<le> nat mxL. trees_'' t3.[k] = trees_'' t1.[k]"
                  using fr3 tL nL by simp
                have t3D: "\<forall>k \<le> nat mxD. trees_'' t3.[573 + k] = trees_'' t2.[573 + k]"
                  using fr3 nL nD by simp
                have LLe: "LL = lsL"
                  unfolding LL_def lsL_def
                proof (rule map_cong)
                  fix x
                  assume "x \<in> set [0..<Suc (nat mxL)]"
                  then have "x < 573"
                    using nL by auto
                  then show "unat (len_C (trees_'' t2.[x])) = unat (len_C (trees_'' t1.[x]))"
                    using tL by simp
                qed simp
                have LT3: "map (\<lambda>k. unat (len_C (trees_'' t3.[k]))) [0..<nat (mxL + 1)] = LL"
                proof -
                  have "nat (mxL + 1) = Suc (nat mxL)"
                    using m0 by simp
                  then show ?thesis
                    unfolding LLe lsL_def using t3L by (intro map_cong) auto
                qed
                have DT3: "map (\<lambda>k. unat (len_C (trees_'' t3.[573 + k]))) [0..<nat (mxD + 1)] = DD"
                proof -
                  have "nat (mxD + 1) = Suc (nat mxD)"
                    using d0 by simp
                  then show ?thesis
                    unfolding DD_def using t3D by (intro map_cong) auto
                qed
                have DDe: "DD = lsD"
                  unfolding DD_def lsD_def ..
                have to3L: "tree_ok LL 0 t3"
                  unfolding LLe using tree_ok_frame[OF toL] t3L lenL by simp
                have to3D: "tree_ok DD 573 t3"
                  unfolding DDe using tree_ok_frame[OF toD] t3D lenD by simp
                have cc: "\<forall>k < n. codes_cover LL DD (tok s1 k)"
                proof (intro allI impI)
                  fix k
                  assume k: "k < n"
                  have v: "valid_token (tok s1 k)"
                    using tv k by blast
                  have fl: "freq_C (trees_'' s1.[tk_lsym (tok s1 k)]) \<noteq> 0"
                    using fL k by blast
                  have l286: "tk_lsym (tok s1 k) < 286"
                    by (rule lsym_lt[OF v])
                  have nzk: "tk_lsym (tok s1 k) \<le> nat mxL \<and> lsL ! tk_lsym (tok s1 k) \<noteq> 0"
                    using nzL l286 fl by blast
                  show "codes_cover LL DD (tok s1 k)"
                  proof (cases "tok s1 k")
                    case (Lit b)
                    then show ?thesis
                      using nzk unfolding LLe codes_cover_def by simp
                  next
                    case (Copy l d)
                    have fd: "dist_code d < 30 \<and> freq_C (trees_'' s1.[573 + dist_code d]) \<noteq> 0"
                      using fD k Copy by simp
                    have fd1: "freq_C (trees_'' t1.[573 + dist_code d]) \<noteq> 0"
                      using fd fr1 by simp
                    have nzd: "dist_code d \<le> nat mxD \<and> lsD ! dist_code d \<noteq> 0"
                      using nzD fd fd1 by blast
                    show ?thesis
                      using nzk nzd Copy lenL lenD unfolding LLe DDe codes_cover_def by simp
                  qed
                qed
                have pre3: "cb_pre LL DD 0 573 t3"
                proof (rule cb_preI[OF tb3 to3L to3D])
                  show "257 \<le> length LL" "LL ! 256 \<noteq> 0" "(0::int) < 735"
                    using L256 lenL unfolding LLe by simp_all
                  show "tok_mem t3"
                    by (rule tm3)
                  show "\<forall>k < unat (last_lit_'' t3). codes_cover LL DD (tok t3 k)"
                    using cc n3 tk3 by simp
                  show "etabs_ok t3"
                    by (rule et3)
                qed
                have lcd: "sint (max_code_C (descs_'' t3.[0])) + 1 = mxL + 1"
                  "sint (max_code_C (descs_'' t3.[1])) + 1 = mxD + 1"
                  using mcL mcD unfolding dsc3 by (simp_all add: fupdate_def)
                have lL16: "\<forall>x \<in> set LL. x < 16" and lD16: "\<forall>x \<in> set DD. x < 16"
                  using leL leD unfolding LLe DDe by auto
                have gL: "unat (len_C (trees_'' t3.[nat (mxL + 1)])) = 65535"
                proof -
                  have e1: "nat (mxL + 1) = nat mxL + 1"
                    using m0 by simp
                  show ?thesis
                    unfolding e1 using fr3 nL by simp
                qed
                have gD: "unat (len_C (trees_'' t3.[573 + nat (mxD + 1)])) = 65535"
                proof -
                  have e1: "573 + nat (mxD + 1) = 573 + nat mxD + 1"
                    using d0 by simp
                  show ?thesis
                    unfolding e1 using fr3 nD by simp
                qed
                have b8: "\<forall>x \<in> set BT. x < 8"
                  using b7 by auto
                have ol3: "uint (opt_len_'' t3) < 2 ^ 30"
                  using olb by simp
                note FD = fb_dyn_correct[of B t3 eof "mxL + 1" "mxD + 1" mbi, unfolded LT3 DT3 BT_def[symmetric],
                  OF bw3 m3 e c3 ol3 lcd _ _ _ _ mb lL16 lD16 gL gD b8 toB vi pre3]
                have huL: "huft_ok LL" and huD: "huft_ok DD" and huB: "huft_ok BT"
                  using complete_huft_ok[OF kL leL] complete_huft_ok[OF kD leD] complete_huft_ok[of 7 BT] kB b7
                  unfolding LLe DDe by simp_all
                have lBT: "length BT = 19"
                  by (simp add: BT_def)
                have rf: "expand 0 (rle LL @ rle DD) = LL @ DD"
                  using rle_facts(1)[OF lL16] rle_facts(1)[OF lD16] by (simp add: expand_append)
                have vit: "\<forall>it \<in> set (rle LL @ rle DD). valid_item BT it"
                  using rle_facts(2)[OF lL16] rle_facts(2)[OF lD16] vi unfolding valid_item_def item_ok_def by auto
                have vtc: "\<forall>t \<in> set (cur_toks s). valid_token t \<and> codes_cover LL DD t"
                  using tv cc unfolding ts buf_toks_def by auto
                have vd: "valid_dyn (nat (mbi + 1)) BT LL DD (rle LL @ rle DD) (cur_toks s)"
                proof -
                  have "\<forall>k. nat (mbi + 1) \<le> k \<longrightarrow> k < 19 \<longrightarrow> BT ! (Deflate_Spec.border ! k) = 0"
                    using bz mb by simp
                  moreover have "4 \<le> nat (mbi + 1)" "nat (mbi + 1) \<le> 19"
                    using mb by simp_all
                  ultimately show ?thesis
                    unfolding valid_dyn_def using mb lBT b8 huB huL huD lenL lenD nL nD vit rf L256 vtc
                    unfolding LLe DDe by simp
                qed
                show ?thesis
                  apply (rule runs_to_weaken[OF FD])
                      using L256 m0 apply (simp add: le_nat_iff)
                     using m286 apply simp
                    using d0 apply simp
                   using d30 apply simp
                  apply (timed 20 \<open>clarsimp\<close>)
                  subgoal premises q for u
                  proof -
                    have cf: "cframe t3 u"
                      using q by simp
                    have ts3: "tables_ok u" "static_ok u" "descs_ok u"
                      using cframe_keep[OF cf] tb3 st3 ds3 by simp_all
                    show ?thesis
                      apply (rule runs_to_weaken[OF tail_step[where sl = sl and
                        b = "Dyn (nat (mbi + 1)) BT LL DD (rle LL @ rle DD) (cur_toks s)"]])
                                  using q n3 toks3 apply simp
                                 using q apply simp
                                using dframe_trans[OF df3 cframe_dframe[OF cf]] apply simp
                               using ts3 apply simp_all
                          using q cl3 apply simp
                         using q cl3 stb osl apply simp
                        using c apply simp
                      using vd apply simp
                      done
                  qed
                  done
              qed
              show ?thesis
                apply runs_to_vcg
                subgoal using Hst by blast
                subgoal using Hsa by blast
                subgoal using Hst by blast
                subgoal using Hsa by blast
                subgoal using Hdy by (auto simp: not_le)
                done
            qed
            done
        qed
        done
    qed
    done
qed

end

end
