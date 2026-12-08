theory Zip_Fill_Window
  imports Zip_Rsync
begin

section \<open>The LZ77 part: \<open>read_buf\<close>, \<open>fill_window\<close>, \<open>lm_init\<close>, \<open>longest_match\<close>\<close>

context zip_pre
begin

lemma uint_add_small:
  fixes a b :: "32 word"
  assumes "unat a + unat b < 2 ^ 32"
  shows "uint (a + b) = int (unat a + unat b)"
proof -
  have e: "unat (a + b) = unat a + unat b"
    using assms by (simp add: unat_add_lem[symmetric])
  show ?thesis
    by (simp only: uint_nat e)
qed

lemma unat_inc:
  fixes w :: "'a::len word"
  assumes "unat w < 2 ^ LENGTH('a) - 1"
  shows "unat (w + 1) = unat w + 1"
proof -
  have ne: "w \<noteq> - 1"
    using assms unat_minus_one_word[where 'a = 'a] by auto
  show ?thesis
    using unat_Suc2[OF ne] by simp
qed

text \<open>
  \<open>rd_ok inp s\<close>: the input count \<open>bytes_in\<close> and the CRC register describe the input read so far.
\<close>

definition rd_ok :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rd_ok inp s \<longleftrightarrow> sint (bytes_in_'' s) = int (unat (src_pos_'' s)) \<and>
     crc_of (crc_'' s) (take (unat (src_pos_'' s)) inp)"

theorem read_buf'_correct:
  fixes s :: lifted_globals and w size :: "32 word"
  assumes src: "bytes_at s (src_'' s) inp" "unat (src_len_'' s) = length inp" "unat (src_pos_'' s) \<le> length inp"
    and win: "\<forall>j < unat w + unat size. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)" and wsz: "unat w + unat size \<le> 65536"
    and dj: "\<forall>j < 65536. \<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int j)"
    and rd: "rd_ok inp s" and il: "length inp < 2 ^ 59"
  defines "k \<equiv> min (unat size) (length inp - unat (src_pos_'' s))"
  shows "read_buf' w size \<bullet> s \<lbrace>\<lambda>r t. r = Result (int k) \<and>
    (\<exists>h c b. t = s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + word_of_nat k, crc_'' := c, bytes_in_'' := b\<rparr> \<and>
       rd_ok inp t \<and>
       (\<forall>j < k. h (window_'' s +\<^sub>p int (unat w + j)) = inp ! (unat (src_pos_'' s) + j)) \<and>
       (\<forall>p. (\<forall>j < k. p \<noteq> window_'' s +\<^sub>p int (unat w + j)) \<longrightarrow> h p = heap_w8 s p))\<rbrace>"
proof -
  define p0 where "p0 = unat (src_pos_'' s)"
  have k_le: "k \<le> unat size" "p0 + k \<le> length inp"
    unfolding k_def p0_def using src(3) by simp_all
  define I where "I = (\<lambda>(len :: 32 word) (t :: lifted_globals). \<exists>h. unat len \<le> k \<and>
    t = s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len\<rparr> \<and>
    (\<forall>j < unat len. h (window_'' s +\<^sub>p int (unat w + j)) = inp ! (p0 + j)) \<and>
    (\<forall>p. (\<forall>j < unat len. p \<noteq> window_'' s +\<^sub>p int (unat w + j)) \<longrightarrow> h p = heap_w8 s p))"
  have len32: "length inp < 2 ^ LENGTH(addr_bitsize)"
    using src(2) unat_lt2p[of "src_len_'' s"] by simp
  have bi: "sint (bytes_in_'' s) = int p0" and cr: "crc_of (crc_'' s) (take p0 inp)"
    using rd unfolding rd_ok_def p0_def by simp_all
  show ?thesis
    unfolding read_buf'_def
    apply (rule runs_to_bind)
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(len :: 32 word, t :: lifted_globals). k - unat len)"])
    subgoal by simp
    subgoal unfolding I_def by (intro exI[of _ "heap_w8 s"]) simp
    subgoal premises p for len t
    proof -
      obtain h where l: "unat len \<le> k" and t: "t = s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len\<rparr>"
        and wr: "\<forall>j < unat len. h (window_'' s +\<^sub>p int (unat w + j)) = inp ! (p0 + j)"
        and fr: "\<forall>p. (\<forall>j < unat len. p \<noteq> window_'' s +\<^sub>p int (unat w + j)) \<longrightarrow> h p = heap_w8 s p"
        using p unfolding I_def by blast
      have ex: "\<not> (len < size \<and> src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len < src_len_'' s)"
        using p t by simp
      have pl: "unat (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len) = p0 + unat len"
        using l k_le len32 unfolding p0_def by (subst unat_add_lem[THEN iffD1]) simp_all
      have "unat len = k"
      proof (rule ccontr)
        assume "unat len \<noteq> k"
        then have "unat len < unat size" "p0 + unat len < length inp"
          using l k_le unfolding k_def p0_def by auto
        then have "len < size" "src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len < src_len_'' s"
          using pl src(2) by (simp_all add: word_less_nat_alt)
        then show False
          using ex by simp
      qed
      then have lk: "len = word_of_nat k"
        by (metis word_unat.Rep_inverse)
      have lk2: "unat len = k"
        by fact
      have uk: "unat (word_of_nat k :: ulg) = k"
        using lk2 k_le len32 by (simp add: unat_of_nat_eq)
      have lku: "UCAST(32 \<rightarrow> addr_bitsize) len = word_of_nat k"
        using uk lk2 by (simp add: word_unat_eq_iff)
      have tk: "t = s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + word_of_nat k\<rparr>"
        using t lku by simp
      have usp: "unat (src_pos_'' t) = p0 + k"
        using pl lk2 t by simp
      show ?thesis
      proof (cases "k = 0")
        case True
        have rdt: "rd_ok inp t"
          using rd True tk unfolding rd_ok_def p0_def by simp
        have ex: "\<exists>h' c b. t = s\<lparr>heap_w8 := h', src_pos_'' := src_pos_'' s + word_of_nat k, crc_'' := c, bytes_in_'' := b\<rparr> \<and>
           rd_ok inp t \<and>
           (\<forall>j < k. h' (window_'' s +\<^sub>p int (unat w + j)) = inp ! (unat (src_pos_'' s) + j)) \<and>
           (\<forall>p. (\<forall>j < k. p \<noteq> window_'' s +\<^sub>p int (unat w + j)) \<longrightarrow> h' p = heap_w8 s p)"
          using rdt True tk fr lk2
          by (intro exI[of _ h] exI[of _ "crc_'' s"] exI[of _ "bytes_in_'' s"] conjI) simp_all
        show ?thesis
          using ex lk True by runs_to_vcg simp_all
      next
        case False
        have wsel: "window_'' t = window_'' s" "\<And>q. IS_VALID(8 word) t q = IS_VALID(8 word) s q"
          using tk by simp_all
        have uw: "uint w = int (unat w)"
          by (rule uint_nat)
        have pw: "window_'' s +\<^sub>p uint w +\<^sub>p int i = window_'' s +\<^sub>p int (unat w + i)" for i
          by (simp only: uw ptr_add_add8 of_nat_add[symmetric])
        have pw2: "uint w + int j = int (unat w + j)" for j
          by (simp only: uw of_nat_add)
        have vb: "\<forall>i < unat len. IS_VALID(8 word) t (window_'' t +\<^sub>p uint w +\<^sub>p int i)"
        proof (intro allI impI)
          fix i
          assume i: "i < unat len"
          have "IS_VALID(8 word) s (window_'' s +\<^sub>p int (unat w + i))"
            by (rule win[rule_format]) (use i lk2 k_le in simp)
          then show "IS_VALID(8 word) t (window_'' t +\<^sub>p uint w +\<^sub>p int i)"
            unfolding wsel pw .
        qed
        have hb: "heap_bytes t (window_'' t +\<^sub>p uint w) (unat len) = take k (drop p0 inp)"
          unfolding heap_bytes_def wsel pw using wr lk2 k_le tk
          by (intro nth_equalityI) simp_all
        have cr2: "crc_of (crc_step (crc_'' s) (take k (drop p0 inp))) (take (p0 + k) inp)"
          using crc_of_append[OF cr, of "take k (drop p0 inp)"] False k_le by (simp add: take_add)
        have ul: "uint len = int k"
          using lk2 by (simp only: uint_nat)
        have bsum: "sint (bytes_in_'' s) + uint len = int (p0 + k)"
          using bi ul by simp
        have bnd: "int (p0 + k) < 2 ^ 59"
          using k_le il by simp
        have e: "UCAST(32 \<rightarrow> 64 signed) len = word_of_int (uint len)"
          by (rule ucast_eq)
        have sbi: "sint (bytes_in_'' s + UCAST(32 \<rightarrow> 64 signed) len) = int (p0 + k)"
          unfolding e by (subst sint64_add) (use bsum bnd in simp_all)
        have nn: "window_'' t +\<^sub>p uint w \<noteq> NULL"
          using vb False lk2 valid8_nonnull[of t "window_'' t +\<^sub>p uint w"] by (cases "unat len") auto
        have cc: "(if window_'' t +\<^sub>p uint w = NULL then 0
            else crc_step (crc_'' t) (heap_bytes t (window_'' t +\<^sub>p uint w) (unat len))) =
            crc_step (crc_'' s) (take k (drop p0 inp))"
          using nn hb tk by simp
        show ?thesis
          apply simp
          apply runs_to_vcg
          subgoal using lk2 False by simp
          subgoal using lk2 False by simp
          apply (rule runs_to_weaken[OF updcrc'_correct[where p = "window_'' t +\<^sub>p uint w" and s = t and n = len]])
          subgoal using vb by simp
          unfolding cc
          apply clarsimp
          apply runs_to_vcg
          subgoal using tk bsum bnd by (simp add: LONG_MAX_def)
          subgoal using tk bsum bnd by (simp add: LONG_MAX_def)
          subgoal using lk k_le wsz int_eq_sint[where 'a = 32, of k] by simp
          subgoal
            apply (rule exI[of _ h])
            apply (intro conjI)
            subgoal using tk
              by (intro exI[of _ "crc_step (crc_'' s) (take k (drop p0 inp))"]
                  exI[of _ "bytes_in_'' s + UCAST(32 \<rightarrow> 64 signed) len"]) simp
            subgoal
            proof -
              have "bytes_in_'' t = bytes_in_'' s"
                using tk by simp
              then show ?thesis
                using sbi cr2 usp unfolding rd_ok_def by simp
            qed
            subgoal using wr lk2 by (simp add: p0_def)
            subgoal using fr lk2 by simp
            done
          done
      qed
    qed
    subgoal premises p for len t
    proof -
      obtain h where l: "unat len \<le> k" and t: "t = s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len\<rparr>"
        and wr: "\<forall>j < unat len. h (window_'' s +\<^sub>p int (unat w + j)) = inp ! (p0 + j)"
        and fr: "\<forall>p. (\<forall>j < unat len. p \<noteq> window_'' s +\<^sub>p int (unat w + j)) \<longrightarrow> h p = heap_w8 s p"
        using p unfolding I_def by blast
      have c: "len < size" "src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len < src_len_'' s"
        using p t by simp_all
      have pl: "unat (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len) = p0 + unat len"
        using l k_le len32 unfolding p0_def by (subst unat_add_lem[THEN iffD1]) simp_all
      have lt: "unat len < k"
        using c pl src(2) unfolding k_def p0_def by (simp add: word_less_nat_alt)
      have uw: "uint (w + len) = int (unat w + unat len)"
        by (rule uint_add_small) (use lt k_le wsz in simp)
      have up: "uint (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) len) = int (p0 + unat len)"
        by (simp only: uint_nat pl)
      have vw: "IS_VALID(8 word) s (window_'' s +\<^sub>p int (unat w + unat len))"
        by (rule win[rule_format]) (use lt k_le in simp)
      have vs: "IS_VALID(8 word) s (src_'' s +\<^sub>p int (p0 + unat len))"
        using src(1)[unfolded bytes_at_def, rule_format, of "p0 + unat len"] lt k_le by linarith
      have nsrc: "\<forall>j < unat len. src_'' s +\<^sub>p int (p0 + unat len) \<noteq> window_'' s +\<^sub>p int (unat w + j)"
      proof (intro allI impI notI)
        fix j
        assume j: "j < unat len" and e: "src_'' s +\<^sub>p int (p0 + unat len) = window_'' s +\<^sub>p int (unat w + j)"
        have "in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int (unat w + j))"
          unfolding in_buf_def using e lt k_le by (intro exI[of _ "p0 + unat len"]) simp
        moreover have "\<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int (unat w + j))"
          by (rule dj[rule_format]) (use j lt k_le wsz in simp)
        ultimately show False
          by simp
      qed
      have r1: "h (src_'' s +\<^sub>p int (p0 + unat len)) = heap_w8 s (src_'' s +\<^sub>p int (p0 + unat len))"
        by (rule fr[rule_format]) (rule nsrc[rule_format])
      have r2: "heap_w8 s (src_'' s +\<^sub>p int (p0 + unat len)) = inp ! (p0 + unat len)"
        using src(1)[unfolded bytes_at_def, THEN spec[where x = "p0 + unat len"]] lt k_le by linarith
      have rd1: "h (src_'' s +\<^sub>p int (p0 + unat len)) = inp ! (p0 + unat len)"
        using r1 r2 by (rule trans)
      have ul1: "unat (len + 1) = unat len + 1"
        by (rule unat_inc) (use lt k_le wsz in simp)
      have u1: "UCAST(32 \<rightarrow> addr_bitsize) (len + 1) = UCAST(32 \<rightarrow> addr_bitsize) len + 1"
        by (rule ucast_ulg_Suc) (use lt k_le wsz in simp)
      have ne: "\<And>j. j < unat len \<Longrightarrow> window_'' s +\<^sub>p int (unat w + unat len) \<noteq> window_'' s +\<^sub>p int (unat w + j)"
        using ptr_add_inj8[of "window_'' s"] lt k_le wsz by fastforce
      show ?thesis
        unfolding t uw up
        apply runs_to_vcg
        subgoal using vw uw by simp
        subgoal using vs up by simp
        subgoal
          unfolding I_def
          apply (intro exI[of _ "h(window_'' s +\<^sub>p int (unat w + unat len) := inp ! (p0 + unat len))"] conjI)
          subgoal using lt ul1 by simp
          subgoal using rd1 up u1 by (simp add: add.assoc comp_def)
          subgoal using wr ne[THEN not_sym] ul1 by (auto simp: less_Suc_eq)
          subgoal using fr ul1 by (auto simp: less_Suc_eq)
          done
        subgoal using lt ul1 by simp
        done
    qed
    done
qed

subsection \<open>\<open>fill_window\<close>\<close>

definition ce_slide :: "ulg \<Rightarrow> ulg" where
  "ce_slide a = (if a \<noteq> 0xFFFFFFFF then a - 0x8000 else a)"

lemma ce_upd_const: "rsync_chunk_end_''_update f s = rsync_chunk_end_''_update (\<lambda>_. f (rsync_chunk_end_'' s)) s"
  by (cases s) simp

lemma ce_upd_id: "rsync_chunk_end_'' s = c \<Longrightarrow> rsync_chunk_end_''_update (\<lambda>_. c) s = s"
  by (cases s) auto

lemma ce_slide_upd: "rsync_chunk_end_''_update ce_slide s =
  (if rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF then rsync_chunk_end_''_update (\<lambda>a. a - 0x8000) s else s)"
  apply (cases "rsync_chunk_end_'' s = 0xFFFFFFFF")
   apply (subst ce_upd_const, simp add: ce_slide_def ce_upd_id)
  apply (subst (1 2) ce_upd_const, simp add: ce_slide_def)
  done

lemma ce_cond:
  "condition (\<lambda>s. rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF) (modify (rsync_chunk_end_''_update (\<lambda>a. a - 0x8000))) skip =
   modify (rsync_chunk_end_''_update ce_slide)"
  by (rule spec_monad_eqI) (auto simp: runs_to_iff ce_slide_upd)

definition fw_slide :: "32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "fw_slide mr = condition (\<lambda>s::lifted_globals. (0xFEFA::32 word) \<le> strstart_'' s) (do { n::32 word \<leftarrow> whileLoop (\<lambda>(n::32 word) s::lifted_globals. n < (0x8000::32 word)) (\<lambda>n::32 word. do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint n)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (n + (0x8000::32 word)))); modify (\<lambda>s::lifted_globals. heap_w8_update (\<lambda>a::8 word ptr \<Rightarrow> 8 word. a(window_'' s +\<^sub>p uint n := a (window_'' s +\<^sub>p uint (n + (0x8000::32 word))))) s); return (n + 1) }) 0; modify (match_start_''_update (\<lambda>a::32 word. a - (0x8000::32 word))); modify (strstart_''_update (\<lambda>a::32 word. a - (0x8000::32 word))); modify (rsync_chunk_end_''_update ce_slide); guard (\<lambda>s::lifted_globals. 0 \<le> slide_lo + sint (block_start_'' s)); guard (\<lambda>s::lifted_globals. sint (block_start_'' s) \<le> slide_hi); modify (block_start_''_update (\<lambda>a::addr_bitsize signed word. a - 0x8000)); n::32 word \<leftarrow> whileLoop (\<lambda>(n::32 word) s::lifted_globals. n < (0x8000::32 word)) (\<lambda>n::32 word. do { guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint ((0x8000::32 word) + n))); m::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint ((0x8000::32 word) + n)))); modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>h::16 word ptr \<Rightarrow> 16 word. h(prev_'' s +\<^sub>p uint ((0x8000::32 word) + n) := if (0x8000::32 word) \<le> m then UCAST(32 \<rightarrow> 16) (m - (0x8000::32 word)) else UCAST(32 \<rightarrow> 16) 0)) s); return (n + 1) }) 0; n::32 word \<leftarrow> whileLoop (\<lambda>(n::32 word) s::lifted_globals. n < (0x8000::32 word)) (\<lambda>n::32 word. do { guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint n)); m::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint n))); modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>h::16 word ptr \<Rightarrow> 16 word. h(prev_'' s +\<^sub>p uint n := if (0x8000::32 word) \<le> m then UCAST(32 \<rightarrow> 16) (m - (0x8000::32 word)) else UCAST(32 \<rightarrow> 16) 0)) s); return (n + 1) }) 0; return (mr + (0x8000::32 word)) }) (return mr)"

definition fw_read :: "32 word \<Rightarrow> (unit, lifted_globals) res_monad" where
  "fw_read mr = condition (\<lambda>s::lifted_globals. eofile_'' s = 0) (do { w::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. strstart_'' s + lookahead_'' s); ret::int \<leftarrow> read_buf' w mr; n::32 word \<leftarrow> return (word_of_int ret); condition (\<lambda>s::lifted_globals. n = 0 \<or> n = - 1) (do { modify (eofile_''_update (\<lambda>old::32 signed word. 1)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + lookahead_'' s))); modify (\<lambda>s::lifted_globals. heap_w8_update (\<lambda>h::8 word ptr \<Rightarrow> 8 word. h(window_'' s +\<^sub>p uint (strstart_'' s + lookahead_'' s) := 0)) s); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + lookahead_'' s + 1))); modify (\<lambda>s::lifted_globals. heap_w8_update (\<lambda>h::8 word ptr \<Rightarrow> 8 word. h(window_'' s +\<^sub>p uint (strstart_'' s + lookahead_'' s + 1) := 0)) s) }) (modify (lookahead_''_update (\<lambda>a::32 word. a + n))) }) skip"

lemma w2_unroll:
  "whileLoop (\<lambda>m s. m < (2::32 word)) (\<lambda>m. do { guard (\<lambda>s. P m s); modify (F m); return (m + 1) }) 0 =
   do { guard (P 0); modify (F 0); guard (P 1); modify (F 1); return 2 }"
  apply (subst whileLoop_unroll)
  apply (simp add: bind_assoc)
  apply (subst whileLoop_unroll)
  apply (simp add: bind_assoc)
  apply (subst whileLoop_unroll)
  apply (simp add: bind_assoc)
  done

lemma fill_window'_split: "fill_window' = do {
  more::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. (0x10000::32 word) - lookahead_'' s - strstart_'' s);
  more::32 word \<leftarrow> condition (\<lambda>s::lifted_globals. more = - 1) (return (0xFFFFFFFE::32 word)) (fw_slide more);
  fw_read more
}"
  unfolding fill_window'_def fw_slide_def fw_read_def window_size_def w2_unroll ce_cond
  by (simp add: bind_assoc)

definition slide16 :: "16 word \<Rightarrow> 16 word" where
  "slide16 v = (if 32768 \<le> unat v then v - 0x8000 else 0)"

lemma slide16_c: "(if (0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v then UCAST(32 \<rightarrow> 16) (UCAST(16 \<rightarrow> 32) v - 0x8000)
    else UCAST(32 \<rightarrow> 16) 0) = slide16 v"
proof (cases "32768 \<le> unat v")
  case True
  have "(0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v"
    using True by (simp add: word_le_nat_alt unat_ucast_up_simp)
  moreover have "UCAST(32 \<rightarrow> 16) (UCAST(16 \<rightarrow> 32) v - 0x8000) = v - 0x8000"
  proof (rule word_unat_eq_iff[THEN iffD2])
    have le: "(0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v"
      using True by (simp add: word_le_nat_alt unat_ucast_up_simp)
    have a: "unat (UCAST(16 \<rightarrow> 32) v - 0x8000) = unat v - 32768"
      using unat_sub[OF le] by (simp add: unat_ucast_up_simp)
    have le2: "(0x8000::16 word) \<le> v"
      using True by (simp add: word_le_nat_alt)
    have b: "unat (v - 0x8000) = unat v - 32768"
      using unat_sub[OF le2] by simp
    have "unat v < 65536"
      using unat_lt2p[of v] by simp
    then show "unat (UCAST(32 \<rightarrow> 16) (UCAST(16 \<rightarrow> 32) v - 0x8000)) = unat (v - 0x8000)"
      using a b by (simp add: unat_ucast)
  qed
  ultimately show ?thesis
    using True by (simp add: slide16_def)
next
  case False
  have "\<not> (0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v"
    using False by (simp add: word_le_nat_alt unat_ucast_up_simp)
  then show ?thesis
    using False by (simp add: slide16_def)
qed

lemma slide16_c1: "(0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v \<Longrightarrow> UCAST(32 \<rightarrow> 16) (UCAST(16 \<rightarrow> 32) v - 0x8000) = slide16 v"
  using slide16_c[of v] by simp

lemma slide16_c2: "\<not> (0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v \<Longrightarrow> UCAST(32 \<rightarrow> 16) (0::32 word) = slide16 v"
  using slide16_c[of v] by simp

lemma slide16_c3: "\<not> (0x8000::32 word) \<le> UCAST(16 \<rightarrow> 32) v \<Longrightarrow> slide16 v = 0"
  using slide16_c2[of v] by simp

lemma slide16_loop:
  fixes s :: lifted_globals and ix :: "32 word \<Rightarrow> int" and base :: nat
  assumes ixe: "\<And>n. unat n < 32768 \<Longrightarrow> ix n = int (base + unat n)" and bb: "base + 32768 \<le> 65536"
    and v: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
  shows "(whileLoop (\<lambda>(n::32 word) s::lifted_globals. n < (0x8000::32 word))
    (\<lambda>n::32 word. do {
       guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p ix n));
       m::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p ix n)));
       modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>h::16 word ptr \<Rightarrow> 16 word. h(prev_'' s +\<^sub>p ix n :=
         if (0x8000::32 word) \<le> m then UCAST(32 \<rightarrow> 16) (m - (0x8000::32 word)) else UCAST(32 \<rightarrow> 16) 0)) s);
       return (n + 1)
     }) 0 :: (32 word, lifted_globals) res_monad) \<bullet> s \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> (\<exists>h. t = s\<lparr>heap_w16 := h\<rparr> \<and>
       (\<forall>i < 32768. h (prev_'' s +\<^sub>p int (base + i)) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int (base + i)))) \<and>
       (\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' s +\<^sub>p int (base + i)) \<longrightarrow> h p = heap_w16 s p))\<rbrace>"
proof -
  define I where "I = (\<lambda>(n :: 32 word) (t :: lifted_globals). \<exists>h. unat n \<le> 32768 \<and> t = s\<lparr>heap_w16 := h\<rparr> \<and>
       (\<forall>i < unat n. h (prev_'' s +\<^sub>p int (base + i)) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int (base + i)))) \<and>
       (\<forall>p. (\<forall>i < unat n. p \<noteq> prev_'' s +\<^sub>p int (base + i)) \<longrightarrow> h p = heap_w16 s p))"
  have inj: "prev_'' s +\<^sub>p int (base + i) \<noteq> prev_'' s +\<^sub>p int (base + j)" if "i \<noteq> j" "i < 32768" "j < 32768" for i j
    using ptr_add_inj16[of "prev_'' s" "base + i" "base + j"] that bb by auto
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: 32 word, t :: lifted_globals). 32768 - unat n)"])
    subgoal by simp
    subgoal unfolding I_def by (intro exI[of _ "heap_w16 s"]) simp
    subgoal premises p for n t
    proof -
      obtain h where l: "unat n \<le> 32768" and t: "t = s\<lparr>heap_w16 := h\<rparr>"
        and wr: "\<forall>i < unat n. h (prev_'' s +\<^sub>p int (base + i)) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int (base + i)))"
        and fr: "\<forall>p. (\<forall>i < unat n. p \<noteq> prev_'' s +\<^sub>p int (base + i)) \<longrightarrow> h p = heap_w16 s p"
        using p unfolding I_def by blast
      have "unat n = 32768"
        using p l by (simp add: word_less_nat_alt)
      then show ?thesis
        using t wr fr by auto
    qed
    subgoal premises p for n t
    proof -
      obtain h where l: "unat n \<le> 32768" and t: "t = s\<lparr>heap_w16 := h\<rparr>"
        and wr: "\<forall>i < unat n. h (prev_'' s +\<^sub>p int (base + i)) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int (base + i)))"
        and fr: "\<forall>p. (\<forall>i < unat n. p \<noteq> prev_'' s +\<^sub>p int (base + i)) \<longrightarrow> h p = heap_w16 s p"
        using p unfolding I_def by blast
      have lt: "unat n < 32768"
        using p by (simp add: word_less_nat_alt)
      have ix: "ix n = int (base + unat n)"
        by (rule ixe[OF lt])
      have vv: "IS_VALID(16 word) s (prev_'' s +\<^sub>p int (base + unat n))"
        by (rule v[rule_format]) (use lt bb in simp)
      have old: "h (prev_'' s +\<^sub>p int (base + unat n)) = heap_w16 s (prev_'' s +\<^sub>p int (base + unat n))"
      proof (rule fr[THEN spec, THEN mp], intro allI impI)
        fix i
        assume i: "i < unat n"
        show "prev_'' s +\<^sub>p int (base + unat n) \<noteq> prev_'' s +\<^sub>p int (base + i)"
          by (rule inj) (use i lt in auto)
      qed
      have ul1: "unat (n + 1) = unat n + 1"
        by (rule unat_inc) (use lt in simp)
      show ?thesis
        unfolding t ix
        apply runs_to_vcg
        subgoal using vv by simp
        subgoal
          unfolding I_def
          apply (intro exI[of _ "h(prev_'' s +\<^sub>p int (base + unat n) := slide16 (heap_w16 s (prev_'' s +\<^sub>p int (base + unat n))))"] conjI)
          subgoal using lt ul1 by simp
          subgoal using old by (simp add: slide16_c1 slide16_c3 comp_def)
          subgoal using wr inj lt ul1 by (auto simp: less_Suc_eq)
          subgoal using fr ul1 by (auto simp: less_Suc_eq)
          done
        subgoal using lt ul1 by simp
        subgoal
          unfolding I_def
          apply (intro exI[of _ "h(prev_'' s +\<^sub>p int (base + unat n) := slide16 (heap_w16 s (prev_'' s +\<^sub>p int (base + unat n))))"] conjI)
          subgoal using lt ul1 by simp
          subgoal using old by (simp add: slide16_c1 slide16_c3 comp_def)
          subgoal using wr inj lt ul1 by (auto simp: less_Suc_eq)
          subgoal using fr ul1 by (auto simp: less_Suc_eq)
          done
        subgoal using lt ul1 by simp
        done
    qed
    done
qed

lemma copy8_loop:
  fixes s :: lifted_globals
  assumes v: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
  shows "(whileLoop (\<lambda>(n::32 word) s::lifted_globals. n < (0x8000::32 word))
    (\<lambda>n::32 word. do {
       guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint n));
       guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (n + (0x8000::32 word))));
       modify (\<lambda>s::lifted_globals. heap_w8_update (\<lambda>a::8 word ptr \<Rightarrow> 8 word.
         a(window_'' s +\<^sub>p uint n := a (window_'' s +\<^sub>p uint (n + (0x8000::32 word))))) s);
       return (n + 1)
     }) 0 :: (32 word, lifted_globals) res_monad) \<bullet> s \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> (\<exists>h. t = s\<lparr>heap_w8 := h\<rparr> \<and>
       (\<forall>i < 32768. h (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))) \<and>
       (\<forall>p. (\<forall>i < 32768. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h p = heap_w8 s p))\<rbrace>"
proof -
  define I where "I = (\<lambda>(n :: 32 word) (t :: lifted_globals). \<exists>h. unat n \<le> 32768 \<and> t = s\<lparr>heap_w8 := h\<rparr> \<and>
       (\<forall>i < unat n. h (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))) \<and>
       (\<forall>p. (\<forall>i < unat n. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h p = heap_w8 s p))"
  have inj: "window_'' s +\<^sub>p int i \<noteq> window_'' s +\<^sub>p int j" if "i \<noteq> j" "i < 65536" "j < 65536" for i j
    using ptr_add_inj8[of "window_'' s" i j] that by auto
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: 32 word, t :: lifted_globals). 32768 - unat n)"])
    subgoal by simp
    subgoal unfolding I_def by (intro exI[of _ "heap_w8 s"]) simp
    subgoal premises p for n t
    proof -
      obtain h where l: "unat n \<le> 32768" and t: "t = s\<lparr>heap_w8 := h\<rparr>"
        and wr: "\<forall>i < unat n. h (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))"
        and fr: "\<forall>p. (\<forall>i < unat n. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h p = heap_w8 s p"
        using p unfolding I_def by blast
      have "unat n = 32768"
        using p l by (simp add: word_less_nat_alt)
      then show ?thesis
        using t wr fr by auto
    qed
    subgoal premises p for n t
    proof -
      obtain h where l: "unat n \<le> 32768" and t: "t = s\<lparr>heap_w8 := h\<rparr>"
        and wr: "\<forall>i < unat n. h (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))"
        and fr: "\<forall>p. (\<forall>i < unat n. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h p = heap_w8 s p"
        using p unfolding I_def by blast
      have lt: "unat n < 32768"
        using p by (simp add: word_less_nat_alt)
      have u1: "uint n = int (unat n)"
        by (rule uint_nat)
      have u2: "uint (n + 0x8000) = int (unat n + 32768)"
        using uint_add_small[of n "0x8000"] lt by simp
      have v1: "IS_VALID(8 word) s (window_'' s +\<^sub>p int (unat n))"
        by (rule v[rule_format]) (use lt in simp)
      have v2: "IS_VALID(8 word) s (window_'' s +\<^sub>p int (unat n + 32768))"
        by (rule v[rule_format]) (use lt in simp)
      have old: "h (window_'' s +\<^sub>p int (unat n + 32768)) = heap_w8 s (window_'' s +\<^sub>p int (unat n + 32768))"
      proof (rule fr[THEN spec, THEN mp], intro allI impI)
        fix i
        assume i: "i < unat n"
        show "window_'' s +\<^sub>p int (unat n + 32768) \<noteq> window_'' s +\<^sub>p int i"
          by (rule inj) (use i lt in auto)
      qed
      have ul1: "unat (n + 1) = unat n + 1"
        by (rule unat_inc) (use lt in simp)
      have neq: "\<forall>i < unat n. window_'' s +\<^sub>p int i \<noteq> window_'' s +\<^sub>p int (unat n)"
      proof (intro allI impI)
        fix i
        assume "i < unat n"
        then show "window_'' s +\<^sub>p int i \<noteq> window_'' s +\<^sub>p int (unat n)"
          by (intro inj) (use lt in auto)
      qed
      show ?thesis
        unfolding t u1 u2
        apply runs_to_vcg
        subgoal using v1 by simp
        subgoal using v2 by simp
        subgoal
          unfolding I_def
          apply (intro exI[of _ "h(window_'' s +\<^sub>p int (unat n) := heap_w8 s (window_'' s +\<^sub>p int (unat n + 32768)))"] conjI)
          subgoal using lt ul1 by simp
          subgoal using old by (simp add: comp_def)
          subgoal using wr neq lt ul1 by (auto simp: less_Suc_eq)
          subgoal using fr ul1 by (auto simp: less_Suc_eq)
          done
        subgoal using lt ul1 by simp
        done
    qed
    done
qed

definition slid :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "slid s t \<longleftrightarrow> (\<exists>h8 h16. t = (block_start_''_update (\<lambda>a. a - 0x8000) (rsync_chunk_end_''_update ce_slide (strstart_''_update (\<lambda>a. a - 0x8000)
      (match_start_''_update (\<lambda>a. a - 0x8000) (s\<lparr>heap_w8 := h8\<rparr>)))))\<lparr>heap_w16 := h16\<rparr> \<and>
     (\<forall>i < 32768. h8 (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))) \<and>
     (\<forall>p. (\<forall>i < 32768. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h8 p = heap_w8 s p) \<and>
     (\<forall>i < 65536. h16 (prev_'' s +\<^sub>p int i) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int i))) \<and>
     (\<forall>p. (\<forall>i < 65536. p \<noteq> prev_'' s +\<^sub>p int i) \<longrightarrow> h16 p = heap_w16 s p))"

lemma fw_slide_correct:
  fixes s :: lifted_globals
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and bs: "- 2147450880 \<le> sint (block_start_'' s)" "sint (block_start_'' s) \<le> 2147516415"
  shows "fw_slide mr \<bullet> s \<lbrace>\<lambda>r t. if 0xFEFA \<le> strstart_'' s then r = Result (mr + 0x8000) \<and> slid s t
    else r = Result mr \<and> t = s\<rbrace>"
  unfolding fw_slide_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF copy8_loop[OF v8]])
  apply (timed 20 \<open>clarsimp\<close>)
  subgoal premises p for h8
  proof -
    have wr: "\<forall>i < 32768. h8 (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))"
      and fr: "\<forall>p. (\<forall>i < 32768. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h8 p = heap_w8 s p"
      and c: "0xFEFA \<le> strstart_'' s"
      using p by (timed 30 \<open>simp_all\<close>)
    define u1 where "u1 = block_start_''_update (\<lambda>a. a - 0x8000) (rsync_chunk_end_''_update ce_slide (strstart_''_update (\<lambda>a. a - 0x8000)
      (match_start_''_update (\<lambda>a. a - 0x8000) (s\<lparr>heap_w8 := h8\<rparr>))))"
    have v1: "\<forall>j < 65536. IS_VALID(16 word) u1 (prev_'' u1 +\<^sub>p int j)"
      using v16 unfolding u1_def by simp
    have bb2: "(32768::nat) + 32768 \<le> 65536"
      by simp
    note L2 = slide16_loop[where ix = "\<lambda>n. uint ((0x8000::32 word) + n)" and base = 32768, OF _ _ v1]
    have ix2: "\<And>n. unat n < 32768 \<Longrightarrow> uint ((0x8000::32 word) + n) = int (32768 + unat n)"
      using uint_add_small[of "0x8000"] by simp
    show ?thesis
      apply runs_to_vcg
      subgoal using bs by simp
      subgoal using bs by simp
      apply (fold u1_def)
      apply (rule runs_to_weaken[OF L2[OF ix2 bb2]])
       apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for r2 t2
      proof -
        obtain h2 where t2: "t2 = u1\<lparr>heap_w16 := h2\<rparr>"
          and w2': "\<forall>i < 32768. h2 (prev_'' u1 +\<^sub>p int (32768 + i)) = slide16 (heap_w16 u1 (prev_'' u1 +\<^sub>p int (32768 + i)))"
          and f2': "\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' u1 +\<^sub>p int (32768 + i)) \<longrightarrow> h2 p = heap_w16 u1 p"
          using q by (timed 30 \<open>blast\<close>)
        obtain v2 where r2: "r2 = Result v2"
          using q by (timed 30 \<open>blast\<close>)
        have pu: "prev_'' u1 = prev_'' s" "heap_w16 u1 = heap_w16 s"
          unfolding u1_def by simp_all
        have w2: "\<forall>i < 32768. h2 (prev_'' s +\<^sub>p int (32768 + i)) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int (32768 + i)))"
          and f2: "\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)) \<longrightarrow> h2 p = heap_w16 s p"
          using w2' f2' unfolding pu by (timed 30 \<open>simp_all\<close>)
        define u2 where "u2 = u1\<lparr>heap_w16 := h2\<rparr>"
        have v2: "\<forall>j < 65536. IS_VALID(16 word) u2 (prev_'' u2 +\<^sub>p int j)"
          using v16 unfolding u2_def u1_def by simp
        have ix3: "\<And>n. unat n < 32768 \<Longrightarrow> uint n = int (0 + unat n)"
          by (simp only: uint_nat add_0)
        note L3 = slide16_loop[where ix = uint and base = 0, OF ix3 _ v2]
        have inj: "prev_'' s +\<^sub>p int i \<noteq> prev_'' s +\<^sub>p int j" if "i \<noteq> j" "i < 65536" "j < 65536" for i j
          using ptr_add_inj16[of "prev_'' s" i j] that by auto
        show ?thesis
          unfolding t2 r2
          apply simp
          apply (fold u2_def)
          apply (rule runs_to_bind, rule runs_to_weaken[OF L3])
          subgoal by simp
          apply (timed 20 \<open>clarsimp\<close>)
          subgoal premises r for r3 t3
          proof -
            obtain h3 where t3: "t3 = u2\<lparr>heap_w16 := h3\<rparr>"
              and w3': "\<forall>i < 32768. h3 (prev_'' u2 +\<^sub>p int (0 + i)) = slide16 (heap_w16 u2 (prev_'' u2 +\<^sub>p int (0 + i)))"
              and f3': "\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' u2 +\<^sub>p int (0 + i)) \<longrightarrow> h3 p = heap_w16 u2 p"
              using r by (timed 30 \<open>blast\<close>)
            obtain v3 where r3: "r3 = Result v3"
              using r by (timed 30 \<open>blast\<close>)
            have pu2: "prev_'' u2 = prev_'' s" "heap_w16 u2 = h2"
              unfolding u2_def u1_def by simp_all
            have w3: "\<forall>i < 32768. h3 (prev_'' s +\<^sub>p int i) = slide16 (h2 (prev_'' s +\<^sub>p int i))"
              and f3: "\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' s +\<^sub>p int i) \<longrightarrow> h3 p = h2 p"
              using w3' f3' unfolding pu2 by (timed 30 \<open>simp_all\<close>)
            have pv: "\<forall>i < 65536. h3 (prev_'' s +\<^sub>p int i) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int i))"
            proof (intro allI impI)
              fix i :: nat
              assume i: "i < 65536"
              show "h3 (prev_'' s +\<^sub>p int i) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int i))"
              proof (cases "i < 32768")
                case True
                have "h2 (prev_'' s +\<^sub>p int i) = heap_w16 s (prev_'' s +\<^sub>p int i)"
                proof (rule f2[THEN spec, THEN mp], intro allI impI)
                  fix j :: nat
                  assume "j < 32768"
                  then show "prev_'' s +\<^sub>p int i \<noteq> prev_'' s +\<^sub>p int (32768 + j)"
                    by (intro inj) (use True in auto)
                qed
                then show ?thesis
                  using w3 True by simp
              next
                case False
                have "h3 (prev_'' s +\<^sub>p int i) = h2 (prev_'' s +\<^sub>p int i)"
                proof (rule f3[THEN spec, THEN mp], intro allI impI)
                  fix j :: nat
                  assume "j < 32768"
                  then show "prev_'' s +\<^sub>p int i \<noteq> prev_'' s +\<^sub>p int j"
                    by (intro inj) (use False i in auto)
                qed
                moreover have "h2 (prev_'' s +\<^sub>p int i) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int i))"
                proof -
                  have e: "32768 + (i - 32768) = i"
                    using False by simp
                  show ?thesis
                    using w2[rule_format, of "i - 32768"] False i unfolding e by simp
                qed
                ultimately show ?thesis
                  using False by simp
              qed
            qed
            have pf: "\<forall>p. (\<forall>i < 65536. p \<noteq> prev_'' s +\<^sub>p int i) \<longrightarrow> h3 p = heap_w16 s p"
            proof (intro allI impI)
              fix p
              assume a: "\<forall>i < 65536. p \<noteq> prev_'' s +\<^sub>p int i"
              have "h3 p = h2 p"
                using f3 a by simp
              moreover have "h2 p = heap_w16 s p"
              proof (rule f2[THEN spec, THEN mp], intro allI impI)
                fix j :: nat
                assume "j < 32768"
                then show "p \<noteq> prev_'' s +\<^sub>p int (32768 + j)"
                  using a[rule_format, of "32768 + j"] by simp
              qed
              ultimately show "h3 p = heap_w16 s p"
                by simp
            qed
            have teq: "t3 = (block_start_''_update (\<lambda>a. a - 0x8000) (rsync_chunk_end_''_update ce_slide (strstart_''_update (\<lambda>a. a - 0x8000)
                (match_start_''_update (\<lambda>a. a - 0x8000) (s\<lparr>heap_w8 := h8\<rparr>)))))\<lparr>heap_w16 := h3\<rparr>"
              unfolding t3 u2_def u1_def by (timed 30 \<open>simp\<close>)
            have "slid s t3"
              unfolding slid_def
              by (rule exI[of _ h8], rule exI[of _ h3], intro conjI) (fact teq wr fr pv pf)+
            then show ?thesis
              unfolding r3 using c by simp
          qed
          done
      qed
      done
  qed
  done

definition fr_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "fr_erase y = y\<lparr>heap_w8 := (\<lambda>_. 0), src_pos_'' := 0, lookahead_'' := 0, eofile_'' := 0,
     max_lazy_match_'' := 0, good_match_'' := 0, nice_match_'' := 0, max_chain_length_'' := 0,
     crc_'' := 0, bytes_in_'' := 0, rsync_sum_'' := 0, rsync_chunk_end_'' := 0\<rparr>"

definition fr_post :: "byte list \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fr_post inp mr s t \<longleftrightarrow> fr_erase t = fr_erase s \<and> rd_ok inp t \<and>
     rsync_chunk_end_'' t = rsync_chunk_end_'' s \<and> rsync_'' t = rsync_'' s \<and>
     (eofile_'' s \<noteq> 0 \<longrightarrow> t = s) \<and>
     (eofile_'' s = 0 \<longrightarrow> (let k = min (unat mr) (length inp - unat (src_pos_'' s));
        b = unat (strstart_'' s) + unat (lookahead_'' s); wl = (if k = 0 then 2 else k) in
        unat (src_pos_'' t) = unat (src_pos_'' s) + k \<and> unat (lookahead_'' t) = unat (lookahead_'' s) + k \<and>
        eofile_'' t = (if k = 0 then 1 else 0) \<and>
        (\<forall>j < k. heap_w8 t (window_'' s +\<^sub>p int (b + j)) = inp ! (unat (src_pos_'' s) + j)) \<and>
        (k = 0 \<longrightarrow> heap_w8 t (window_'' s +\<^sub>p int b) = 0 \<and> heap_w8 t (window_'' s +\<^sub>p int (b + 1)) = 0) \<and>
        (\<forall>p. (\<forall>j < wl. p \<noteq> window_'' s +\<^sub>p int (b + j)) \<longrightarrow> heap_w8 t p = heap_w8 s p)))"

lemma fw_read_correct:
  fixes s :: lifted_globals and mr :: "32 word"
  assumes src: "bytes_at s (src_'' s) inp" "unat (src_len_'' s) = length inp" "unat (src_pos_'' s) \<le> length inp"
    and win: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and dj: "\<forall>j < 65536. \<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int j)"
    and sz: "unat (strstart_'' s) + unat (lookahead_'' s) + unat mr \<le> 65536"
    and m1: "1 \<le> unat mr" and e2: "unat (strstart_'' s) + unat (lookahead_'' s) + 2 \<le> 65536"
    and rd: "rd_ok inp s" and il: "length inp < 2 ^ 59"
  shows "fw_read mr \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> fr_post inp mr s t\<rbrace>"
proof -
  define b where "b = unat (strstart_'' s) + unat (lookahead_'' s)"
  define k where "k = min (unat mr) (length inp - unat (src_pos_'' s))"
  have ub: "unat (strstart_'' s + lookahead_'' s) = b"
    unfolding b_def using sz by (simp add: unat_add_lem[symmetric])
  have win': "\<forall>j < unat (strstart_'' s + lookahead_'' s) + unat mr. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    using win sz ub b_def by simp
  have wsz: "unat (strstart_'' s + lookahead_'' s) + unat mr \<le> 65536"
    using sz ub b_def by simp
  note RB = read_buf'_correct[OF src win' wsz dj rd il, folded k_def]
  have k1: "k \<le> unat mr" "k < 2 ^ 32 - 1"
    unfolding k_def using unat_lt2p[of mr] sz by simp_all
  have nk: "(word_of_nat k = (0::32 word) \<or> word_of_nat k = (- 1 :: 32 word)) \<longleftrightarrow> k = 0"
  proof -
    have u: "unat (word_of_nat k :: 32 word) = k"
      using k1 by (simp add: unat_of_nat_eq)
    have "word_of_nat k \<noteq> (- 1 :: 32 word)"
    proof
      assume "word_of_nat k = (- 1 :: 32 word)"
      then have "unat (word_of_nat k :: 32 word) = unat (- 1 :: 32 word)"
        by simp
      then show False
        using u k1 unat_minus_one_word[where 'a = 32] by simp
    qed
    moreover have "(word_of_nat k = (0::32 word)) \<longleftrightarrow> k = 0"
    proof
      assume "word_of_nat k = (0::32 word)"
      then have "unat (word_of_nat k :: 32 word) = 0"
        by simp
      then show "k = 0"
        using u by simp
    qed simp
    ultimately show ?thesis
      by simp
  qed
  show ?thesis
    unfolding fw_read_def
    apply runs_to_vcg
    subgoal premises e0
      apply (rule runs_to_weaken[OF RB])
      apply (timed 20 \<open>clarsimp\<close>)
      subgoal premises q for h cv bv
      proof -
        have uS: "uint (strstart_'' s + lookahead_'' s) = int b"
          using ub by (simp only: uint_nat)
        have wr: "\<forall>j < k. h (window_'' s +\<^sub>p int (b + j)) = inp ! (unat (src_pos_'' s) + j)"
          and fr: "\<forall>p. (\<forall>j < k. p \<noteq> window_'' s +\<^sub>p int (b + j)) \<longrightarrow> h p = heap_w8 s p"
          using q ub uS by simp_all
        have rdq: "rd_ok inp (s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + word_of_nat k, crc_'' := cv, bytes_in_'' := bv\<rparr>)"
          using q by simp
        have uS1: "uint (strstart_'' s + lookahead_'' s + 1) = int (b + 1)"
        proof -
          have "unat (strstart_'' s + lookahead_'' s + 1) = b + 1"
            using ub e2 unfolding b_def by (simp add: unat_inc)
          then show ?thesis
            by (simp only: uint_nat)
        qed
        have v0: "IS_VALID(8 word) s (window_'' s +\<^sub>p int b)"
          by (rule win[rule_format]) (use e2 in \<open>simp add: b_def\<close>)
        have v1: "IS_VALID(8 word) s (window_'' s +\<^sub>p int (b + 1))"
          by (rule win[rule_format]) (use e2 in \<open>simp add: b_def\<close>)
        have uk: "unat (word_of_nat k :: 32 word) = k"
          using k1 by (simp add: unat_of_nat_eq)
        have ukl: "unat (word_of_nat k :: ulg) = k"
          using k1 by (simp add: unat_of_nat_eq)
        have ul: "unat (lookahead_'' s + word_of_nat k) = unat (lookahead_'' s) + k"
        proof -
          have a: "unat (lookahead_'' s) + unat (word_of_nat k :: 32 word) < 2 ^ LENGTH(32)"
            using uk sz k1 by simp
          have "unat (lookahead_'' s + word_of_nat k) = unat (lookahead_'' s) + unat (word_of_nat k :: 32 word)"
            by (rule unat_add_lem[THEN iffD1, OF a])
          then show ?thesis
            using uk by simp
        qed
        have usp: "unat (src_pos_'' s + word_of_nat k) = unat (src_pos_'' s) + k"
        proof -
          have "unat (src_pos_'' s) + k \<le> length inp"
            unfolding k_def using src(3) by simp
          moreover have "length inp < 2 ^ LENGTH(addr_bitsize)"
            using src(2) unat_lt2p[of "src_len_'' s"] by simp
          ultimately have a: "unat (src_pos_'' s) + unat (word_of_nat k :: ulg) < 2 ^ LENGTH(addr_bitsize)"
            using ukl by simp
          have "unat (src_pos_'' s + word_of_nat k) = unat (src_pos_'' s) + unat (word_of_nat k :: ulg)"
            by (rule unat_add_lem[THEN iffD1, OF a])
          then show ?thesis
            using ukl by simp
        qed
        show ?thesis
        proof (cases "k = 0")
          case True
          have h0: "h = heap_w8 s"
            using fr True by (intro ext) simp
          have ne: "window_'' s +\<^sub>p int b \<noteq> window_'' s +\<^sub>p int (b + 1)"
            using ptr_add_inj8[of "window_'' s" b "b + 1"] e2 unfolding b_def by auto
          have fp0: "fr_post inp mr s (heap_w8_update ((\<lambda>h. h(window_'' s +\<^sub>p uint (strstart_'' s + lookahead_'' s + 1) := 0)) \<circ>
              ((\<lambda>h. h(window_'' s +\<^sub>p uint (strstart_'' s + lookahead_'' s) := 0)) \<circ> (\<lambda>_. h)))
              (s\<lparr>src_pos_'' := src_pos_'' s + word_of_nat k, crc_'' := cv, bytes_in_'' := bv, eofile_'' := 1\<rparr>))"
            unfolding uS uS1 fr_post_def Let_def k_def[symmetric] b_def[symmetric]
            using e0 True h0 ne rdq by (auto simp: fr_erase_def rd_ok_def less_Suc_eq numeral_2_eq_2 add.commute)
          show ?thesis
            apply (insert True nk fp0 v0 v1 uS uS1)
            apply runs_to_vcg
                apply simp_all
            done
        next
          case False
          have fp: "fr_post inp mr s (lookahead_''_update (\<lambda>a. a + word_of_nat k)
              (s\<lparr>heap_w8 := h, src_pos_'' := src_pos_'' s + word_of_nat k, crc_'' := cv, bytes_in_'' := bv\<rparr>))"
            using e0 wr fr ul usp False rdq unfolding fr_post_def Let_def k_def[symmetric] b_def[symmetric]
            by (simp add: fr_erase_def rd_ok_def)
          show ?thesis
            apply (insert False nk fp)
            apply runs_to_vcg
                 apply simp_all
            done
        qed
      qed
      done
    subgoal using rd by (simp add: fr_post_def)
    done
qed

lemma rd_ok_cong:
  "src_pos_'' t = src_pos_'' s \<Longrightarrow> crc_'' t = crc_'' s \<Longrightarrow> bytes_in_'' t = bytes_in_'' s \<Longrightarrow>
   rd_ok inp t = rd_ok inp s"
  by (simp add: rd_ok_def)

lemma rd_ok_slid: "slid s u \<Longrightarrow> rd_ok inp u = rd_ok inp s"
  unfolding slid_def by (auto simp: rd_ok_def)

lemma slid_sel:
  assumes "slid s t"
  shows "src_'' t = src_'' s" "src_len_'' t = src_len_'' s" "src_pos_'' t = src_pos_'' s" "window_'' t = window_'' s"
    "prev_'' t = prev_'' s" "lookahead_'' t = lookahead_'' s" "eofile_'' t = eofile_'' s"
    "strstart_'' t = strstart_'' s - 0x8000" "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
  using assms unfolding slid_def by auto

definition fw_post :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fw_post inp s t \<longleftrightarrow> (\<exists>u. (if 65274 \<le> unat (strstart_'' s) then slid s u else u = s) \<and>
     fr_post inp (0x10000 - lookahead_'' s - strstart_'' s + (if 65274 \<le> unat (strstart_'' s) then 0x8000 else 0)) u t)"

theorem fill_window'_correct:
  fixes s :: lifted_globals
  assumes src: "bytes_at s (src_'' s) inp" "unat (src_len_'' s) = length inp" "unat (src_pos_'' s) \<le> length inp"
    and v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and dj: "\<forall>j < 65536. \<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int j)"
    and sz: "unat (strstart_'' s) + unat (lookahead_'' s) \<le> 65536" and la: "unat (lookahead_'' s) < 262"
    and bs: "- 2147450880 \<le> sint (block_start_'' s)" "sint (block_start_'' s) \<le> 2147516415"
    and rd: "rd_ok inp s" and il: "length inp < 2 ^ 59"
  shows "fill_window' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> fw_post inp s t\<rbrace>"
proof -
  define mr where "mr = (0x10000 :: 32 word) - lookahead_'' s - strstart_'' s"
  have umr: "unat mr = 65536 - unat (lookahead_'' s) - unat (strstart_'' s)"
  proof -
    have a: "unat (lookahead_'' s + strstart_'' s) = unat (lookahead_'' s) + unat (strstart_'' s)"
      using sz by (simp add: unat_add_lem[symmetric])
    have b: "lookahead_'' s + strstart_'' s \<le> 0x10000"
      using sz a by (simp add: word_le_nat_alt)
    have "mr = 0x10000 - (lookahead_'' s + strstart_'' s)"
      unfolding mr_def by simp
    then show ?thesis
      using a b by (simp add: unat_sub)
  qed
  have nm1': "0x10001 + (- lookahead_'' s - strstart_'' s) \<noteq> (0::32 word)"
  proof
    assume a: "0x10001 + (- lookahead_'' s - strstart_'' s) = (0::32 word)"
    have e: "0x10001 + (- lookahead_'' s - strstart_'' s) = mr + 1"
      unfolding mr_def by simp
    have "mr + 1 = 0"
      using a e by simp
    then have "mr = - 1"
      using eq_neg_iff_add_eq_0[of mr 1] by simp
    then have "unat mr = 2 ^ 32 - 1"
      using unat_minus_one_word[where 'a = 32] by simp
    then show False
      using umr by simp
  qed
  have fe: "0xFEFA \<le> strstart_'' s \<longleftrightarrow> 65274 \<le> unat (strstart_'' s)"
    by (simp add: word_le_nat_alt)
  have RD: "fw_read v \<bullet> u \<lbrace>\<lambda>r t. r = Result () \<and> fw_post inp s t\<rbrace>"
    if c: "if 0xFEFA \<le> strstart_'' s then v = mr + 0x8000 \<and> slid s u else v = mr \<and> u = s" for v u
  proof (cases "65274 \<le> unat (strstart_'' s)")
    case True
    have vu: "v = mr + 0x8000" and sl: "slid s u"
      using c True fe by simp_all
    note ss = slid_sel[OF sl]
    have uS: "unat (strstart_'' u) = unat (strstart_'' s) - 32768"
    proof -
      have "0x8000 \<le> strstart_'' s"
        using True by (simp add: word_le_nat_alt)
      then show ?thesis
        unfolding ss by (simp add: unat_sub)
    qed
    have uv: "unat v = unat mr + 32768"
    proof -
      have "unat mr + unat (0x8000 :: 32 word) < 2 ^ LENGTH(32)"
        using umr by simp
      then show ?thesis
        unfolding vu by (simp add: unat_add_lem[THEN iffD1])
    qed
    have src': "bytes_at u (src_'' u) inp"
    proof -
      obtain h8 h16 where ueq: "u = (block_start_''_update (\<lambda>a. a - 0x8000) (rsync_chunk_end_''_update ce_slide (strstart_''_update (\<lambda>a. a - 0x8000)
          (match_start_''_update (\<lambda>a. a - 0x8000) (s\<lparr>heap_w8 := h8\<rparr>)))))\<lparr>heap_w16 := h16\<rparr>"
        and fr8: "\<forall>p. (\<forall>i < 32768. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h8 p = heap_w8 s p"
        using sl unfolding slid_def by blast
      have "\<forall>j < length inp. \<forall>i < 32768. src_'' s +\<^sub>p int j \<noteq> window_'' s +\<^sub>p int i"
      proof (intro allI impI)
        fix j i :: nat
        assume j: "j < length inp" and i: "i < 32768"
        have "\<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int i)"
          using dj i by simp
        then show "src_'' s +\<^sub>p int j \<noteq> window_'' s +\<^sub>p int i"
          using j unfolding in_buf_def by auto
      qed
      then show ?thesis
        using src(1) fr8 unfolding ueq bytes_at_def by simp
    qed
    have win': "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
      using v8 unfolding ss by simp
    have dj': "\<forall>j < 65536. \<not> in_buf (src_'' u) (length inp) (window_'' u +\<^sub>p int j)"
      using dj unfolding ss by simp
    have src2: "unat (src_len_'' u) = length inp" "unat (src_pos_'' u) \<le> length inp"
      using src(2,3) unfolding ss by simp_all
    have sz': "unat (strstart_'' u) + unat (lookahead_'' u) + unat v \<le> 65536"
      using uS uv umr sz True unfolding ss by simp
    have m1': "1 \<le> unat v"
      using uv by simp
    have e2': "unat (strstart_'' u) + unat (lookahead_'' u) + 2 \<le> 65536"
      using uS sz la True unfolding ss by simp
    have rd': "rd_ok inp u"
      using rd sl unfolding slid_def rd_ok_def by auto
    show ?thesis
      apply (rule runs_to_weaken[OF fw_read_correct[OF src' src2 win' dj' sz' m1' e2' rd' il]])
      using sl True vu unfolding fw_post_def mr_def by auto
  next
    case False
    have vu: "v = mr" and us: "u = s"
      using c False fe by simp_all
    have sz': "unat (strstart_'' s) + unat (lookahead_'' s) + unat mr \<le> 65536"
      using umr sz by simp
    have m1': "1 \<le> unat mr"
      using umr la False by simp
    have e2': "unat (strstart_'' s) + unat (lookahead_'' s) + 2 \<le> 65536"
      using la False by simp
    show ?thesis
      unfolding vu us
      apply (rule runs_to_weaken[OF fw_read_correct[OF src v8 dj sz' m1' e2' rd il]])
      using False unfolding fw_post_def mr_def by auto
  qed
  show ?thesis
    unfolding fill_window'_split mr_def[symmetric]
    apply runs_to_vcg
    subgoal using nm1' by simp
    apply (rule runs_to_weaken[OF fw_slide_correct[OF v8 v16 bs]])
    apply (timed 20 \<open>clarsimp\<close>)
    using RD by (simp add: fe mr_def split: if_splits)
qed

end

end
