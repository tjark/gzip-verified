theory Unzip_Header
  imports Gzip.Unzip_Total_Block Gzip.Gzip_Spec
begin

section \<open>Reading the gzip header: \<open>get_byte\<close>, \<open>discard_input_bytes\<close>, \<open>get_method\<close>\<close>

context gzip_all_global_addresses
begin

subsection \<open>Reading single bytes\<close>

text \<open>\<open>rd_ok cs q s\<close>: the input reader is at byte \<open>q\<close> of \<open>cs\<close>.\<close>

definition rd_ok :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rd_ok cs q s \<longleftrightarrow> src_ok cs s \<and> inb_ok cs q s \<and> outcnt_'' s = 0"

lemma rd_ok_eof0: "rd_ok cs q s \<Longrightarrow> q \<le> length cs \<Longrightarrow> src_eof_'' s = 0"
  by (auto simp: rd_ok_def inb_ok_def eof_ok_def)

theorem get_byte'_correct:
  assumes rd: "rd_ok cs q s"
  shows "get_byte' \<bullet> s \<lbrace>\<lambda>r t. r = Result (pbyte8 cs q) \<and> rd_ok cs (Suc q) t \<and> dec_frame s t\<rbrace>"
proof -
  have sok: "src_ok cs s" and ib: "inb_ok cs q s" and oc: "outcnt_'' s = 0 \<or> q < length cs"
    using rd by (simp_all add: rd_ok_def)
  have v: "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (inptr_'' s))" if T: "inptr_'' s < insize_'' s"
  proof -
    have "unat (inptr_'' s) < 32768"
      using ib T by (simp add: inb_ok_def word_less_nat_alt)
    moreover have "\<forall>j<32768. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int j)"
      using sok by (simp add: src_ok_def valid_buf_def)
    ultimately have "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int (unat (inptr_'' s)))"
      by blast
    then show ?thesis by simp
  qed
  show ?thesis
    unfolding get_byte'_def
    apply (rule runs_to_condition)
    subgoal premises p
      apply runs_to_vcg
      using v[OF p] inb_ok_take[OF ib p] sok rd by (simp_all add: rd_ok_def dec_frame_def dec_erase_def)
    subgoal premises p
    proof -
      have sp: "unat (src_pos_'' s) = min (length cs) q"
        using inb_ok_empty[OF ib p] .
      have eo: "eof_ok cs q s"
        using ib by (simp add: inb_ok_def)
      show ?thesis
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF fill_inbuf'_correct[OF sok sp oc]])
        apply clarsimp
        subgoal premises f for t
          using src_ok_filled[OF sok f] inb_ok_filled[OF f eo] dec_erase_filled(1,2)[OF f] filled_outcnt[OF f]
            filled_mono[OF f] rd
          by (simp add: rd_ok_def dec_frame_def)
        done
    qed
    done
qed

lemma exn_bind_goal:
  "f v \<bullet> t \<lbrace>Q\<rbrace> \<Longrightarrow> (\<forall>v'. Result v = Result v' \<longrightarrow> f v' \<bullet> t \<lbrace>Q\<rbrace>) \<and> (\<forall>e. Result v = Exn e \<longrightarrow> P e)"
  by simp

lemma liftE_res:
  fixes f :: "('a, lifted_globals) res_monad"
  assumes "f \<bullet> s \<lbrace>\<lambda>r t. \<forall>v. r = Result v \<longrightarrow> P v t\<rbrace>"
  shows "liftE f \<bullet> s \<lbrace>\<lambda>r t. \<exists>v. r = Result v \<and> P v t\<rbrace>"
proof -
  have "f \<bullet> s \<lbrace>\<lambda>r t. \<exists>v. map_exception_or_result (\<lambda>x. undefined) id r = Result v \<and> P v t\<rbrace>"
  proof (rule runs_to_weaken[OF assms])
    fix r :: "(unit, 'a) exception_or_result" and t
    assume a: "\<forall>v. r = Result v \<longrightarrow> P v t"
    from res_unit_ex[of r] obtain v where "r = Result v" ..
    then show "\<exists>v. map_exception_or_result (\<lambda>x. undefined) id r = Result v \<and> P v t"
      using a by simp
  qed
  then show ?thesis
    unfolding runs_to_liftE_iff .
qed

lemma res_bind_goal:
  "f v \<bullet> t \<lbrace>Q\<rbrace> \<Longrightarrow> (\<forall>v'. Result v = Result v' \<longrightarrow> f v' \<bullet> t \<lbrace>Q\<rbrace>) \<and>
    (\<forall>e. Result v = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow> Q (Exception e) t)"
  by simp

text \<open>
  \<open>try_byte\<close>: like \<open>get_byte\<close>, but it returns \<open>EOF\<close> at the end of the input. The state after
  \<open>EOF\<close> only keeps the frame: the decompressor stops reading then.
\<close>

theorem try_byte'_correct:
  assumes rd: "rd_ok cs q s"
  shows "try_byte' \<bullet> s \<lbrace>\<lambda>r t. dec_frame s t \<and> src_eof_'' t = src_eof_'' s \<and>
    (if q < length cs then r = Result (uint (cs ! q)) \<and> rd_ok cs (Suc q) t else r = Result (- 1))\<rbrace>"
proof -
  have sok: "src_ok cs s" and ib: "inb_ok cs q s"
    using rd by (simp_all add: rd_ok_def)
  have v: "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (inptr_'' s))" if T: "inptr_'' s < insize_'' s"
  proof -
    have "unat (inptr_'' s) < 32768"
      using ib T by (simp add: inb_ok_def word_less_nat_alt)
    moreover have "\<forall>j<32768. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int j)"
      using sok by (simp add: src_ok_def valid_buf_def)
    ultimately have "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int (unat (inptr_'' s)))"
      by blast
    then show ?thesis by simp
  qed
  show ?thesis
    unfolding try_byte'_def
    apply (rule runs_to_condition)
    subgoal premises p
    proof -
      have ql: "q < length cs"
        using ib p by (auto simp: inb_ok_def Let_def word_less_nat_alt)
      show ?thesis
        apply runs_to_vcg
        using v[OF p] inb_ok_take[OF ib p] sok rd ql
        by (simp_all add: rd_ok_def dec_frame_def dec_erase_def pbyte8_def)
    qed
    subgoal premises p
    proof -
      have sp: "unat (src_pos_'' s) = min (length cs) q"
        using inb_ok_empty[OF ib p] .
      have eo: "eof_ok cs q s"
        using ib by (simp add: inb_ok_def)
      show ?thesis
        apply (rule runs_to_weaken[OF fill_inbuf'_gen[where e = 1, OF sok sp, simplified]])
        subgoal premises w for r t
        proof (cases "q < length cs")
          case True
          then have r: "r = Result (uint (cs ! q))" and f: "filled cs q s t"
            using w by (simp_all add: pbyte8_def)
          have "src_eof_'' t = src_eof_'' s"
            using f True by (auto simp: filled_def eof_upd_def)
          then show ?thesis
            using True r src_ok_filled[OF sok f] inb_ok_filled[OF f eo] dec_erase_filled(1,2)[OF f] filled_outcnt[OF f] rd
              \<open>src_eof_'' t = src_eof_'' s\<close>
            by (simp add: rd_ok_def dec_frame_def)
        next
          case False
          then show ?thesis
            using w by (auto simp: eof_none_def dec_frame_def dec_erase_def)
        qed
        done
    qed
    done
qed

text \<open>\<open>input_eof\<close> ungets the byte that \<open>fill_inbuf\<close> read.\<close>

lemma inb_ok_unget:
  assumes f: "filled cs q s t" and q: "q < length cs" and eo: "eof_ok cs q s"
  shows "inb_ok cs q (t\<lparr>inptr_'' := 0\<rparr>)"
proof -
  obtain h n sp where t: "t = s\<lparr>heap_w8 := h, insize_'' := n, inptr_'' := 1, src_pos_'' := sp,
      src_eof_'' := eof_upd cs q s\<rparr>"
    and n: "1 \<le> unat n" "unat n \<le> 32768"
    and hv: "\<forall>j<unat n. h (inbuf_'' s +\<^sub>p int j) = pbyte8 cs (q + j)"
    and sp: "unat sp = min (length cs) (q + unat n)" and pad: "length cs < q + unat n \<longrightarrow> unat n = 1"
    using f by (auto simp: filled_def)
  show ?thesis
    unfolding t inb_ok_def inb_hist_def Let_def
    using n hv sp pad q eo by (auto simp: eof_upd_def eof_ok_def)
qed

text \<open>
  \<open>input_eof\<close> after at least one byte has been read: it tells whether the input is exhausted,
  and otherwise keeps the reader where it is.
\<close>

theorem input_eof'_correct:
  assumes rd: "rd_ok cs q s" and q0: "0 < q"
  shows "input_eof' \<bullet> s \<lbrace>\<lambda>r t. dec_frame s t \<and> src_eof_'' t = src_eof_'' s \<and>
    (if length cs \<le> q then r = Result 1 else r = Result 0 \<and> rd_ok cs q t)\<rbrace>"
proof -
  have sok: "src_ok cs s" and ib: "inb_ok cs q s"
    using rd by (simp_all add: rd_ok_def)
  have isz: "unat (insize_'' s) \<le> 32768" and slen: "unat (src_len_'' s) = length cs"
    and fe: "fill_end s"
    using ib sok by (simp_all add: inb_ok_def src_ok_def)
  show ?thesis
  proof (cases "inptr_'' s = insize_'' s")
    case False
    have "unat (inptr_'' s) \<le> unat (insize_'' s)"
      using ib by (simp add: inb_ok_def)
    then have "inptr_'' s \<le> insize_'' s"
      by (simp add: word_le_nat_alt)
    then have "inptr_'' s < insize_'' s"
      using False by (rule order_le_neq_trans)
    then have ql: "q < length cs"
      using ib by (auto simp: inb_ok_def Let_def word_less_nat_alt)
    show ?thesis
      unfolding input_eof'_def
      using False ql rd by runs_to_vcg simp_all
  next
    case True
    have sp: "unat (src_pos_'' s) = min (length cs) q"
      using inb_ok_empty[OF ib] True by simp
    show ?thesis
    proof (cases "insize_'' s = 0x8000")
      case False
      have "length cs \<le> q"
      proof (cases "insize_'' s = 0")
        case True
        then have "src_pos_'' s = 0"
          using fe by simp
        then show ?thesis
          using sp q0 by simp
      next
        case nz: False
        have "insize_'' s \<le> 0x8000"
          using isz by (simp add: word_le_nat_alt)
        then have "insize_'' s < 0x8000"
          using False by (rule order_le_neq_trans)
        then have "unat (insize_'' s) < 32768"
          by (simp add: word_less_nat_alt)
        moreover have "0 < unat (insize_'' s)"
          using nz by (simp add: unat_gt_0)
        ultimately have "src_pos_'' s = src_len_'' s"
          using fe by simp
        then show ?thesis
          using sp slen by simp
      qed
      then show ?thesis
        unfolding input_eof'_def
        using True False by runs_to_vcg simp_all
    next
      case full: True
      have eo: "eof_ok cs q s"
        using ib by (simp add: inb_ok_def)
      show ?thesis
        unfolding input_eof'_def
        apply runs_to_vcg
        using True full apply simp_all
        apply (rule runs_to_weaken[OF fill_inbuf'_gen[where e = 1, OF sok sp, simplified]])
        subgoal premises w for r t
        proof (cases "q < length cs")
          case lt: True
          then have r: "r = Result (uint (cs ! q))" and f: "filled cs q s t"
            using w by (simp_all add: pbyte8_def)
          have "src_eof_'' t = src_eof_'' s"
            using f lt by (auto simp: filled_def eof_upd_def)
          moreover have "rd_ok cs q (t\<lparr>inptr_'' := 0\<rparr>)"
            using src_ok_filled[OF sok f] inb_ok_unget[OF f lt eo] filled_outcnt[OF f] rd
            by (simp add: rd_ok_def src_ok_def bytes_at_def valid_buf_def)
          moreover have "dec_frame s (t\<lparr>inptr_'' := 0\<rparr>)"
            using dec_erase_filled(1,2)[OF f] calculation by (simp add: dec_frame_def dec_erase_def)
          moreover have "uint (cs ! q) \<noteq> - 1"
            using uint_ge_0[of "cs ! q"] by linarith
          ultimately show ?thesis
            using r lt
            apply runs_to_vcg
            apply (simp_all add: runs_to_modify_iff)
            done
        next
          case False
          then show ?thesis
            using w by runs_to_vcg (auto simp: eof_none_def dec_frame_def dec_erase_def)
        qed
        done
    qed
  qed
qed

subsection \<open>The header buffer \<open>hdr\<close>\<close>

text \<open>\<open>hdr[0..13)\<close> is valid and lies outside the input buffer and the compressed data.\<close>

definition hdr_ok :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "hdr_ok cs s \<longleftrightarrow> (\<forall>j<13. IS_VALID(8 word) s (hdr_'' s +\<^sub>p int j) \<and>
     \<not> in_buf (inbuf_'' s) 32768 (hdr_'' s +\<^sub>p int j) \<and> \<not> in_buf (src_'' s) (length cs) (hdr_'' s +\<^sub>p int j))"

text \<open>Reading the header changes only the input state, \<open>hdr\<close> and the CRC.\<close>

definition hd_frame :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "hd_frame s t \<longleftrightarrow> (dec_erase t)\<lparr>crc_'' := 0\<rparr> = (dec_erase s)\<lparr>crc_'' := 0\<rparr> \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<and> \<not> in_buf (hdr_'' s) 13 p \<longrightarrow> heap_w8 t p = heap_w8 s p)"

lemma hd_frame_refl [simp]: "hd_frame s s"
  by (simp add: hd_frame_def)

lemma hd_frame_sel:
  assumes "hd_frame s t"
  shows "inbuf_'' t = inbuf_'' s" "hdr_'' t = hdr_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "heap_typing t = heap_typing s"
proof -
  have e: "(dec_erase t)\<lparr>crc_'' := 0\<rparr> = (dec_erase s)\<lparr>crc_'' := 0\<rparr>"
    using assms by (simp add: hd_frame_def)
  show "inbuf_'' t = inbuf_'' s" "hdr_'' t = hdr_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "heap_typing t = heap_typing s"
    using arg_cong[OF e, of inbuf_''] arg_cong[OF e, of hdr_''] arg_cong[OF e, of src_'']
      arg_cong[OF e, of src_len_''] arg_cong[OF e, of window_''] arg_cong[OF e, of dst_'']
      arg_cong[OF e, of dst_cap_''] arg_cong[OF e, of heap_typing]
    by (simp_all add: dec_erase_def)
qed

lemma hd_frame_trans:
  assumes "hd_frame s t" "hd_frame t u"
  shows "hd_frame s u"
proof -
  have "inbuf_'' t = inbuf_'' s" "hdr_'' t = hdr_'' s"
    using hd_frame_sel[OF assms(1)] by simp_all
  then show ?thesis
    using assms by (auto simp: hd_frame_def)
qed

lemma hd_frame_dec_frame: "dec_frame s t \<Longrightarrow> hd_frame s t"
  by (auto simp: hd_frame_def dec_frame_def)

lemma hd_frame_crc: "hd_frame s (s\<lparr>crc_'' := c\<rparr>)"
  by (simp add: hd_frame_def dec_erase_def)

lemma hd_frame_crc_upd: "hd_frame s0 t \<Longrightarrow> hd_frame s0 (t\<lparr>crc_'' := c\<rparr>)"
  using hd_frame_trans hd_frame_crc by blast

lemma in_buf_hdr_self [simp]: "in_buf p 13 p"
  unfolding in_buf_def by (intro exI[of _ 0]) simp

lemma in_buf_hdr_add [simp]: "0 \<le> a \<Longrightarrow> a < 13 \<Longrightarrow> in_buf p 13 (p +\<^sub>p a)"
  unfolding in_buf_def by (intro exI[of _ "nat a"]) simp

lemma in_buf_hdr: "j < 13 \<Longrightarrow> in_buf p 13 (p +\<^sub>p int j)"
  by (auto simp: in_buf_def)

lemma hd_frame_write:
  assumes "hd_frame s0 t" "in_buf (hdr_'' t) 13 p"
  shows "hd_frame s0 (heap_w8_update (\<lambda>a. a(p := c)) t)"
proof -
  have "hdr_'' t = hdr_'' s0" "inbuf_'' t = inbuf_'' s0"
    using hd_frame_sel[OF assms(1)] by simp_all
  then show ?thesis
    using assms by (auto simp: hd_frame_def dec_erase_def)
qed

lemma src_ok_crc [simp]: "src_ok cs (crc_''_update f s) = src_ok cs s"
  by (simp add: src_ok_def bytes_at_def valid_buf_def)

lemma inb_ok_crc [simp]: "inb_ok cs q (crc_''_update f s) = inb_ok cs q s"
  by (simp add: inb_ok_def inb_hist_def eof_ok_def)

lemma rd_ok_crc [simp]: "rd_ok cs q (crc_''_update f s) = rd_ok cs q s"
  by (simp add: rd_ok_def)

lemma hdr_ok_crc [simp]: "hdr_ok cs (crc_''_update f s) = hdr_ok cs s"
  by (simp add: hdr_ok_def)

lemma hdr_ok_heap [simp]: "hdr_ok cs (heap_w8_update f s) = hdr_ok cs s"
  by (simp add: hdr_ok_def)

text \<open>Writing to \<open>hdr\<close> keeps the reader.\<close>

lemma rd_ok_write [simp]:
  assumes hd: "hdr_ok cs s" and p: "in_buf (hdr_'' s) 13 p"
  shows "rd_ok cs q (heap_w8_update (\<lambda>a. a(p := c)) s) = rd_ok cs q s"
proof -
  obtain j where j: "j < 13" "p = hdr_'' s +\<^sub>p int j"
    using p unfolding in_buf_def by blast
  have ni: "\<not> in_buf (inbuf_'' s) 32768 p" and ns: "\<not> in_buf (src_'' s) (length cs) p"
    using hd j by (simp_all add: hdr_ok_def)
  have ne_src: "src_'' s +\<^sub>p int k \<noteq> p" if "k < length cs" for k
    using ns that unfolding in_buf_def by blast
  have ne_in: "inbuf_'' s +\<^sub>p int k \<noteq> p" if "k < 32768" for k
    using ni that unfolding in_buf_def by blast
  let ?t = "heap_w8_update (\<lambda>a. a(p := c)) s"
  have "src_ok cs ?t = src_ok cs s"
    using ne_src unfolding src_ok_def bytes_at_def valid_buf_def by auto
  moreover have "inb_ok cs q ?t" if "inb_ok cs q s"
    by (rule inb_ok_cong[OF that]) (use ne_in in simp_all)
  moreover have "inb_ok cs q s" if "inb_ok cs q ?t"
    by (rule inb_ok_cong[OF that]) (use ne_in in simp_all)
  moreover have "outcnt_'' ?t = outcnt_'' s"
    by simp
  ultimately show ?thesis
    unfolding rd_ok_def by auto
qed

lemma hdr_ok_dec_frame:
  assumes "hdr_ok cs s" "dec_frame s t"
  shows "hdr_ok cs t"
proof -
  have "inbuf_'' t = inbuf_'' s" "hdr_'' t = hdr_'' s" "src_'' t = src_'' s" "heap_typing t = heap_typing s"
    using hd_frame_sel[OF hd_frame_dec_frame[OF assms(2)]] by simp_all
  then show ?thesis
    using assms(1) by (simp add: hdr_ok_def)
qed

lemma crc_dec_frame: "dec_frame s t \<Longrightarrow> crc_'' t = crc_'' s"
proof -
  assume "dec_frame s t"
  then have "crc_'' (dec_erase t) = crc_'' (dec_erase s)"
    by (simp add: dec_frame_def)
  then show ?thesis
    by (simp add: dec_erase_def)
qed

text \<open>\<open>get_byte\<close> in the header: the reader advances; \<open>hdr\<close> and the CRC are kept.\<close>

lemma get_byte'_hd:
  assumes "rd_ok cs q s" "hdr_ok cs s" "hd_frame s0 s"
  shows "get_byte' \<bullet> s \<lbrace>\<lambda>r t. r = Result (pbyte8 cs q) \<and> rd_ok cs (Suc q) t \<and> hdr_ok cs t \<and>
    hd_frame s0 t \<and> crc_'' t = crc_'' s\<rbrace>"
  apply (rule runs_to_weaken[OF get_byte'_correct[OF assms(1)]])
  using assms(2,3) hdr_ok_dec_frame hd_frame_trans hd_frame_dec_frame crc_dec_frame by blast

subsection \<open>\<open>discard_input_bytes\<close>\<close>

lemma crc_step_snoc:
  assumes "q < length cs"
  shows "crc_step (crc_step 0 (take q cs)) [cs ! q] = crc_step 0 (take (Suc q) cs)"
  using assms by (simp add: crc_step_append take_Suc_conv_app_nth)

lemma hdr_valid: "hdr_ok cs s \<Longrightarrow> j < 13 \<Longrightarrow> IS_VALID(8 word) s (hdr_'' s +\<^sub>p int j)"
  by (simp add: hdr_ok_def)

lemma hdr_valid_num [simp]:
  "hdr_ok cs s \<Longrightarrow> 0 \<le> a \<Longrightarrow> a < 13 \<Longrightarrow> IS_VALID(8 word) s (hdr_'' s +\<^sub>p a)"
  using hdr_valid[of cs s "nat a"] by simp

lemma hdr_valid0 [simp]: "hdr_ok cs s \<Longrightarrow> IS_VALID(8 word) s (hdr_'' s)"
  using hdr_valid[of cs s 0] by simp

lemma updcrc_valid1:
  assumes v: "IS_VALID(8 word) s p"
  shows "updcrc' p 1 \<bullet> s \<lbrace>\<lambda>r t. t = s\<lparr>crc_'' := crc_step (crc_'' s) [heap_w8 s p]\<rparr>\<rbrace>"
proof -
  have nn: "p \<noteq> NULL"
    using valid8_nonnull[OF v] .
  have hb: "heap_bytes s p 1 = [heap_w8 s p]"
    by (simp add: heap_bytes_def)
  show ?thesis
    apply (rule runs_to_weaken[OF updcrc'_correct[where p = p and n = 1 and s = s]])
    subgoal using v by simp
    subgoal using nn hb by simp
    done
qed

text \<open>The reader position as a function of the state.\<close>

definition rd_pos :: "lifted_globals \<Rightarrow> nat" where
  "rd_pos t = unat (src_pos_'' t) - (unat (insize_'' t) - unat (inptr_'' t))"

lemma rd_pos_eq:
  assumes "rd_ok cs q t" "q \<le> length cs"
  shows "rd_pos t = q"
proof -
  have "unat (src_pos_'' t) = min (length cs) (q + (unat (insize_'' t) - unat (inptr_'' t)))"
    "length cs < q + (unat (insize_'' t) - unat (inptr_'' t)) \<longrightarrow> unat (insize_'' t) - unat (inptr_'' t) = 0"
    using assms(1) by (simp_all add: rd_ok_def inb_ok_def Let_def)
  then show ?thesis
    using assms(2) unfolding rd_pos_def by (cases "length cs < q + (unat (insize_'' t) - unat (inptr_'' t))") auto
qed

subsection \<open>\<open>get_method\<close>\<close>

lemma ptr_add_small_eq [simp]:
  fixes p :: "8 word ptr"
  assumes "0 \<le> a" "a < 13" "0 \<le> b" "b < 13"
  shows "(p +\<^sub>p a = p +\<^sub>p b) \<longleftrightarrow> a = b"
proof
  assume e: "p +\<^sub>p a = p +\<^sub>p b"
  have a': "p +\<^sub>p a = p +\<^sub>p int (nat a)" and b': "p +\<^sub>p b = p +\<^sub>p int (nat b)"
    using assms by simp_all
  have lt: "nat a < 2 ^ LENGTH(addr_bitsize)" "nat b < 2 ^ LENGTH(addr_bitsize)"
    using assms ulg_2p32 by (simp_all add: order_less_le_trans)
  have "nat a = nat b"
    by (rule ptr_add_inj8[OF _ lt]) (use e a' b' in simp)
  then show "a = b"
    using assms by simp
qed simp

lemma ptr_add_small_self [simp]:
  fixes p :: "8 word ptr"
  assumes "0 \<le> a" "a < 13"
  shows "(p +\<^sub>p a = p) \<longleftrightarrow> a = 0" "(p = p +\<^sub>p a) \<longleftrightarrow> a = 0"
  using ptr_add_small_eq[OF assms, of 0 p] by auto

text \<open>The state while reading the header that started in \<open>s0\<close>, with the reader at \<open>q\<close>.\<close>

definition hst :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "hst cs p0 s0 q t \<longleftrightarrow> rd_ok cs (p0 + q) t \<and> hdr_ok cs t \<and> hd_frame s0 t"

text \<open>The bytes of a member that starts at \<open>p0\<close>, as \<open>get_byte\<close> reads them.\<close>

lemma pbyte8_drop: "pbyte8 (drop p cs) k = pbyte8 cs (p + k)"
  by (auto simp: pbyte8_def)

lemma hst_write [simp]:
  "hst cs p0 s0 q t \<Longrightarrow> in_buf (hdr_'' t) 13 p \<Longrightarrow> hst cs p0 s0 q (heap_w8_update (\<lambda>a. a(p := c)) t)"
  by (simp add: hst_def hd_frame_write)

lemma hst_crc [simp]: "hst cs p0 s0 q (crc_''_update f t) = hst cs p0 s0 q t"
  by (simp add: hst_def hd_frame_def dec_erase_def)

lemma hst_hdr: "hst cs p0 s0 q t \<Longrightarrow> hdr_'' t = hdr_'' s0"
  by (simp add: hst_def hd_frame_sel)

lemma hst_write2:
  "hst cs p0 s0 q t \<Longrightarrow> in_buf (hdr_'' s0) 13 p \<Longrightarrow> hst cs p0 s0 q (heap_w8_update (\<lambda>a. a(p := c)) t)"
  by (simp add: hst_hdr hst_write)

lemma hst_hdr_ok: "hst cs p0 s0 q t \<Longrightarrow> hdr_ok cs t"
  by (simp add: hst_def)

lemma hdr_not_inbuf:
  assumes "hdr_ok cs s" "in_buf (hdr_'' s) 13 p"
  shows "\<not> in_buf (inbuf_'' s) 32768 p"
proof -
  obtain j where "j < 13" "p = hdr_'' s +\<^sub>p int j"
    using assms(2) unfolding in_buf_def by blast
  then show ?thesis
    using assms(1) unfolding hdr_ok_def by blast
qed

lemma get_byte'_step:
  assumes "hst cs p0 s0 q s"
    and "\<And>t. hst cs p0 s0 (q + 1) t \<Longrightarrow> crc_'' t = crc_'' s \<Longrightarrow> hdr_'' t = hdr_'' s0 \<Longrightarrow>
      (\<forall>p. in_buf (hdr_'' s0) 13 p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<Longrightarrow> P (Result (pbyte8 (drop p0 cs) q)) t"
  shows "get_byte' \<bullet> s \<lbrace>P\<rbrace>"
proof -
  have rd: "rd_ok cs (p0 + q) s" and hd: "hdr_ok cs s" and fr: "hd_frame s0 s"
    using assms(1) by (simp_all add: hst_def)
  show ?thesis
    apply (rule runs_to_weaken[OF get_byte'_correct[OF rd]])
    apply clarsimp
    subgoal for t
    proof -
      assume r1: "rd_ok cs (Suc (p0 + q)) t" and f1: "dec_frame s t"
      have "hst cs p0 s0 (q + 1) t"
        using r1 hdr_ok_dec_frame[OF hd f1] hd_frame_trans[OF fr hd_frame_dec_frame[OF f1]]
        by (simp add: hst_def)
      moreover have "hdr_'' t = hdr_'' s0"
        using hd_frame_sel[OF hd_frame_dec_frame[OF f1]] hd_frame_sel[OF fr] by simp
      moreover have "\<forall>p. in_buf (hdr_'' s0) 13 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
        using f1 hdr_not_inbuf[OF hd] hd_frame_sel[OF fr] by (simp add: dec_frame_def)
      ultimately show ?thesis
        using assms(2) crc_dec_frame[OF f1] unfolding pbyte8_drop by blast
    qed
    done
qed

lemma hst_valid:
  assumes "hst cs p0 s0 q t"
  shows "0 \<le> a \<Longrightarrow> a < 13 \<Longrightarrow> IS_VALID(8 word) t (hdr_'' t +\<^sub>p a)" "IS_VALID(8 word) t (hdr_'' t)"
    "0 \<le> a \<Longrightarrow> a < 13 \<Longrightarrow> IS_VALID(8 word) t (hdr_'' s0 +\<^sub>p a)" "IS_VALID(8 word) t (hdr_'' s0)"
proof -
  have h: "hdr_ok cs t" and e: "hdr_'' t = hdr_'' s0"
    using assms by (simp_all add: hst_def hd_frame_sel)
  show "0 \<le> a \<Longrightarrow> a < 13 \<Longrightarrow> IS_VALID(8 word) t (hdr_'' t +\<^sub>p a)"
    using hdr_valid[OF h, of "nat a"] by simp
  then show "0 \<le> a \<Longrightarrow> a < 13 \<Longrightarrow> IS_VALID(8 word) t (hdr_'' s0 +\<^sub>p a)"
    using e by simp
  show "IS_VALID(8 word) t (hdr_'' t)"
    using hdr_valid[OF h, of 0] by simp
  then show "IS_VALID(8 word) t (hdr_'' s0)"
    using e by simp
qed

lemma flag_bits:
  fixes f :: byte
  assumes "f && 0xE0 = 0"
  shows "uint f AND 32 = 0" "uint f AND 192 = 0"
proof -
  have e: "(0xE0 :: byte) && 32 = 32" "(0xE0 :: byte) && 192 = 192"
    by simp_all
  have "f && 32 = (f && 0xE0) && 32" "f && 192 = (f && 0xE0) && 192"
    using e by (simp_all add: and.assoc)
  then have z: "f && 32 = 0" "f && 192 = 0"
    using assms by simp_all
  show "uint f AND 32 = 0"
    using arg_cong[OF z(1), of uint] by (simp add: uint_and)
  show "uint f AND 192 = 0"
    using arg_cong[OF z(2), of uint] by (simp add: uint_and)
qed

text \<open>The part of \<open>get_method\<close> after the fixed ten header bytes, in pieces.\<close>

definition gm_pre :: "byte \<Rightarrow> ulg \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gm_pre flags stamp = unless (uint flags AND 2 = 0) (do {
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 2));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 2 := 8)) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 3));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 3 := flags)) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 4));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 4 := UCAST(addr_bitsize \<rightarrow> 8) (stamp && 0xFF))) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 5));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 5 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp >> 8) && 0xFF))) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 6));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 6 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp >> 16) && 0xFF))) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 7));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 7 := UCAST(addr_bitsize \<rightarrow> 8) (stamp >> 24))) s);
     ret \<leftarrow> updcrc' NULL 0;
     s \<leftarrow> gets hdr_'';
     ret \<leftarrow> updcrc' s 0xA;
     skip
   })"

definition gm_extra :: "byte \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gm_extra flags = unless (uint flags AND 4 = 0) (do {
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 10));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s +\<^sub>p 10 := c)) s);
     len \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (heap_w8 s (hdr_'' s +\<^sub>p 10)));
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 11));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s +\<^sub>p 11 := c)) s);
     guard (\<lambda>s. unat (heap_w8 s (hdr_'' s +\<^sub>p 11)) < 8388608);
     len \<leftarrow> gets (\<lambda>s. len || SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 11)) << 8));
     unless (uint flags AND 2 = 0) (do {
       s \<leftarrow> gets (\<lambda>s. hdr_'' s +\<^sub>p 10);
       ret \<leftarrow> updcrc' s 2;
       skip
     });
     discard_input_bytes' (ulg_of_u32 len) (UCAST(8 \<rightarrow> 32) flags)
   })"

definition gm_hcrc :: "byte \<Rightarrow> (int, unit, lifted_globals) exn_monad" where
  "gm_hcrc flags = unless (uint flags AND 2 = 0) (do {
     s \<leftarrow> gets hdr_'';
     r \<leftarrow> liftE (updcrc' s 0);
     c \<leftarrow> liftE get_byte';
     ca \<leftarrow> liftE get_byte';
     unless (UCAST(8 \<rightarrow> 32) c || (UCAST(8 \<rightarrow> 32) ca << 8) = u32_of_ulg (r && 0xFFFF)) (do { modify (exit_code_''_update (\<lambda>old. 1)); throw (- 1) })
   })"

definition gm_name :: "byte \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gm_name flags = unless (uint flags AND 8 = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) flags))"

definition gm_comment :: "byte \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gm_comment flags = unless (uint flags AND 16 = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) flags))"

definition gm_tail :: "byte \<Rightarrow> byte \<Rightarrow> ulg \<Rightarrow> (int, int, lifted_globals) exn_monad" where
  "gm_tail m flags stamp = do {
     liftE (gm_pre flags stamp);
     ret \<leftarrow> liftE (gm_extra flags);
     ret \<leftarrow> liftE (gm_name flags);
     ret \<leftarrow> liftE (gm_comment flags);
     gm_hcrc flags;
     return (uint m)
   }"

lemma zstr_end_mono: "zstr_end cs p = Some p' \<Longrightarrow> p < p'"
  by (auto simp: zstr_end_def split: if_splits)

lemma flag_uint:
  fixes f :: byte
  shows "uint f AND 2 = 0 \<longleftrightarrow> \<not> bit f 1" "uint f AND 4 = 0 \<longleftrightarrow> \<not> bit f 2"
    "uint f AND 8 = 0 \<longleftrightarrow> \<not> bit f 3" "uint f AND 16 = 0 \<longleftrightarrow> \<not> bit f 4"
  using and_exp_eq_0_iff_not_bit[of "uint f" 1] and_exp_eq_0_iff_not_bit[of "uint f" 2]
    and_exp_eq_0_iff_not_bit[of "uint f" 3] and_exp_eq_0_iff_not_bit[of "uint f" 4]
  by (simp_all add: bit_uint_iff)

lemma flag_fl:
  fixes f :: byte
  shows "UCAST(8 \<rightarrow> 32) f && 2 = 0 \<longleftrightarrow> \<not> bit f 1"
  using and_exp_eq_0_iff_not_bit[of "UCAST(8 \<rightarrow> 32) f" 1] by (simp add: bit_simps)

lemma stamp_bytes:
  fixes a b c d :: byte
  defines "w \<equiv> ((UCAST(8 \<rightarrow> addr_bitsize) a || (UCAST(8 \<rightarrow> addr_bitsize) b << 8)) || (UCAST(8 \<rightarrow> addr_bitsize) c << 16)) || (UCAST(8 \<rightarrow> addr_bitsize) d << 24)"
  shows "UCAST(addr_bitsize \<rightarrow> 8) (w && 0xFF) = a" "UCAST(addr_bitsize \<rightarrow> 8) ((w >> 8) && 0xFF) = b"
    "UCAST(addr_bitsize \<rightarrow> 8) ((w >> 16) && 0xFF) = c" "UCAST(addr_bitsize \<rightarrow> 8) (w >> 24) = d"
proof -
  have m: "(0xFF :: ulg) = mask 8"
    by (simp add: mask_eq_exp_minus_1)
  show "UCAST(addr_bitsize \<rightarrow> 8) (w && 0xFF) = a" "UCAST(addr_bitsize \<rightarrow> 8) ((w >> 8) && 0xFF) = b"
    "UCAST(addr_bitsize \<rightarrow> 8) ((w >> 16) && 0xFF) = c" "UCAST(addr_bitsize \<rightarrow> 8) (w >> 24) = d"
    unfolding m w_def
    by (rule bit_word_eqI; auto simp: bit_simps dest: bit_imp_le_length)+
qed

lemma updcrc_null:
  "updcrc' NULL n \<bullet> s \<lbrace>\<lambda>r t. t = s\<lparr>crc_'' := 0\<rparr>\<rbrace>"
  by (rule runs_to_weaken[OF updcrc'_correct[where p = NULL and n = n and s = s]]) simp_all

lemma updcrc_valid:
  assumes nn: "p \<noteq> NULL" and v: "\<forall>i < unat n. IS_VALID(8 word) s (p +\<^sub>p int i)"
  shows "updcrc' p n \<bullet> s \<lbrace>\<lambda>r t. r = Result (crc_step (crc_'' s) (heap_bytes s p (unat n))) \<and>
    t = s\<lparr>crc_'' := crc_step (crc_'' s) (heap_bytes s p (unat n))\<rparr>\<rbrace>"
  by (rule runs_to_weaken[OF updcrc'_correct[where p = p and n = n and s = s]]) (use nn v in simp_all)

lemma or_shift8_32:
  fixes a b :: byte
  shows "unat (UCAST(8 \<rightarrow> 32) a || (UCAST(8 \<rightarrow> 32) b << 8)) = unat a + 256 * unat b"
proof -
  let ?x = "UCAST(8 \<rightarrow> 32) a" and ?y = "UCAST(8 \<rightarrow> 32) b << 8"
  have "?x + ?y = ?x || ?y"
    by (rule disjunctive_add) (auto simp: bit_simps dest: bit_imp_le_length)
  moreover have ux: "unat ?x = unat a"
    by (simp add: unat_ucast_up_simp)
  moreover have uy: "unat ?y = unat b * 256"
  proof -
    have "unat b < 256"
      using unat_lt2p[of b] by simp
    moreover have "unat (UCAST(8 \<rightarrow> 32) b) = unat b"
      by (simp add: unat_ucast_up_simp)
    ultimately show ?thesis
      by (simp add: shiftl_t2n unat_mult_lem[THEN iffD1] mult.commute)
  qed
  moreover have "unat (?x + ?y) = unat ?x + unat ?y"
  proof (rule unat_add_lem[THEN iffD1])
    have "unat a < 256" "unat b < 256"
      using unat_lt2p[of a] unat_lt2p[of b] by simp_all
    then show "unat ?x + unat ?y < 2 ^ LENGTH(32)"
      using ux uy by simp
  qed
  ultimately show ?thesis
    by simp
qed

lemma scast_shift8:
  fixes b :: byte
  shows "SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) b << 8) = UCAST(8 \<rightarrow> 32) b << 8"
  by (rule bit_word_eqI) (auto simp: bit_simps dest: bit_imp_le_length)

lemma take2_drop:
  assumes "p + 2 \<le> length cs"
  shows "take 2 (drop p cs) = [cs ! p, cs ! Suc p]"
proof -
  have "drop p cs = cs ! p # cs ! Suc p # drop (Suc (Suc p)) cs"
    using assms by (simp add: Cons_nth_drop_Suc)
  then show ?thesis
    by simp
qed

lemma le_nat2: "le_nat [a, b] = unat a + 256 * unat b"
  by (simp add: le_nat_def)

lemma hst_dec_frame: "hst cs p0 s0 q t \<Longrightarrow> hd_frame t u \<Longrightarrow> rd_ok cs (p0 + q') u \<Longrightarrow> hdr_ok cs u \<Longrightarrow> hst cs p0 s0 q' u"
  by (auto simp: hst_def intro: hd_frame_trans)


lemma hst_heap:
  assumes st: "hst cs p0 s0 q t"
    and f: "\<forall>p. \<not> in_buf (hdr_'' s0) 13 p \<longrightarrow> f (heap_w8 t) p = heap_w8 t p"
  shows "hst cs p0 s0 q (heap_w8_update f t)"
proof -
  have rd: "rd_ok cs (p0 + q) t" and hd: "hdr_ok cs t" and fr: "hd_frame s0 t" and he: "hdr_'' t = hdr_'' s0"
    using st by (simp_all add: hst_def hd_frame_sel)
  have hs: "\<forall>j<13. \<not> in_buf (src_'' t) (length cs) (hdr_'' t +\<^sub>p int j)"
    and hi: "\<forall>j<13. \<not> in_buf (inbuf_'' t) 32768 (hdr_'' t +\<^sub>p int j)"
    using hd by (simp_all add: hdr_ok_def)
  have fs: "f (heap_w8 t) (src_'' t +\<^sub>p int k) = heap_w8 t (src_'' t +\<^sub>p int k)" if "k < length cs" for k
    using f not_in_buf_swap[OF hs that] he by simp
  have fi: "f (heap_w8 t) (inbuf_'' t +\<^sub>p int k) = heap_w8 t (inbuf_'' t +\<^sub>p int k)" if "k < 32768" for k
    using f not_in_buf_swap[OF hi that] he by simp
  have sok: "src_ok cs (heap_w8_update f t)"
    using rd fs unfolding rd_ok_def src_ok_def bytes_at_def valid_buf_def by simp
  have ib: "inb_ok cs (p0 + q) t"
    using rd by (simp add: rd_ok_def)
  have iok: "inb_ok cs (p0 + q) (heap_w8_update f t)"
    by (rule inb_ok_cong[OF ib]) (use fi in simp_all)
  have "hd_frame s0 (heap_w8_update f t)"
    using fr f he by (auto simp: hd_frame_def dec_erase_def)
  then show ?thesis
    using sok iok hd rd by (simp add: hst_def rd_ok_def)
qed

lemma heap_bytes_crc [simp]: "heap_bytes (crc_''_update f s) p n = heap_bytes s p n"
  by (simp add: heap_bytes_def)


lemma less10_cases: "(i :: nat) < 10 \<Longrightarrow> i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7 \<or> i = 8 \<or> i = 9"
  by auto


lemma crc_step0: "crc_step 0 xs = ulg_of_u32 (crc32 xs)"
  by (simp add: crc_step_def crc32_def)


end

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

subsection \<open>The byte \<open>c\<close> of \<open>discard_input_bytes\<close> on the stack\<close>

text \<open>Each iteration of \<open>discard_input_bytes\<close> puts its byte \<open>c\<close> in a fresh stack slot, so that it can
  pass \<open>&c\<close> to \<open>updcrc\<close>; the slot is released at the end of the iteration.\<close>

definition disc_body :: "32 word \<Rightarrow> addr_bitsize word \<Rightarrow> (unit, addr_bitsize word, lifted_globals) exn_monad" where
  "disc_body flg nbytes = heap_w8.assume_with_fresh_stack_ptr 1 (\<lambda>t. UNIV)
     (\<lambda>c. do {
        ret \<leftarrow> liftE get_byte';
        modify (heap_w8_update (\<lambda>h. h(c := ret)));
        liftE (unless (flg && 2 = 0) (do {
          ret \<leftarrow> updcrc' c 1;
          skip
        }));
        condition (\<lambda>s. nbytes \<noteq> - 1)
          (return (nbytes - 1))
          (do {
             condition (\<lambda>s. heap_w8 s c = 0) (throw ()) skip;
             return (- 1)
           })
      })"

lemma discard_eq:
  "discard_input_bytes' n flg = finally (do {
     nbytes \<leftarrow> whileLoop (\<lambda>nbytes s. nbytes \<noteq> 0) (disc_body flg) n;
     skip
   })"
  unfolding discard_input_bytes'_def disc_body_def by (rule refl)

lemma rd_ok_cong8:
  assumes r: "rd_ok cs q x"
    and e: "y\<lparr>heap_w8 := heap_w8 x, heap_typing := heap_typing x\<rparr> = x"
    and vs: "\<forall>k<length cs. IS_VALID(8 word) y (src_'' x +\<^sub>p int k)"
    and vi: "\<forall>k<32768. IS_VALID(8 word) y (inbuf_'' x +\<^sub>p int k)"
    and hs: "\<forall>k<length cs. heap_w8 y (src_'' x +\<^sub>p int k) = heap_w8 x (src_'' x +\<^sub>p int k)"
    and hi: "\<forall>k<32768. heap_w8 y (inbuf_'' x +\<^sub>p int k) = heap_w8 x (inbuf_'' x +\<^sub>p int k)"
  shows "rd_ok cs q y"
proof -
  have f: "src_'' y = src_'' x" "inbuf_'' y = inbuf_'' x" "src_len_'' y = src_len_'' x" "inptr_'' y = inptr_'' x"
    "insize_'' y = insize_'' x" "src_pos_'' y = src_pos_'' x" "src_eof_'' y = src_eof_'' x" "outcnt_'' y = outcnt_'' x"
    using arg_cong[OF e, of src_''] arg_cong[OF e, of inbuf_''] arg_cong[OF e, of src_len_''] arg_cong[OF e, of inptr_'']
      arg_cong[OF e, of insize_''] arg_cong[OF e, of src_pos_''] arg_cong[OF e, of src_eof_''] arg_cong[OF e, of outcnt_'']
    by simp_all
  have sx: "src_ok cs x" and ix: "inb_ok cs q x" and ox: "outcnt_'' x = 0"
    using r by (simp_all add: rd_ok_def)
  have "src_ok cs y"
    using sx vs vi hs f unfolding src_ok_def bytes_at_def valid_buf_def by auto
  moreover have "inb_ok cs q y"
    by (rule inb_ok_cong[OF ix f(2,4,5,6,7)]) (use hi f(2) in simp)
  ultimately show ?thesis
    using ox f(8) by (simp add: rd_ok_def)
qed

lemma zero8: "ZERO(8 word) = 0"
  by (simp add: zero_def from_bytes_def typ_info_word word_tag_def size_of_def word_rcat_def)

lemma disc_step:
  fixes fl :: "32 word" and m :: "addr_bitsize word"
  assumes rd: "rd_ok cs j t" and hd: "hdr_ok cs t"
  shows "disc_body fl m \<bullet> t \<lbrace>\<lambda>r u. rd_ok cs (Suc j) u \<and> hdr_ok cs u \<and> hd_frame t u \<and>
     (fl && 2 = 0 \<longrightarrow> crc_'' u = crc_'' t) \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' u = crc_step (crc_'' t) [pbyte8 cs j]) \<and>
     r = (if m \<noteq> - 1 then Result (m - 1) else if pbyte8 cs j = 0 then Exn () else Result (- 1))\<rbrace>"
  unfolding disc_body_def
  apply (rule w8.runs_to_with_fresh_stack_ptr(1))
  subgoal premises A for d c vs
  proof -
    have a: "(c, d) \<in> stack_allocs 1 \<S> TYPE(8 word) (heap_typing t)"
      using A by simp
    have z0: "heap_w8 t c = 0"
      using A by (simp add: zero8)
    have vo: "ptr_valid d p \<and> p \<noteq> c" if "IS_VALID(8 word) t p" for p
      using acq_valid_old[OF a typ_ne_sb8 that] acq_new_ne[OF a typ_ne_sb8 that] by simp
    have vc: "ptr_valid d c"
      by (rule acq_valid_new[OF a typ_ne_sb8])
    have srcv: "\<forall>k<length cs. IS_VALID(8 word) t (src_'' t +\<^sub>p int k)"
      and inbv: "\<forall>k<32768. IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int k)"
      using rd by (simp_all add: rd_ok_def src_ok_def bytes_at_def valid_buf_def)
    have hdrv: "\<forall>k<13. IS_VALID(8 word) t (hdr_'' t +\<^sub>p int k)"
      using hd by (simp add: hdr_ok_def)
    define A0 where "A0 = heap_w8.stack_ptr_acquire 1 vs c d t"
    have A0e: "A0 = heap_w8_update (\<lambda>h. h(c := vs ! 0)) (t\<lparr>heap_typing := d\<rparr>)"
      by (simp add: A0_def)
    have eA: "A0\<lparr>heap_w8 := heap_w8 t, heap_typing := heap_typing t\<rparr> = t"
      by (simp add: A0e)
    have rdA: "rd_ok cs j A0"
      by (rule rd_ok_cong8[OF rd eA]) (use srcv inbv vo in \<open>simp_all add: A0e\<close>)
    have hdA: "hdr_ok cs A0"
      using hd hdrv vo unfolding hdr_ok_def A0e by simp
    note G = get_byte'_hd[OF rdA hdA hd_frame_refl[of A0]]
    have sA: "inbuf_'' A0 = inbuf_'' t" "hdr_'' A0 = hdr_'' t" "src_'' A0 = src_'' t" "heap_typing A0 = d" "crc_'' A0 = crc_'' t"
      by (simp_all add: A0e)
    define Pm where "Pm = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) u.
      rd_ok cs (Suc j) u \<and> hdr_ok cs u \<and> (dec_erase u)\<lparr>crc_'' := 0\<rparr> = (dec_erase A0)\<lparr>crc_'' := 0\<rparr> \<and>
      (\<forall>p. p \<noteq> c \<longrightarrow> \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> \<not> in_buf (hdr_'' t) 13 p \<longrightarrow> heap_w8 u p = heap_w8 A0 p) \<and>
      (fl && 2 = 0 \<longrightarrow> crc_'' u = crc_'' t) \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' u = crc_step (crc_'' t) [pbyte8 cs j]) \<and>
      r = (if m \<noteq> - 1 then Result (m - 1) else if pbyte8 cs j = 0 then Exn () else Result (- 1)))"
    have fin: "rd_ok cs (Suc j) F \<and> hdr_ok cs F \<and> hd_frame t F \<and>
        (fl && 2 = 0 \<longrightarrow> crc_'' F = crc_'' t) \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' F = crc_step (crc_'' t) [pbyte8 cs j]) \<and>
        r = (if m \<noteq> - 1 then Result (m - 1) else if pbyte8 cs j = 0 then Exn () else Result (- 1))"
      if pm: "Pm r u"
        and F: "F = heap_typing_update (stack_releases (Suc 0) c) (heap_w8_update (\<lambda>h. h(c := ZERO(8 word))) u)" for r u F
    proof -
      have u: "rd_ok cs (Suc j) u" "hdr_ok cs u" "(dec_erase u)\<lparr>crc_'' := 0\<rparr> = (dec_erase A0)\<lparr>crc_'' := 0\<rparr>"
        "\<forall>p. p \<noteq> c \<longrightarrow> \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> \<not> in_buf (hdr_'' t) 13 p \<longrightarrow> heap_w8 u p = heap_w8 A0 p"
        using pm by (simp_all add: Pm_def)
      have sa: "inbuf_'' u = inbuf_'' t" "hdr_'' u = hdr_'' t" "src_'' u = src_'' t" "heap_typing u = d"
        using arg_cong[OF u(3), of inbuf_''] arg_cong[OF u(3), of hdr_''] arg_cong[OF u(3), of src_'']
          arg_cong[OF u(3), of heap_typing] sA
        by (simp_all add: dec_erase_def)
      have hF: "heap_typing F = heap_typing t"
        using rel_typing[OF a] sa(4) by (simp add: F)
      have fF: "inbuf_'' F = inbuf_'' t" "hdr_'' F = hdr_'' t" "src_'' F = src_'' t" "crc_'' F = crc_'' u"
        using sa by (simp_all add: F)
      have hwF: "heap_w8 F = (heap_w8 u)(c := 0)"
        by (simp add: F fun_eq_iff zero8)
      have eF: "F\<lparr>heap_w8 := heap_w8 u, heap_typing := heap_typing u\<rparr> = u"
        unfolding F by (cases u) simp
      have rF: "rd_ok cs (Suc j) F"
        by (rule rd_ok_cong8[OF u(1) eF]) (use srcv inbv vo hF fF sa hwF in \<open>simp_all\<close>)
      have hdF: "hdr_ok cs F"
        using hd hF fF unfolding hdr_ok_def by simp
      have e2: "(dec_erase F)\<lparr>crc_'' := 0\<rparr> = (dec_erase t)\<lparr>crc_'' := 0\<rparr>"
        using u(3) hF unfolding F A0e by (cases u, cases t) (simp add: dec_erase_def)
      have w2: "heap_w8 F p = heap_w8 t p" if "\<not> in_buf (inbuf_'' t) 32768 p" "\<not> in_buf (hdr_'' t) 13 p" for p
      proof (cases "p = c")
        case True
        then show ?thesis
          using hwF z0 by simp
      next
        case False
        then show ?thesis
          using hwF u(4) that by (simp add: A0e)
      qed
      have "hd_frame t F"
        unfolding hd_frame_def using e2 w2 by blast
      then show ?thesis
        using rF hdF fF pm by (simp add: Pm_def)
    qed
    have rdw: "rd_ok cs q (heap_w8_update (\<lambda>h. h(c := x)) ta)" if "rd_ok cs q ta" "hd_frame A0 ta" for q ta x
    proof -
      have sa: "src_'' ta = src_'' t" "inbuf_'' ta = inbuf_'' t" "heap_typing ta = d"
        using hd_frame_sel[OF that(2)] sA by simp_all
      have e: "(heap_w8_update (\<lambda>h. h(c := x)) ta)\<lparr>heap_w8 := heap_w8 ta, heap_typing := heap_typing ta\<rparr> = ta"
        by (cases ta) simp
      show ?thesis
        by (rule rd_ok_cong8[OF that(1) e]) (use srcv inbv vo sa in \<open>simp_all\<close>)
    qed
    have mid: "(do {
        ret \<leftarrow> liftE get_byte';
        modify (heap_w8_update (\<lambda>h. h(c := ret)));
        liftE (unless (fl && 2 = 0) (do {
          ret \<leftarrow> updcrc' c 1;
          skip
        }));
        condition (\<lambda>s. m \<noteq> - 1)
          (return (m - 1))
          (do {
             condition (\<lambda>s. heap_w8 s c = 0) (throw ()) skip;
             return (- 1)
           })
      }) \<bullet> A0 \<lbrace>Pm\<rbrace>"
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF G])
      subgoal premises p for r ta
      proof -
        have q: "r = Result (pbyte8 cs j)" "rd_ok cs (Suc j) ta" "hdr_ok cs ta" "hd_frame A0 ta" "crc_'' ta = crc_'' A0"
          using p by simp_all
        have sa: "inbuf_'' ta = inbuf_'' t" "hdr_'' ta = hdr_'' t" "heap_typing ta = d"
          using hd_frame_sel[OF q(4)] sA by simp_all
        have e1: "(dec_erase ta)\<lparr>crc_'' := 0\<rparr> = (dec_erase A0)\<lparr>crc_'' := 0\<rparr>"
          using q(4) by (simp add: hd_frame_def)
        have hw: "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> \<not> in_buf (hdr_'' t) 13 p \<longrightarrow> heap_w8 ta p = heap_w8 A0 p"
          using q(4) sA unfolding hd_frame_def by simp
        define u2 where "u2 = heap_w8_update (\<lambda>h. h(c := pbyte8 cs j)) ta"
        have tv: "IS_VALID(8 word) u2 c"
          using sa(3) vc by (simp add: u2_def)
        have P2: "rd_ok cs (Suc j) u2" "hdr_ok cs u2" "(dec_erase u2)\<lparr>crc_'' := 0\<rparr> = (dec_erase A0)\<lparr>crc_'' := 0\<rparr>"
          "\<forall>p. p \<noteq> c \<longrightarrow> \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> \<not> in_buf (hdr_'' t) 13 p \<longrightarrow> heap_w8 u2 p = heap_w8 A0 p"
          "heap_w8 u2 c = pbyte8 cs j" "crc_'' u2 = crc_'' t"
          using rdw[OF q(2,4)] q(3) e1 hw q(5) sA unfolding u2_def by (simp_all add: dec_erase_def)
        have P3: "Pm rr (u2\<lparr>crc_'' := C\<rparr>)"
          if "fl && 2 = 0 \<longrightarrow> C = crc_'' t" "fl && 2 \<noteq> 0 \<longrightarrow> C = crc_step (crc_'' t) [pbyte8 cs j]"
            "rr = (if m \<noteq> - 1 then Result (m - 1) else if pbyte8 cs j = 0 then Exn () else Result (- 1))" for rr C
          using P2 that unfolding Pm_def by (simp add: dec_erase_def)
        have P3': "Pm rr u2"
          if "fl && 2 = 0" "rr = (if m \<noteq> - 1 then Result (m - 1) else if pbyte8 cs j = 0 then Exn () else Result (- 1))" for rr
          using P2 that unfolding Pm_def by simp
        show ?thesis
          unfolding q(1)
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms case_exception_or_result_Result)
          apply runs_to_vcg
          subgoal
            apply (rule runs_to_weaken[OF updcrc_valid1[OF tv[unfolded u2_def]]])
            apply simp
            apply runs_to_vcg
            using P3[unfolded u2_def] P2(5,6)[unfolded u2_def] by auto
          using P3'[unfolded u2_def] P2(5)[unfolded u2_def] by auto
      qed
      done
    show ?thesis
      apply (fold A0_def)
      apply (rule runs_to_weaken[OF mid])
      subgoal for r u
        using fin[of r u, OF _ refl] by simp
      done
  qed
  done

subsection \<open>Discarding bytes\<close>

theorem discard_countT:
  fixes n :: "addr_bitsize word" and fl :: "32 word"
  assumes rd: "rd_ok cs (p0 + q) s" and hd: "hdr_ok cs s" and n16: "unat n < 2 ^ 16"
    and cr: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' s = crc_step 0 (pt (drop p0 cs) q)"
  shows "discard_input_bytes' n fl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rd_ok cs (p0 + (q + unat n)) t \<and> hdr_ok cs t \<and>
    hd_frame s t \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) (q + unat n))) \<and>
    (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s)\<rbrace>"
proof -
  define I where "I = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) (t :: lifted_globals).
    \<exists>m. r = Result m \<and> unat m \<le> unat n \<and> rd_ok cs (p0 + (q + (unat n - unat m))) t \<and> hdr_ok cs t \<and> hd_frame s t \<and>
      (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) (q + (unat n - unat m)))) \<and>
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
    unfolding discard_eq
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
      obtain mm where mm: "m = mm" "unat mm \<le> unat n" and rdt: "rd_ok cs (p0 + (q + (unat n - unat mm))) t"
        and hdt: "hdr_ok cs t" and frt: "hd_frame s t"
        and crt: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) (q + (unat n - unat mm)))"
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
      have cs1: "crc_step (crc_'' t) [pbyte8 cs (p0 + k)] = crc_step 0 (pt (drop p0 cs) (Suc k))" if "fl && 2 \<noteq> 0"
        using crt that crc_step_snocP[of "drop p0 cs" k] by (simp add: k_def pbyte8_drop)
      have i12: "in_buf p 13 (p +\<^sub>p 12)" for p :: "8 word ptr"
        by simp
      show ?thesis
        unfolding mm(1)
        apply (rule runs_to_weaken[OF disc_step[OF rdt[folded k_def] hdt, of fl mm]])
        using nmm um m1 k1 cs1 crt0 mm(2) frt
        by (auto simp: I_def k_def dest: hd_frame_trans[OF frt])
    qed
    done
qed

theorem discard_zeroT:
  fixes fl :: "32 word"
  assumes rd: "rd_ok cs (p0 + q) s" and hd: "hdr_ok cs s"
    and cr: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' s = crc_step 0 (pt (drop p0 cs) q)"
  shows "discard_input_bytes' (- 1) fl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rd_ok cs (p0 + zstrP (drop p0 cs) q) t \<and> hdr_ok cs t \<and>
    hd_frame s t \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) (zstrP (drop p0 cs) q))) \<and>
    (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s)\<rbrace>"
proof -
  define j0 where "j0 = (LEAST j. q \<le> j \<and> pbyte8 (drop p0 cs) j = 0)"
  have ex: "q \<le> max q (length cs) \<and> pbyte8 (drop p0 cs) (max q (length cs)) = 0"
    by (auto simp: pbyte8_def)
  have j0: "q \<le> j0" "pbyte8 (drop p0 cs) j0 = 0"
    using LeastI[of "\<lambda>j. q \<le> j \<and> pbyte8 (drop p0 cs) j = 0", OF ex] unfolding j0_def by simp_all
  have j0m: "pbyte8 (drop p0 cs) j \<noteq> 0" if "q \<le> j" "j < j0" for j
    using not_less_Least[of j "\<lambda>j. q \<le> j \<and> pbyte8 (drop p0 cs) j = 0"] that unfolding j0_def by auto
  have zq: "zstrP (drop p0 cs) q = Suc j0"
    by (simp add: zstrP_def j0_def)
  define G where "G = (\<lambda>p t. rd_ok cs (p0 + p) t \<and> hdr_ok cs t \<and> hd_frame s t \<and>
      (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) p)) \<and> (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s))"
  define I where "I = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) (t :: lifted_globals).
    (r = Result (- 1) \<and> (\<exists>p. q \<le> p \<and> p \<le> j0 \<and> G p t)) \<or> (r = Exn () \<and> G (Suc j0) t))"
  have m1: "(- 1 :: addr_bitsize word) \<noteq> 0"
    by simp
  show ?thesis
    unfolding discard_eq zq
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
      obtain k where mm: "m = - 1" and kq: "q \<le> k" "k \<le> j0" and rdt: "rd_ok cs (p0 + k) t"
        and hdt: "hdr_ok cs t" and frt: "hd_frame s t"
        and crt: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) k)"
        and crt0: "fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s"
        using p(2) unfolding I_def G_def by (auto simp: Exn_def)
      have kz: "k = j0" if "pbyte8 (drop p0 cs) k = 0"
        using j0m[OF kq(1)] that kq(2) by (cases "k < j0") auto
      have knz: "Suc k \<le> j0" "p0 + k < length cs" if "pbyte8 (drop p0 cs) k \<noteq> 0"
        using that kq(2) j0(2) by (cases "k = j0"; simp add: pbyte8_def split: if_splits)+
      have cs1: "crc_step (crc_'' t) [pbyte8 cs (p0 + k)] = crc_step 0 (pt (drop p0 cs) (Suc k))" if "fl && 2 \<noteq> 0"
        using crt that crc_step_snocP[of "drop p0 cs" k] by (simp add: pbyte8_drop)
      have i12: "in_buf p 13 (p +\<^sub>p 12)" for p :: "8 word ptr"
        by simp
      have pos0: "rd_pos t = p0 + k" if "pbyte8 (drop p0 cs) k \<noteq> 0"
        using rd_pos_eq[OF rdt] knz(2)[OF that] by simp
      have pos1: "rd_pos u = Suc (p0 + k)" if "rd_ok cs (Suc (p0 + k)) u" "pbyte8 (drop p0 cs) k \<noteq> 0" for u
        using rd_pos_eq[OF that(1)] knz(2)[OF that(2)] by simp
      have kq1: "q \<le> Suc k"
        using kq(1) by simp
      have hfw: "hd_frame s ((heap_w8_update (\<lambda>a. a(hdr_'' u +\<^sub>p 12 := x)) u)\<lparr>crc_'' := c\<rparr>)"
        "hd_frame s (heap_w8_update (\<lambda>a. a(hdr_'' u +\<^sub>p 12 := x)) u)" if "hd_frame s u" for u x c
        using hd_frame_crc_upd[OF hd_frame_write[OF that i12]] hd_frame_write[OF that i12] by simp_all
      have wit: "\<exists>p\<ge>q. p \<le> j0 \<and> rd_ok cs (p0 + p) ta \<and> crc_step 0 (pt (drop p0 cs) (Suc k)) = crc_step 0 (pt (drop p0 cs) p)"
        "\<exists>p\<ge>q. p \<le> j0 \<and> rd_ok cs (p0 + p) ta"
        if "rd_ok cs (Suc (p0 + k)) ta" "pbyte8 (drop p0 cs) k \<noteq> 0" for ta
        using that knz(1)[OF that(2)] kq1 by (auto intro!: exI[of _ "Suc k"])
      show ?thesis
        unfolding mm
        apply (rule runs_to_weaken[OF disc_step[OF rdt hdt, of fl "- 1"]])
        using cs1 crt0 kz knz pos0 pos1 kq kq1 wit frt
        by (cases "fl && 2 = 0") (auto simp: I_def G_def pbyte8_drop dest: hd_frame_trans[OF frt])
    qed
    done
qed



lemma discard_count_hstT:
  fixes n :: "addr_bitsize word" and f :: byte
  assumes st: "hst cs p0 s0 q t" and n16: "unat n < 2 ^ 16"
    and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) q)"
  shows "discard_input_bytes' n (UCAST(8 \<rightarrow> 32) f) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs p0 s0 (q + unat n) t' \<and>
    (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt (drop p0 cs) (q + unat n)))\<rbrace>"
  apply (rule runs_to_weaken[OF discard_countT[of cs p0 q t n "UCAST(8 \<rightarrow> 32) f"]])
  using st n16 cr by (auto simp: flag_fl hst_def intro: hd_frame_trans)

lemma discard_zero_hstT:
  fixes f :: byte
  assumes st: "hst cs p0 s0 q t"
    and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) q)"
  shows "discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) f) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs p0 s0 (zstrP (drop p0 cs) q) t' \<and>
    (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt (drop p0 cs) (zstrP (drop p0 cs) q)))\<rbrace>"
  apply (rule runs_to_weaken[OF discard_zeroT[of cs p0 q t "UCAST(8 \<rightarrow> 32) f"]])
  using st cr by (auto simp: flag_fl hst_def intro: hd_frame_trans)

lemma opt_zstrT:
  fixes f :: byte and m :: int
  assumes st: "hst cs p0 s0 q t" and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) q)"
    and mk: "uint f AND m = 0 \<longleftrightarrow> \<not> bit f k"
  defines "q' \<equiv> if bit f k then zstrP (drop p0 cs) q else q"
  shows "unless (uint f AND m = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) f)) \<bullet> t \<lbrace>\<lambda>r t'.
    r = Result () \<and> hst cs p0 s0 q' t' \<and> (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt (drop p0 cs) q'))\<rbrace>"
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
  assumes st: "hst cs p0 s0 10 t" and c2: "pbyte8 (drop p0 cs) 2 = 8"
    and hb: "heap_w8 t (hdr_'' s0) = pbyte8 (drop p0 cs) 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
      "heap_w8 t (hdr_'' s0 +\<^sub>p 8) = pbyte8 (drop p0 cs) 8" "heap_w8 t (hdr_'' s0 +\<^sub>p 9) = pbyte8 (drop p0 cs) 9"
  shows "gm_pre (pbyte8 (drop p0 cs) 3) (stamp4P (drop p0 cs)) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs p0 s0 10 t' \<and>
    (bit (pbyte8 (drop p0 cs) 3) 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt (drop p0 cs) 10)) \<and> (\<not> bit (pbyte8 (drop p0 cs) 3) 1 \<longrightarrow> crc_'' t' = crc_'' t)\<rbrace>"
proof (cases "bit (pbyte8 (drop p0 cs) 3) 1")
  case False
  then show ?thesis
    unfolding gm_pre_def using st by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have he: "hdr_'' t = hdr_'' s0"
    using hst_hdr[OF st] .
  have T1: "bit (pbyte8 (drop p0 cs) 3) (Suc 0)"
    using True by simp
  have hb': "heap_w8 t (hdr_'' t) = pbyte8 (drop p0 cs) 0" "heap_w8 t (hdr_'' t +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
      "heap_w8 t (hdr_'' t +\<^sub>p 8) = pbyte8 (drop p0 cs) 8" "heap_w8 t (hdr_'' t +\<^sub>p 9) = pbyte8 (drop p0 cs) 9"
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
          ((\<lambda>h. h(hdr_'' t +\<^sub>p 7 := UCAST(addr_bitsize \<rightarrow> 8) (stamp4P (drop p0 cs) >> 24))) \<circ>
           ((\<lambda>h. h(hdr_'' t +\<^sub>p 6 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp4P (drop p0 cs) >> 16) && 0xFF))) \<circ>
            ((\<lambda>h. h(hdr_'' t +\<^sub>p 5 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp4P (drop p0 cs) >> 8) && 0xFF))) \<circ>
             ((\<lambda>h. h(hdr_'' t +\<^sub>p 4 := UCAST(addr_bitsize \<rightarrow> 8) (stamp4P (drop p0 cs) && 0xFF))) \<circ>
              ((\<lambda>h. h(hdr_'' t +\<^sub>p 3 := pbyte8 (drop p0 cs) 3)) \<circ> (\<lambda>h. h(hdr_'' t +\<^sub>p 2 := 8)))))))
          t) (hdr_'' t) 10 = pt (drop p0 cs) 10"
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
  assumes st: "hst cs p0 s0 10 t" and cr: "bit (pbyte8 (drop p0 cs) 3) 1 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) 10)"
    and p1: "p1 = (if bit (pbyte8 (drop p0 cs) 3) 2 then 12 + le_nat [pbyte8 (drop p0 cs) 10, pbyte8 (drop p0 cs) 11] else 10)"
  shows "gm_extra (pbyte8 (drop p0 cs) 3) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs p0 s0 p1 t' \<and>
    (bit (pbyte8 (drop p0 cs) 3) 1 \<longrightarrow> crc_'' t' = crc_step 0 (pt (drop p0 cs) p1))\<rbrace>"
proof (cases "bit (pbyte8 (drop p0 cs) 3) 2")
  case False
  then have "p1 = 10"
    using p1 by simp
  then show ?thesis
    unfolding gm_extra_def using False st cr by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have p1e: "p1 = 12 + le_nat [pbyte8 (drop p0 cs) 10, pbyte8 (drop p0 cs) 11]"
    using p1 True by simp
  have he: "hdr_'' t = hdr_'' s0"
    using hst_hdr[OF st] .
  have le2: "le_nat [pbyte8 (drop p0 cs) 10, pbyte8 (drop p0 cs) 11] = unat (pbyte8 (drop p0 cs) 10) + 256 * unat (pbyte8 (drop p0 cs) 11)"
    by (simp add: le_nat2)
  have lenv: "unat (ulg_of_u32 (UCAST(8 \<rightarrow> 32) (pbyte8 (drop p0 cs) 10) ||
      SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 (drop p0 cs) 11) << 8))) = unat (pbyte8 (drop p0 cs) 10) + 256 * unat (pbyte8 (drop p0 cs) 11)"
    by (simp add: scast_shift8 or_shift8_32 unat_ucast_up_simp)
  have lenv': "unat (UCAST(8 \<rightarrow> 32) (pbyte8 (drop p0 cs) 10) ||
      SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 (drop p0 cs) 11) << 8)) = unat (pbyte8 (drop p0 cs) 10) + 256 * unat (pbyte8 (drop p0 cs) 11)"
    by (simp add: scast_shift8 or_shift8_32)
  have tk12: "pt (drop p0 cs) 12 = pt (drop p0 cs) 10 @ [pbyte8 (drop p0 cs) 10, pbyte8 (drop p0 cs) 11]"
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
    subgoal using unat_lt2p[of "pbyte8 (drop p0 cs) 11"] by simp
    subgoal premises p for ta tb
    proof -
      define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' tb +\<^sub>p 11 := pbyte8 (drop p0 cs) 11)) tb"
      have hX: "hst cs p0 s0 12 X"
        unfolding X_def using hst_write2[OF p(5), of "hdr_'' s0 +\<^sub>p 11" "pbyte8 (drop p0 cs) 11"] p(7) by simp
      have hX10: "heap_w8 X (hdr_'' s0 +\<^sub>p 10) = pbyte8 (drop p0 cs) 10" "heap_w8 X (hdr_'' s0 +\<^sub>p 11) = pbyte8 (drop p0 cs) 11"
        using p(7,8) by (simp_all add: X_def)
      have crX: "crc_'' X = crc_step 0 (pt (drop p0 cs) 10)"
        using p(6) cr p(9) by (simp add: X_def)
      have hbX: "heap_bytes X (hdr_'' tb +\<^sub>p 10) 2 = [pbyte8 (drop p0 cs) 10, pbyte8 (drop p0 cs) 11]"
        using hX10 p(7) by (simp add: heap_bytes_def X_def ptr_add_add8 numeral_2_eq_2)
      have cr12: "crc_step (crc_'' X) [pbyte8 (drop p0 cs) 10, pbyte8 (drop p0 cs) 11] = crc_step 0 (pt (drop p0 cs) 12)"
        using crX tk12 by (simp add: crc_step_append)
      have hY: "hst cs p0 s0 12 (X\<lparr>crc_'' := crc_step 0 (pt (drop p0 cs) 12)\<rparr>)"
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
        subgoal using lenv lenv' unat_lt2p[of "pbyte8 (drop p0 cs) 10"] unat_lt2p[of "pbyte8 (drop p0 cs) 11"] by simp
        subgoal by simp
        subgoal using p1e le2 by (simp add: lenv lenv')
        done
    qed
    subgoal premises p for ta tb
    proof -
      define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' tb +\<^sub>p 11 := pbyte8 (drop p0 cs) 11)) tb"
      have hX: "hst cs p0 s0 12 X"
        unfolding X_def using hst_write2[OF p(5), of "hdr_'' s0 +\<^sub>p 11" "pbyte8 (drop p0 cs) 11"] p(7) by simp
      show ?thesis
        apply (fold X_def)
        apply (rule runs_to_weaken[OF discard_count_hstT[OF hX]])
        subgoal using lenv lenv' unat_lt2p[of "pbyte8 (drop p0 cs) 10"] unat_lt2p[of "pbyte8 (drop p0 cs) 11"] by simp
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
  assumes st: "hst cs p0 s0 p3 t" and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (pt (drop p0 cs) p3)"
  shows "gm_hcrc f \<bullet> t \<lbrace>\<lambda>r t'. (bit f 1 \<longrightarrow>
      (le_nat [pbyte8 (drop p0 cs) p3, pbyte8 (drop p0 cs) (Suc p3)] = unat (crc32 (pt (drop p0 cs) p3)) mod 2 ^ 16 \<longrightarrow>
         r = Result () \<and> hst cs p0 s0 (p3 + 2) t') \<and>
      (le_nat [pbyte8 (drop p0 cs) p3, pbyte8 (drop p0 cs) (Suc p3)] \<noteq> unat (crc32 (pt (drop p0 cs) p3)) mod 2 ^ 16 \<longrightarrow> r = Exn (- 1))) \<and>
    (\<not> bit f 1 \<longrightarrow> r = Result () \<and> hst cs p0 s0 p3 t')\<rbrace>"
proof (cases "bit f 1")
  case False
  then show ?thesis
    unfolding gm_hcrc_def using st by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have crt: "crc_'' t = crc_step 0 (pt (drop p0 cs) p3)"
    using cr True by simp
  have nn: "hdr_'' t \<noteq> NULL"
    using valid8_nonnull[OF hst_valid(2)[OF st]] .
  have c0: "crc_step (crc_'' t) (heap_bytes t (hdr_'' t) (unat (0 :: 32 word))) = crc_'' t"
    using crt crc_step_append[of 0 "pt (drop p0 cs) p3" "[]"] by (simp add: heap_bytes_def)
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
    using hcrc_eqT[of "drop p0 cs" p3] crt True by (simp_all add: p2)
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
  assumes st: "hst cs p0 s0 10 t" and c2: "pbyte8 (drop p0 cs) 2 = 8"
    and hb: "heap_w8 t (hdr_'' s0) = pbyte8 (drop p0 cs) 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
      "heap_w8 t (hdr_'' s0 +\<^sub>p 8) = pbyte8 (drop p0 cs) 8" "heap_w8 t (hdr_'' s0 +\<^sub>p 9) = pbyte8 (drop p0 cs) 9"
  shows "gm_tail (pbyte8 (drop p0 cs) 2) (pbyte8 (drop p0 cs) 3) (stamp4P (drop p0 cs)) \<bullet> t \<lbrace>\<lambda>r t'. (\<forall>h. gz_fieldsP (drop p0 cs) (pbyte8 (drop p0 cs) 3) = Some h \<longrightarrow>
    r = Result 8 \<and> hst cs p0 s0 h t') \<and> (gz_fieldsP (drop p0 cs) (pbyte8 (drop p0 cs) 3) = None \<longrightarrow> r = Exn (- 1))\<rbrace>"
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
  using c2 apply (auto simp: gz_fieldsP_def One_nat_def)
  done



subsection \<open>\<open>get_method\<close>\<close>

text \<open>The pieces of \<open>get_method\<close>: the magic bytes, the test for them, other magic bytes, and the end.\<close>

definition gm_m1 :: "(int, lifted_globals) res_monad" where
  "gm_m1 = do {
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s := c)) s);
     condition (\<lambda>s. heap_w8 s (hdr_'' s) \<noteq> 0)
       (do {
          c \<leftarrow> get_byte';
          guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
          modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 1 := c)) s);
          return 0
        })
       (do {
          imagic1 \<leftarrow> try_byte';
          guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
          modify (\<lambda>s. heap_w8_update (\<lambda>h. h(hdr_'' s +\<^sub>p 1 := SCAST(32 signed \<rightarrow> 8) (word_of_int imagic1))) s);
          return imagic1
        })
   }"

definition gm_test :: "(int, lifted_globals) res_monad" where
  "gm_test = do {
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
     guard (\<lambda>s. ret \<longrightarrow> IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
     ret \<leftarrow> gets (\<lambda>s. ret \<and> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x8B);
     condition (\<lambda>s. ret)
       (return 1)
       (do {
          ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
          guard (\<lambda>s. ret \<longrightarrow> IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
          gets (\<lambda>s. if ret \<and> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x9E then 1 else 0)
        })
   }"

definition gm_rest :: "byte \<Rightarrow> (int, int, lifted_globals) exn_monad" where
  "gm_rest m = do {
     unless (uint m = 8) (do { modify (exit_code_''_update (\<lambda>old. 1)); throw (- 1) });
     flags \<leftarrow> liftE get_byte';
     unless (uint flags AND 32 = 0) (do { modify (exit_code_''_update (\<lambda>old. 1)); throw (- 1) });
     unless (uint flags AND 192 = 0) (do { modify (exit_code_''_update (\<lambda>old. 1)); throw (- 1) });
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
     gm_tail m flags (((UCAST(8 \<rightarrow> addr_bitsize) c || (UCAST(8 \<rightarrow> addr_bitsize) ca << 8)) || (UCAST(8 \<rightarrow> addr_bitsize) cb << 16)) || (UCAST(8 \<rightarrow> addr_bitsize) cc << 24))
   }"

definition gm_other :: "(int, int, lifted_globals) exn_monad" where
  "gm_other = do {
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
     ret \<leftarrow> liftE (condition (\<lambda>s. ret)
       (do {
          guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
          ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x1E);
          ret \<leftarrow> gets (\<lambda>s. ret \<or> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x9D);
          condition (\<lambda>s. ret)
            (return (1 :: int))
            (gets (\<lambda>s. if UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0xA0 then 1 else 0))
        })
       (return 0));
     unless (ret = 0) (throw (- 1));
     return (- 1)
   }"

definition gm_trail :: "8 word \<Rightarrow> int \<Rightarrow> (int, int, lifted_globals) exn_monad" where
  "gm_trail first imagic1 = condition (\<lambda>s. first \<noteq> 0)
     (do { modify (exit_code_''_update (\<lambda>old. 1)); throw (- 1) })
     (do {
        guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
        condition (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0)
          (do {
             inbyte \<leftarrow> liftE (whileLoop (\<lambda>inbyte s. inbyte = 0) (\<lambda>inbyte. try_byte') imagic1);
             when (inbyte = - 1) (do {
               liftE (unless (verbose = 0)
                 (condition (\<lambda>s. exit_code_'' s = 0) (modify (exit_code_''_update (\<lambda>old. 2))) skip));
               throw (- 3)
             })
           })
          skip;
        liftE (condition (\<lambda>s. exit_code_'' s = 0) (modify (exit_code_''_update (\<lambda>old. 2))) skip);
        throw (- 2)
      })"

lemma get_method_split:
  "get_method' first = do {
     im \<leftarrow> gm_m1;
     ret \<leftarrow> gm_test;
     finally (do {
       method \<leftarrow> condition (\<lambda>s. ret \<noteq> 0) (do { m \<leftarrow> liftE get_byte'; gm_rest m }) gm_other;
       when (0 \<le> method) (throw method);
       gm_trail first im
     })
   }"
  unfolding get_method'_def gm_m1_def gm_test_def gm_rest_def gm_other_def gm_trail_def gm_tail_def gm_pre_def
    gm_extra_def gm_hcrc_def gm_name_def gm_comment_def
  by (simp add: bind_assoc)

lemma ucast8s_magic:
  fixes b :: byte
  shows "UCAST(8 \<rightarrow> 32 signed) b = 0x1F \<longleftrightarrow> b = 0x1F" "UCAST(8 \<rightarrow> 32 signed) b = 0x8B \<longleftrightarrow> b = 0x8B"
    "UCAST(8 \<rightarrow> 32 signed) b = 0x9E \<longleftrightarrow> b = 0x9E" "UCAST(8 \<rightarrow> 32 signed) b = 0x1E \<longleftrightarrow> b = 0x1E"
    "UCAST(8 \<rightarrow> 32 signed) b = 0x9D \<longleftrightarrow> b = 0x9D" "UCAST(8 \<rightarrow> 32 signed) b = 0xA0 \<longleftrightarrow> b = 0xA0"
    "UCAST(8 \<rightarrow> 32 signed) b = 0 \<longleftrightarrow> b = 0"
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

text \<open>The magic bytes. At the end of the input, \<open>try_byte\<close> returns \<open>EOF\<close>.\<close>

lemma gm_m1T:
  assumes h0: "hst cs p0 s0 0 s"
  shows "gm_m1 \<bullet> s \<lbrace>\<lambda>r t. hdr_ok cs t \<and> hd_frame s0 t \<and> heap_w8 t (hdr_'' s0) = pbyte8 (drop p0 cs) 0 \<and>
    (pbyte8 (drop p0 cs) 0 \<noteq> 0 \<or> p0 + 1 < length cs \<longrightarrow> hst cs p0 s0 2 t \<and>
       heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1 \<and>
       (pbyte8 (drop p0 cs) 0 \<noteq> 0 \<longrightarrow> r = Result 0) \<and>
       (pbyte8 (drop p0 cs) 0 = 0 \<longrightarrow> r = Result (uint (pbyte8 (drop p0 cs) 1)))) \<and>
    (pbyte8 (drop p0 cs) 0 = 0 \<and> length cs \<le> p0 + 1 \<longrightarrow> r = Result (- 1) \<and> (src_eof_'' t \<noteq> 0 \<longleftrightarrow> length cs \<le> p0))\<rbrace>"
  unfolding gm_m1_def
  apply runs_to_vcg
  apply (rule get_byte'_step[OF h0])
  subgoal premises p1 for t1
  proof -
    have h1: "hst cs p0 s0 1 t1" "hdr_'' t1 = hdr_'' s0"
      using p1 by simp_all
    define u1 where "u1 = heap_w8_update (\<lambda>a. a(hdr_'' t1 := pbyte8 (drop p0 cs) 0)) t1"
    have hu1: "hst cs p0 s0 1 u1"
      unfolding u1_def using hst_write2[OF h1(1), of "hdr_'' s0" "pbyte8 (drop p0 cs) 0"] h1(2) by simp
    have v0: "IS_VALID(8 word) t1 (hdr_'' t1)"
      using hst_valid(2)[OF h1(1)] .
    have hdr1: "hdr_'' u1 = hdr_'' s0" and e0: "heap_w8 u1 (hdr_'' u1) = pbyte8 (drop p0 cs) 0"
      using h1(2) by (simp_all add: u1_def)
    have v1: "IS_VALID(8 word) u1 (hdr_'' u1 +\<^sub>p 1)"
      using hst_valid(1)[OF hu1, of 1] by simp
    show ?thesis
      apply (simp only: case_exception_or_result_Result)
      apply (rule guard_bind_runs)
       apply (rule v0)
      apply (rule modify_bind_runs)
      apply (fold u1_def)
      apply (rule runs_to_condition)
      subgoal premises c
        apply runs_to_vcg
        apply (rule get_byte'_step[OF hu1])
        subgoal premises p2 for t2
        proof -
          have h2: "hst cs p0 s0 2 t2" "hdr_'' t2 = hdr_'' s0"
            and hp: "\<forall>p. in_buf (hdr_'' s0) 13 p \<longrightarrow> heap_w8 t2 p = heap_w8 u1 p"
            using p2 by (simp_all add: numeral_2_eq_2)
          have t2h: "heap_w8 t2 (hdr_'' s0) = pbyte8 (drop p0 cs) 0"
            using hp e0 hdr1 by simp
          define u2 where "u2 = heap_w8_update (\<lambda>a. a(hdr_'' t2 +\<^sub>p 1 := pbyte8 (drop p0 cs) 1)) t2"
          have hu2: "hst cs p0 s0 2 u2"
            unfolding u2_def using hst_write2[OF h2(1), of "hdr_'' s0 +\<^sub>p 1" "pbyte8 (drop p0 cs) 1"] h2(2) by simp
          have v2: "IS_VALID(8 word) t2 (hdr_'' t2 +\<^sub>p 1)"
            using hst_valid(1)[OF h2(1), of 1] by simp
          have b0: "pbyte8 (drop p0 cs) 0 \<noteq> 0"
            using c e0 by simp
          have e2: "heap_w8 u2 (hdr_'' s0) = pbyte8 (drop p0 cs) 0" "heap_w8 u2 (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
            using t2h h2(2) by (simp_all add: u2_def)
          show ?thesis
            apply (simp only: case_exception_or_result_Result)
            apply (rule guard_bind_runs)
             apply (rule v2)
            apply (rule modify_bind_runs)
            apply (fold u2_def)
            apply runs_to_vcg
            using hu2 e2 b0 by (simp_all add: hst_def)
        qed
        done
      subgoal premises c
      proof -
        have b0: "pbyte8 (drop p0 cs) 0 = 0"
          using c e0 by simp
        have rd1: "rd_ok cs (p0 + 1) u1" and hd1: "hdr_ok cs u1" and fr1: "hd_frame s0 u1"
          using hu1 by (simp_all add: hst_def)
        have eo1: "src_eof_'' u1 \<noteq> 0 \<longleftrightarrow> length cs \<le> p0"
          using rd1 by (auto simp: rd_ok_def inb_ok_def eof_ok_def)
        show ?thesis
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF try_byte'_correct[OF rd1]])
          subgoal premises w for r t2
          proof -
            have f2: "dec_frame u1 t2" and ee: "src_eof_'' t2 = src_eof_'' u1"
              using w by simp_all
            have hd2: "hdr_ok cs t2" and fr2: "hd_frame s0 t2" and hdr2: "hdr_'' t2 = hdr_'' s0"
              using hdr_ok_dec_frame[OF hd1 f2] hd_frame_trans[OF fr1 hd_frame_dec_frame[OF f2]]
                hd_frame_sel[OF hd_frame_dec_frame[OF f2]] hdr1 by simp_all
            have hp2: "heap_w8 t2 (hdr_'' s0) = pbyte8 (drop p0 cs) 0"
            proof -
              have "\<not> in_buf (inbuf_'' u1) 32768 (hdr_'' u1)"
                using hdr_not_inbuf[OF hd1, of "hdr_'' u1"] by simp
              then show ?thesis
                using f2 e0 hdr1 by (simp add: dec_frame_def)
            qed
            have v2: "IS_VALID(8 word) t2 (hdr_'' t2 +\<^sub>p 1)"
              using hdr_valid_num[OF hd2, of 1] by simp
            have i1: "in_buf (hdr_'' t2) 13 (hdr_'' t2 +\<^sub>p 1)"
              by simp
            show ?thesis
            proof (cases "p0 + 1 < length cs")
              case True
              have r: "r = Result (uint (cs ! (p0 + 1)))" and rd2: "rd_ok cs (Suc (p0 + 1)) t2"
                using w True by simp_all
              have pb1: "pbyte8 (drop p0 cs) 1 = cs ! (p0 + 1)"
                using True by (auto simp: pbyte8_def)
              have sc: "SCAST(32 signed \<rightarrow> 8) (word_of_int (uint (cs ! (p0 + 1)))) = cs ! (p0 + 1)"
                by (simp add: scast_ucast_down_same ucast_id)
              have hu: "hst cs p0 s0 2 (heap_w8_update (\<lambda>h. h(hdr_'' t2 +\<^sub>p 1 := cs ! (p0 + 1))) t2)"
                using rd2 hd2 fr2 i1 by (simp add: hst_def hd_frame_write numeral_2_eq_2)
              have hu': "hdr_ok cs (heap_w8_update (\<lambda>h. h(hdr_'' t2 +\<^sub>p 1 := cs ! (p0 + 1))) t2)"
                "hd_frame s0 (heap_w8_update (\<lambda>h. h(hdr_'' t2 +\<^sub>p 1 := cs ! (p0 + 1))) t2)"
                using hu by (simp_all add: hst_def)
              define X where "X = heap_w8_update (\<lambda>h. h(hdr_'' t2 +\<^sub>p 1 := cs ! (p0 + 1))) t2"
              have hX: "heap_w8 X (hdr_'' s0) = pbyte8 (drop p0 cs) 0" "heap_w8 X (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
                using hp2 hdr2 pb1 by (simp_all add: X_def)
              have rv: "uint (cs ! (p0 + 1)) = uint (pbyte8 (drop p0 cs) 1)"
                using pb1 by simp
              have post: "hdr_ok cs X \<and> hd_frame s0 X \<and> heap_w8 X (hdr_'' s0) = pbyte8 (drop p0 cs) 0 \<and>
                  (pbyte8 (drop p0 cs) 0 \<noteq> 0 \<or> p0 + 1 < length cs \<longrightarrow> hst cs p0 s0 2 X \<and>
                    heap_w8 X (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1 \<and>
                    (pbyte8 (drop p0 cs) 0 \<noteq> 0 \<longrightarrow> Result (uint (cs ! (p0 + 1))) = Result 0) \<and>
                    (pbyte8 (drop p0 cs) 0 = 0 \<longrightarrow> Result (uint (cs ! (p0 + 1))) = Result (uint (pbyte8 (drop p0 cs) 1)))) \<and>
                  (pbyte8 (drop p0 cs) 0 = 0 \<and> length cs \<le> p0 + 1 \<longrightarrow> Result (uint (cs ! (p0 + 1))) = Result (- 1) \<and>
                    (src_eof_'' X \<noteq> 0 \<longleftrightarrow> length cs \<le> p0))"
                using hu[folded X_def] hu'[folded X_def] hX rv True b0 by simp
              show ?thesis
                unfolding r
                apply (rule res_bind_goal)
                apply (rule guard_bind_runs)
                 apply (rule v2)
                apply (rule modify_bind_runs)
                apply (simp only: sc)
                apply (fold X_def)
                apply runs_to_vcg
                using post b0 True by simp_all
            next
              case False
              have r: "r = Result (- 1)"
                using w False by simp
              define Y where "Y = heap_w8_update (\<lambda>h. h(hdr_'' t2 +\<^sub>p 1 := SCAST(32 signed \<rightarrow> 8) (word_of_int (- 1)))) t2"
              have hY: "hdr_ok cs Y" "hd_frame s0 Y" "heap_w8 Y (hdr_'' s0) = pbyte8 (drop p0 cs) 0"
                "src_eof_'' Y \<noteq> 0 \<longleftrightarrow> length cs \<le> p0"
              proof -
                show "hdr_ok cs Y"
                  using hd2 by (simp add: Y_def)
                show "hd_frame s0 Y"
                  unfolding Y_def by (rule hd_frame_write[OF fr2 i1])
                show "heap_w8 Y (hdr_'' s0) = pbyte8 (drop p0 cs) 0"
                  using hp2 hdr2 by (simp add: Y_def)
                show "src_eof_'' Y \<noteq> 0 \<longleftrightarrow> length cs \<le> p0"
                  using ee eo1 by (simp add: Y_def)
              qed
              show ?thesis
                unfolding r
                apply (rule res_bind_goal)
                apply (rule guard_bind_runs)
                 apply (rule v2)
                apply (rule modify_bind_runs)
                apply (simp only: Y_def[symmetric])
                apply runs_to_vcg
                using hY b0 False by simp_all
            qed
          qed
          done
      qed
      done
  qed
  done

lemma gm_testT:
  assumes "IS_VALID(8 word) t (hdr_'' t)" "IS_VALID(8 word) t (hdr_'' t +\<^sub>p 1)"
  shows "gm_test \<bullet> t \<lbrace>\<lambda>r t'. t' = t \<and>
    r = Result (if gz_magic (heap_w8 t (hdr_'' t)) (heap_w8 t (hdr_'' t +\<^sub>p 1)) then 1 else 0)\<rbrace>"
  unfolding gm_test_def gz_magic_def
  using assms by runs_to_vcg (auto simp: ucast8s_magic)

lemma gm_otherT:
  assumes "IS_VALID(8 word) t (hdr_'' t)" "IS_VALID(8 word) t (hdr_'' t +\<^sub>p 1)"
  shows "gm_other \<bullet> t \<lbrace>\<lambda>r t'. t' = t \<and>
    r = (if other_magic (heap_w8 t (hdr_'' t)) (heap_w8 t (hdr_'' t +\<^sub>p 1)) then Exn (- 1) else Result (- 1))\<rbrace>"
  unfolding gm_other_def other_magic_def
  using assms by runs_to_vcg (auto simp: ucast8s_magic)

text \<open>Skipping zero bytes after a member.\<close>

lemma zero_loopT:
  assumes "iz = 0 \<longrightarrow> (\<exists>k. rd_ok cs k t \<and> k \<le> length cs)"
  shows "whileLoop (\<lambda>inbyte s. inbyte = 0) (\<lambda>inbyte. try_byte') iz \<bullet> t
    \<lbrace>\<lambda>r u. (\<exists>i. r = Result i) \<and> dec_frame t u \<and> src_eof_'' u = src_eof_'' t\<rbrace>"
proof -
  define I where "I = (\<lambda>(i :: int) u. dec_frame t u \<and> src_eof_'' u = src_eof_'' t \<and>
    (i = 0 \<longrightarrow> (\<exists>k. rd_ok cs k u \<and> k \<le> length cs)))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i, u). if i = 0 then Suc (length cs) - rd_pos u else 0)"])
    subgoal by simp
    subgoal unfolding I_def using assms by simp
    subgoal for i u
      unfolding I_def by auto
    subgoal premises q for i u
    proof -
      obtain k where rdk: "rd_ok cs k u" and kl: "k \<le> length cs" and fu: "dec_frame t u"
        and eu: "src_eof_'' u = src_eof_'' t"
        using q unfolding I_def by auto
      have i0: "i = 0"
        using q by simp
      have pk: "rd_pos u = k"
        using rd_pos_eq[OF rdk kl] .
      show ?thesis
        apply (rule runs_to_weaken[OF try_byte'_correct[OF rdk]])
        subgoal premises w for r u'
        proof (cases "k < length cs")
          case True
          have r: "r = Result (uint (cs ! k))" and rd1: "rd_ok cs (Suc k) u'" and f1: "dec_frame u u'"
            and e1: "src_eof_'' u' = src_eof_'' u"
            using w True by simp_all
          have pk1: "rd_pos u' = Suc k"
            using rd_pos_eq[OF rd1] True by simp
          show ?thesis
            unfolding r I_def
            using dec_frame_trans[OF fu f1] e1 eu rd1 True pk pk1 i0 by auto
        next
          case False
          have r: "r = Result (- 1)" and f1: "dec_frame u u'" and e1: "src_eof_'' u' = src_eof_'' u"
            using w False by simp_all
          show ?thesis
            unfolding r I_def
            using dec_frame_trans[OF fu f1] e1 eu pk kl i0 by auto
        qed
        done
    qed
    done
qed

lemma gm_trailT:
  assumes hd: "hdr_ok cs t" and nz: "heap_w8 t (hdr_'' t) = 0 \<longrightarrow> im = 0 \<longrightarrow> (\<exists>k. rd_ok cs k t \<and> k \<le> length cs)"
  shows "gm_trail first im \<bullet> t \<lbrace>\<lambda>r u. if first \<noteq> 0 then r = Exn (- 1)
    else (r = Exn (- 2) \<or> r = Exn (- 3)) \<and> dec_frame t u \<and> src_eof_'' u = src_eof_'' t\<rbrace>"
proof (cases "first \<noteq> 0")
  case True
  then show ?thesis
    unfolding gm_trail_def by runs_to_vcg
next
  case False
  have v: "IS_VALID(8 word) t (hdr_'' t)"
    using hd by simp
  show ?thesis
  proof (cases "heap_w8 t (hdr_'' t) = 0")
    case True
    show ?thesis
      unfolding gm_trail_def
      apply (simp only: runs_to_condition_iff False simp_thms if_False)
      apply (rule guard_bind_runs)
       apply (rule v)
      apply (rule runs_to_bind_exception)
      apply (simp only: runs_to_condition_iff ucast8s_magic True simp_thms if_True)
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF zero_loopT[where iz = im and cs = cs and t = t]])
      subgoal using nz True by simp
      apply clarsimp
      apply runs_to_vcg
      using False apply (simp_all)?
      done
  next
    case nz0: False
    show ?thesis
      unfolding gm_trail_def
      apply (simp only: runs_to_condition_iff False simp_thms if_False)
      apply (rule guard_bind_runs)
       apply (rule v)
      apply (rule runs_to_bind_exception)
      apply (simp only: runs_to_condition_iff ucast8s_magic nz0 simp_thms if_False)
      using False apply (runs_to_vcg; (simp_all)?)?
      done
  qed
qed

lemma gm_restT:
  assumes h3: "hst cs p0 s0 3 t" and hb: "heap_w8 t (hdr_'' s0) = pbyte8 (drop p0 cs) 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
  shows "gm_rest (pbyte8 (drop p0 cs) 2) \<bullet> t \<lbrace>\<lambda>r t'.
    if pbyte8 (drop p0 cs) 2 = 8 \<and> pbyte8 (drop p0 cs) 3 && 0xE0 = 0 \<and> gz_fieldsP (drop p0 cs) (pbyte8 (drop p0 cs) 3) \<noteq> None
    then \<exists>h. gz_fieldsP (drop p0 cs) (pbyte8 (drop p0 cs) 3) = Some h \<and> r = Result 8 \<and> hst cs p0 s0 h t'
    else r = Exn (- 1)\<rbrace>"
proof (cases "pbyte8 (drop p0 cs) 2 = 8")
  case False
  have nu: "uint (pbyte8 (drop p0 cs) 2) \<noteq> 8"
    using False uint8_eq8 by blast
  show ?thesis
    unfolding gm_rest_def
    apply runs_to_vcg
    using nu False by simp_all
next
  case True
  have u8: "uint (pbyte8 (drop p0 cs) 2) = 8"
    using True by (simp add: uint8_eq8)
  have c2: "pbyte8 (drop p0 cs) 2 = 8"
    using True .
  show ?thesis
    unfolding gm_rest_def
    apply runs_to_vcg
    subgoal using u8 by simp
    apply (rule get_byte'_step[OF h3])
    apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
    subgoal premises p4 for t4
    proof (cases "pbyte8 (drop p0 cs) 3 && 0xE0 = 0")
      case False
      have nf: "\<not> (uint (pbyte8 (drop p0 cs) 3) AND 32 = 0 \<and> uint (pbyte8 (drop p0 cs) 3) AND 192 = 0)"
        using False flag_e0 by blast
      show ?thesis
        apply runs_to_vcg
        using nf False by simp_all
    next
      case True
      have fl0: "pbyte8 (drop p0 cs) 3 && 0xE0 = 0"
        using True .
      note fb = flag_bits[OF True]
      have h4: "hst cs p0 s0 4 t4"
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
          define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' t10 +\<^sub>p 9 := pbyte8 (drop p0 cs) 9)) t10"
          have h10: "hst cs p0 s0 10 X"
            unfolding X_def using hst_write2[OF p(21), of "hdr_'' s0 +\<^sub>p 9" "pbyte8 (drop p0 cs) 9"] p(23) by simp
          have fr: "\<forall>q. in_buf (hdr_'' s0) 13 q \<longrightarrow> heap_w8 t4 q = heap_w8 t q"
            using p4 by simp
          have i0: "in_buf (hdr_'' s0) 13 (hdr_'' s0)" "in_buf (hdr_'' s0) 13 (hdr_'' s0 +\<^sub>p 1)"
            "in_buf (hdr_'' s0) 13 (hdr_'' s0 +\<^sub>p 8)" "in_buf (hdr_'' s0) 13 (hdr_'' s0 +\<^sub>p 9)"
            by simp_all
          have hX: "heap_w8 X (hdr_'' s0) = pbyte8 (drop p0 cs) 0" "heap_w8 X (hdr_'' s0 +\<^sub>p 1) = pbyte8 (drop p0 cs) 1"
            "heap_w8 X (hdr_'' s0 +\<^sub>p 8) = pbyte8 (drop p0 cs) 8" "heap_w8 X (hdr_'' s0 +\<^sub>p 9) = pbyte8 (drop p0 cs) 9"
            using p fr hb i0 unfolding X_def by auto
          show ?thesis
            apply (fold X_def)
            apply (rule runs_to_weaken[OF gm_tailT[OF h10 c2 hX, unfolded stamp4P_def]])
            using c2 fl0 by (cases "gz_fieldsP (drop p0 cs) (pbyte8 (drop p0 cs) 3)") auto
        qed
        done
    qed
    done
qed



subsection \<open>The header fields on the padded input and on the input\<close>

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

lemma zstrP_eq:
  assumes z: "zstr_end cs p = Some e"
  shows "zstrP cs p = e"
proof -
  define n where "n = length (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs))"
  have z0: "0 \<in> set (drop p cs)" and e: "e = p + n + 1"
    using z by (simp_all add: zstr_end_def n_def split: if_splits)
  have nl: "n < length (drop p cs)"
    unfolding n_def by (rule length_takeWhile_less) (use z0 in auto)
  have c0: "cs ! (p + n) = 0"
    using nth_length_takeWhile[of "\<lambda>b. b \<noteq> 0" "drop p cs"] nl unfolding n_def by simp
  have cn: "cs ! (p + j) \<noteq> 0" if "j < n" for j
  proof -
    have jt: "j < length (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs))"
      using that by (simp add: n_def)
    have "takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs) ! j \<in> set (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs))"
      using jt by (rule nth_mem)
    then have "takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs) ! j \<noteq> 0"
      by (blast dest: set_takeWhileD)
    moreover have "takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs) ! j = drop p cs ! j"
      using jt by (rule takeWhile_nth)
    moreover have "drop p cs ! j = cs ! (p + j)"
      using that nl by simp
    ultimately show ?thesis
      by simp
  qed
  have "(LEAST j. p \<le> j \<and> pbyte8 cs j = 0) = p + n"
  proof (rule Least_equality)
    show "p \<le> p + n \<and> pbyte8 cs (p + n) = 0"
      using c0 nl by (simp add: pbyte8_def)
    fix y
    assume y: "p \<le> y \<and> pbyte8 cs y = 0"
    show "p + n \<le> y"
    proof (rule ccontr)
      assume "\<not> p + n \<le> y"
      then have "y - p < n" "y = p + (y - p)"
        using y by auto
      then have "cs ! y \<noteq> 0" "y < length cs"
        using cn[of "y - p"] nl by simp_all
      then show False
        using y by (simp add: pbyte8_def)
    qed
  qed
  then show ?thesis
    using e by (simp add: zstrP_def)
qed

lemma zstr_end_drop: "zstr_end cs (p + q) = map_option ((+) p) (zstr_end (drop p cs) q)"
  by (simp add: zstr_end_def add.commute add.left_commute)

lemma take_drop_le_nat:
  assumes "j + 2 \<le> length cs"
  shows "le_nat (take 2 (drop j cs)) = le_nat [pbyte8 cs j, pbyte8 cs (Suc j)]"
  using take2_drop[OF assms] assms by (simp add: pbyte8_def)

text \<open>
  The header that \<open>get_method\<close> reads on the padded input is the header of the specification
  if it ends within the input, and conversely.
\<close>

lemma gz_headerP_real:
  assumes hp: "gz_headerP (drop p cs) = Some h" and hl: "p + h \<le> length cs"
  shows "gz_header cs p = Some (p + h)"
proof -
  define ds where "ds = drop p cs"
  have hp': "gz_headerP ds = Some h" and hl': "h \<le> length ds"
    using hp hl by (simp_all add: ds_def)
  define f where "f = pbyte8 ds 3"
  define p1 where "p1 = (if bit f 2 then 12 + le_nat [pbyte8 ds 10, pbyte8 ds 11] else 10)"
  define p2 where "p2 = (if bit f 3 then zstrP ds p1 else p1)"
  define p3 where "p3 = (if bit f 4 then zstrP ds p2 else p2)"
  have hf: "hfP ds f = p3"
    by (simp add: hfP_def Let_def p1_def p2_def p3_def)
  have mg: "pbyte8 ds 0 = 0x1F" "pbyte8 ds 1 = 0x8B \<or> pbyte8 ds 1 = 0x9E" "pbyte8 ds 2 = 8" "f && 0xE0 = 0"
    and gf: "gz_fieldsP ds f = Some h"
    using hp' by (simp_all add: gz_headerP_def f_def split: if_splits)
  have hp3: "(bit f 1 \<longrightarrow> h = p3 + 2 \<and> le_nat [pbyte8 ds p3, pbyte8 ds (Suc p3)] = unat (crc32 (pt ds p3)) mod 2 ^ 16) \<and>
      (\<not> bit f 1 \<longrightarrow> h = p3)"
    using gf by (simp add: gz_fieldsP_def hf split: if_splits)
  have m: "10 \<le> p1" "p1 \<le> p2" "p2 \<le> p3" "p3 \<le> h"
    using zstrP_ge[of p1 ds] zstrP_ge[of p2 ds] hp3 by (auto simp: p1_def p2_def p3_def)
  have pb: "pbyte8 ds j = cs ! (p + j)" if "j < length ds" for j
    using that by (auto simp: pbyte8_def ds_def)
  have l10: "p + 10 \<le> length cs"
    using m hl by simp
  have c: "cs ! p = 0x1F" "cs ! (p + 1) = 0x8B \<or> cs ! (p + 1) = 0x9E" "cs ! (p + 2) = 8" "cs ! (p + 3) && 0xE0 = 0"
    using mg pb[of 0] pb[of 1] pb[of 2] pb[of 3] l10 by (simp_all add: f_def ds_def)
  have f3: "cs ! (p + 3) = f"
    using pb[of 3] l10 by (simp add: f_def ds_def)
  have e1: "(if bit f 2 then if p + 12 \<le> length cs then Some (p + 12 + le_nat (take 2 (drop (p + 10) cs))) else None
      else Some (p + 10)) = Some (p + p1)"
  proof (cases "bit f 2")
    case True
    then have l12: "p + 12 \<le> length cs"
      using m hl by (simp add: p1_def)
    then have "le_nat (take 2 (drop (p + 10) cs)) = le_nat [pbyte8 ds 10, pbyte8 ds 11]"
      using take_drop_le_nat[of "p + 10" cs] pbyte8_drop[of p cs] by (simp add: ds_def numeral_eq_Suc)
    then show ?thesis
      using True l12 by (simp add: p1_def)
  qed (simp add: p1_def)
  have zr: "zstr_end cs (p + j) = Some (p + zstrP ds j)" if "zstrP ds j \<le> length ds" for j
    using zstrP_real[OF that] zstr_end_drop[of cs p j] by (simp add: ds_def)
  have e2: "(if bit f 3 then zstr_end cs (p + p1) else Some (p + p2)) = Some (p + p2)"
  proof (cases "bit f 3")
    case True
    then have "zstrP ds p1 \<le> length ds"
      using m hl' by (simp add: p2_def)
    then show ?thesis
      using zr[of p1] True by (simp add: p2_def)
  qed simp
  have e3: "(if bit f 4 then zstr_end cs (p + p2) else Some (p + p3)) = Some (p + p3)"
  proof (cases "bit f 4")
    case True
    then have "zstrP ds p2 \<le> length ds"
      using m hl' by (simp add: p3_def)
    then show ?thesis
      using zr[of p2] True by (simp add: p3_def)
  qed simp
  have e2': "(if bit f 3 then zstr_end cs (p + p1) else Some (p + p1)) = Some (p + p2)"
    using e2 by (cases "bit f 3") (simp_all add: p2_def)
  have e3': "(if bit f 4 then zstr_end cs (p + p2) else Some (p + p2)) = Some (p + p3)"
    using e3 by (cases "bit f 4") (simp_all add: p3_def)
  have e4: "(if bit f 1 then if p + p3 + 2 \<le> length cs \<and>
        le_nat (take 2 (drop (p + p3) cs)) = unat (crc32 (take (p + p3 - p) (drop p cs))) mod 2 ^ 16
      then Some (p + p3 + 2) else None else Some (p + p3)) = Some (p + h)"
  proof (cases "bit f 1")
    case True
    then have l: "p + p3 + 2 \<le> length cs" and hh: "h = p3 + 2"
      and ck: "le_nat [pbyte8 ds p3, pbyte8 ds (Suc p3)] = unat (crc32 (pt ds p3)) mod 2 ^ 16"
      using hp3 hl by simp_all
    have "le_nat (take 2 (drop (p + p3) cs)) = le_nat [pbyte8 ds p3, pbyte8 ds (Suc p3)]"
      using take_drop_le_nat[of "p + p3" cs] l pbyte8_drop[of p cs] by (simp add: ds_def)
    moreover have "take p3 (drop p cs) = pt ds p3"
      using pt_take[of p3 ds] l by (simp add: ds_def)
    ultimately show ?thesis
      using True l hh ck by simp
  next
    case False
    then show ?thesis
      using hp3 by simp
  qed
  have "gz_fields cs p f = Some (p + h)"
    unfolding gz_fields_def FEXTRA_def FNAME_def FCOMMENT_def FHCRC_def
    using e1 e2' e3' e4 hl by (simp add: Option.bind_eq_Some_conv add.assoc)
  then show ?thesis
    unfolding gz_header_def using l10 c f3 by simp
qed

lemma gz_header_P:
  assumes gh: "gz_header cs p = Some e"
  shows "\<exists>h. gz_headerP (drop p cs) = Some h \<and> e = p + h"
proof -
  define ds where "ds = drop p cs"
  define f where "f = cs ! (p + 3)"
  have l10: "p + 10 \<le> length cs" and c: "cs ! p = 0x1F" "cs ! (p + 1) = 0x8B \<or> cs ! (p + 1) = 0x9E"
    "cs ! (p + 2) = 8" "f && 0xE0 = 0" and gf: "gz_fields cs p f = Some e"
    using gh by (simp_all add: gz_header_def f_def split: if_splits)
  have pb: "pbyte8 ds j = cs ! (p + j)" if "p + j < length cs" for j
    using that by (auto simp: pbyte8_def ds_def)
  have f3: "pbyte8 ds 3 = f"
    using pb[of 3] l10 by (simp add: f_def)
  obtain q1 q2 q3 q4 where e1: "(if bit f 2 then if p + 12 \<le> length cs then Some (p + 12 + le_nat (take 2 (drop (p + 10) cs))) else None
      else Some (p + 10)) = Some q1"
    and e2: "(if bit f 3 then zstr_end cs q1 else Some q1) = Some q2"
    and e3: "(if bit f 4 then zstr_end cs q2 else Some q2) = Some q3"
    and e4': "(if bit f 1 then if q3 + 2 \<le> length cs \<and>
        le_nat (take 2 (drop q3 cs)) = unat (crc32 (take (q3 - p) (drop p cs))) mod 2 ^ 16
      then Some (q3 + 2) else None else Some q3) = Some q4"
    and e5: "(if q4 \<le> length cs then Some q4 else None) = Some e"
    using gf unfolding gz_fields_def FEXTRA_def FNAME_def FCOMMENT_def FHCRC_def Option.bind_eq_Some_conv
    by blast
  have el: "e \<le> length cs" and qe: "q4 = e"
    using e5 by (simp_all split: if_splits)
  have e4: "(if bit f 1 then if q3 + 2 \<le> length cs \<and>
        le_nat (take 2 (drop q3 cs)) = unat (crc32 (take (q3 - p) (drop p cs))) mod 2 ^ 16
      then Some (q3 + 2) else None else Some q3) = Some e"
    using e4' qe by simp
  have zs: "zstr_end cs q = Some q' \<Longrightarrow> p \<le> q \<Longrightarrow> p \<le> q' \<and> zstrP ds (q - p) = q' - p" for q q'
  proof -
    assume z: "zstr_end cs q = Some q'" and pq: "p \<le> q"
    have "zstr_end cs (p + (q - p)) = Some q'"
      using z pq by simp
    then obtain x where "zstr_end ds (q - p) = Some x" "q' = p + x"
      unfolding zstr_end_drop ds_def by auto
    then show ?thesis
      using zstrP_eq[of ds "q - p" x] by simp
  qed
  have pq1: "p + 10 \<le> q1" and z1: "(if bit f 2 then 12 + le_nat [pbyte8 ds 10, pbyte8 ds 11] else 10) = q1 - p"
  proof -
    show "p + 10 \<le> q1"
      using e1 by (simp split: if_splits)
    show "(if bit f 2 then 12 + le_nat [pbyte8 ds 10, pbyte8 ds 11] else 10) = q1 - p"
    proof (cases "bit f 2")
      case True
      then have l12: "p + 12 \<le> length cs" and q: "q1 = p + 12 + le_nat (take 2 (drop (p + 10) cs))"
        using e1 by (simp_all split: if_splits)
      have "le_nat (take 2 (drop (p + 10) cs)) = le_nat [pbyte8 ds 10, pbyte8 ds 11]"
        using take_drop_le_nat[of "p + 10" cs] l12 pbyte8_drop[of p cs] by (simp add: ds_def numeral_eq_Suc)
      then show ?thesis
        using True q by simp
    qed (use e1 in simp)
  qed
  have pq2: "p \<le> q2" and z2: "(if bit f 3 then zstrP ds (q1 - p) else q1 - p) = q2 - p"
    using e2 zs[of q1 q2] pq1 by (auto split: if_splits)
  have pq3: "p \<le> q3" and z3: "(if bit f 4 then zstrP ds (q2 - p) else q2 - p) = q3 - p"
    using e3 zs[of q2 q3] pq2 by (auto split: if_splits)
  have hf: "hfP ds f = q3 - p"
    by (simp only: hfP_def Let_def z1 z2 z3)
  have gfp: "gz_fieldsP ds f = Some (e - p)" and pe: "p \<le> e"
  proof -
    have "gz_fieldsP ds f = Some (e - p) \<and> p \<le> e"
    proof (cases "bit f 1")
      case True
      then have l: "q3 + 2 \<le> length cs" and ee: "e = q3 + 2"
        and ck: "le_nat (take 2 (drop q3 cs)) = unat (crc32 (take (q3 - p) (drop p cs))) mod 2 ^ 16"
        using e4 by (simp_all split: if_splits)
      have "le_nat (take 2 (drop q3 cs)) = le_nat [pbyte8 ds (q3 - p), pbyte8 ds (Suc (q3 - p))]"
        using take_drop_le_nat[of q3 cs] l pbyte8_drop[of p cs] pq3 by (simp add: ds_def)
      moreover have "take (q3 - p) (drop p cs) = pt ds (q3 - p)"
        using pt_take[of "q3 - p" ds] l pq3 by (simp add: ds_def)
      ultimately show ?thesis
        using True ck ee hf pq3 by (simp add: gz_fieldsP_def)
    next
      case False
      then show ?thesis
        using e4 hf pq3 by (simp add: gz_fieldsP_def)
    qed
    then show "gz_fieldsP ds f = Some (e - p)" "p \<le> e"
      by simp_all
  qed
  have "gz_headerP ds = Some (e - p)"
    unfolding gz_headerP_def using c f3 gfp pb[of 0] pb[of 1] pb[of 2] l10 by simp
  then show ?thesis
    using pe by (simp add: ds_def)
qed


text \<open>
  \<open>get_method\<close> on any input, for the member that starts at \<open>p0\<close>: a valid header (on the padded
  input), an invalid header (\<open>-1\<close>), or, after the first member, trailing zero bytes or garbage.
\<close>

theorem get_methodT:
  assumes rd: "rd_ok cs p0 s" and hd: "hdr_ok cs s"
  shows "get_method' first \<bullet> s \<lbrace>\<lambda>r t.
    (\<forall>h. gz_headerP (drop p0 cs) = Some h \<longrightarrow> r = Result 8 \<and> hst cs p0 s h t) \<and>
    (gz_headerP (drop p0 cs) = None \<longrightarrow>
      (gz_magic (pbyte8 (drop p0 cs) 0) (pbyte8 (drop p0 cs) 1) \<or> other_magic (pbyte8 (drop p0 cs) 0) (pbyte8 (drop p0 cs) 1) \<or>
         first \<noteq> 0 \<longrightarrow> r = Result (- 1)) \<and>
      (\<not> gz_magic (pbyte8 (drop p0 cs) 0) (pbyte8 (drop p0 cs) 1) \<and> \<not> other_magic (pbyte8 (drop p0 cs) 0) (pbyte8 (drop p0 cs) 1) \<and>
         first = 0 \<longrightarrow> (r = Result (- 2) \<or> r = Result (- 3)) \<and> hd_frame s t \<and> hdr_ok cs t \<and>
         (src_eof_'' t \<noteq> 0 \<longleftrightarrow> (length cs \<le> p0 \<or> pbyte8 (drop p0 cs) 0 \<noteq> 0 \<and> length cs \<le> p0 + 1))))\<rbrace>"
proof -
  let ?b = "pbyte8 (drop p0 cs)"
  have h0: "hst cs p0 s 0 s"
    using rd hd by (simp add: hst_def)
  have ghP: "gz_headerP (drop p0 cs) = (if gz_magic (?b 0) (?b 1) \<and> ?b 2 = 8 \<and> ?b 3 && 0xE0 = 0
      then gz_fieldsP (drop p0 cs) (?b 3) else None)"
    by (simp add: gz_headerP_def gz_magic_def)
  show ?thesis
    unfolding get_method_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF gm_m1T[OF h0]])
    subgoal premises p for r t
    proof -
      have hdt: "hdr_ok cs t" and frt: "hd_frame s t" and e0: "heap_w8 t (hdr_'' s) = ?b 0"
        and A: "?b 0 \<noteq> 0 \<or> p0 + 1 < length cs \<longrightarrow> hst cs p0 s 2 t \<and> heap_w8 t (hdr_'' s +\<^sub>p 1) = ?b 1 \<and>
          (?b 0 \<noteq> 0 \<longrightarrow> r = Result 0) \<and> (?b 0 = 0 \<longrightarrow> r = Result (uint (?b 1)))"
        and B: "?b 0 = 0 \<and> length cs \<le> p0 + 1 \<longrightarrow> r = Result (- 1) \<and> (src_eof_'' t \<noteq> 0 \<longleftrightarrow> length cs \<le> p0)"
        using p by simp_all
      have ht: "hdr_'' t = hdr_'' s"
        using hd_frame_sel(2)[OF frt] .
      have v0: "IS_VALID(8 word) t (hdr_'' t)" and v1: "IS_VALID(8 word) t (hdr_'' t +\<^sub>p 1)"
        using hdt by simp_all
      obtain im where rim: "r = Result im" and im0: "im = 0 \<longrightarrow> ?b 0 = 0 \<longrightarrow> p0 + 1 < length cs"
        using A B by (cases "?b 0 \<noteq> 0 \<or> p0 + 1 < length cs") auto
      define mg where "mg = gz_magic (heap_w8 t (hdr_'' t)) (heap_w8 t (hdr_'' t +\<^sub>p 1))"
      define om where "om = other_magic (heap_w8 t (hdr_'' t)) (heap_w8 t (hdr_'' t +\<^sub>p 1))"
      have mgb: "mg = gz_magic (?b 0) (?b 1)"
        using A e0 ht by (cases "?b 0 \<noteq> 0 \<or> p0 + 1 < length cs") (auto simp: mg_def gz_magic_def)
      have omb: "om = other_magic (?b 0) (?b 1)"
        using A e0 ht by (cases "?b 0 \<noteq> 0 \<or> p0 + 1 < length cs") (auto simp: om_def other_magic_def)
      have trail: "gm_trail first im \<bullet> t \<lbrace>\<lambda>r u. if first \<noteq> 0 then r = Exn (- 1)
          else (r = Exn (- 2) \<or> r = Exn (- 3)) \<and> dec_frame t u \<and> src_eof_'' u = src_eof_'' t\<rbrace>"
      proof (rule gm_trailT[OF hdt])
        show "heap_w8 t (hdr_'' t) = 0 \<longrightarrow> im = 0 \<longrightarrow> (\<exists>k. rd_ok cs k t \<and> k \<le> length cs)"
        proof (intro impI)
          assume "heap_w8 t (hdr_'' t) = 0" "im = 0"
          then have l: "p0 + 1 < length cs" and b0: "?b 0 = 0"
            using im0 e0 ht by simp_all
          then have "hst cs p0 s 2 t"
            using A by simp
          then show "\<exists>k. rd_ok cs k t \<and> k \<le> length cs"
            using l by (intro exI[of _ "p0 + 2"]) (simp add: hst_def)
        qed
      qed
      have eofA: "src_eof_'' t \<noteq> 0 \<longleftrightarrow> (length cs \<le> p0 \<or> ?b 0 \<noteq> 0 \<and> length cs \<le> p0 + 1)"
      proof (cases "?b 0 \<noteq> 0 \<or> p0 + 1 < length cs")
        case True
        then have "rd_ok cs (p0 + 2) t"
          using A by (simp add: hst_def)
        then have "src_eof_'' t \<noteq> 0 \<longleftrightarrow> length cs < p0 + 2"
          by (simp add: rd_ok_def inb_ok_def eof_ok_def)
        then show ?thesis
          using True by auto
      next
        case False
        then show ?thesis
          using B by simp
      qed
      show ?thesis
        unfolding rim
        apply (rule res_bind_goal)
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF gm_testT[OF v0 v1]])
        apply (fold mg_def)
        apply (elim conjE)
        apply hypsubst
        apply (rule res_bind_goal)
        apply (simp only: runs_to_finally_iff)
        apply (rule runs_to_bind_exception)
        apply (rule runs_to_condition)
        subgoal premises c
        proof -
          have mgt: "mg"
            using c by (simp split: if_splits)
          have m01: "gz_magic (?b 0) (?b 1)"
            using mgt mgb by simp
          have b0n: "?b 0 \<noteq> 0"
            using m01 by (simp add: gz_magic_def)
          have h2: "hst cs p0 s 2 t" and e1: "heap_w8 t (hdr_'' s +\<^sub>p 1) = ?b 1"
            using A b0n by simp_all
          show ?thesis
            apply (rule runs_to_bind_exception)
            apply runs_to_vcg
            apply (rule get_byte'_step[OF h2])
            subgoal premises g for t3
            proof -
              have h3: "hst cs p0 s 3 t3"
                using g by (simp add: numeral_eq_Suc)
              have hb3: "heap_w8 t3 (hdr_'' s) = ?b 0" "heap_w8 t3 (hdr_'' s +\<^sub>p 1) = ?b 1"
                using g e0 e1 by simp_all
              show ?thesis
                apply (simp only: case_exception_or_result_Result)
                apply (rule exn_bind_goal)
                apply (rule runs_to_weaken[OF gm_restT[OF h3 hb3]])
                subgoal premises w for r4 t4
                proof (cases "?b 2 = 8 \<and> ?b 3 && 0xE0 = 0 \<and> gz_fieldsP (drop p0 cs) (?b 3) \<noteq> None")
                  case True
                  then obtain h where gf: "gz_fieldsP (drop p0 cs) (?b 3) = Some h" and r4: "r4 = Result 8"
                    and h4: "hst cs p0 s h t4"
                    using w by auto
                  have gP: "gz_headerP (drop p0 cs) = Some h"
                    using ghP m01 True gf by simp
                  then show ?thesis
                    unfolding r4 using h4 by runs_to_vcg simp_all
                next
                  case False
                  have r4: "r4 = Exn (- 1)"
                    using w False by simp
                  have gN: "gz_headerP (drop p0 cs) = None"
                    using ghP False by auto
                  then show ?thesis
                    unfolding r4 using m01 by simp
                qed
                done
            qed
            done
        qed
        subgoal premises c
        proof -
          have nm: "\<not> gz_magic (?b 0) (?b 1)"
            using c mgb by (simp split: if_splits)
          have gN: "gz_headerP (drop p0 cs) = None"
            using ghP nm by simp
          show ?thesis
            apply (rule runs_to_weaken[OF gm_otherT[OF v0 v1]])
            apply (fold om_def)
            subgoal premises w for r5 t5
            proof (cases om)
              case True
              then show ?thesis
                using w gN omb by simp
            next
              case False
              have r5: "r5 = Result (- 1)" and t5: "t5 = t"
                using w False by simp_all
              show ?thesis
                unfolding r5 t5
                apply (rule exn_bind_goal)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF trail])
                subgoal premises z for r6 u
                proof -
                  have f1: "first \<noteq> 0 \<Longrightarrow> r6 = Exn (- 1)"
                    using z by simp
                  have f0: "first = 0 \<Longrightarrow> (r6 = Exn (- 2) \<or> r6 = Exn (- 3)) \<and> dec_frame t u \<and>
                      src_eof_'' u = src_eof_'' t"
                    using z by simp
                  have fu: "dec_frame t u \<Longrightarrow> hd_frame s u \<and> hdr_ok cs u"
                    using hd_frame_trans[OF frt hd_frame_dec_frame] hdr_ok_dec_frame[OF hdt] by blast
                  show ?thesis
                  proof (cases "first = 0")
                    case True
                    have d: "dec_frame t u" and eu: "src_eof_'' u = src_eof_'' t"
                      and rr: "r6 = Exn (- 2) \<or> r6 = Exn (- 3)"
                      using f0[OF True] by simp_all
                    have hu: "hd_frame s u" "hdr_ok cs u"
                      using fu[OF d] by simp_all
                    have no: "\<not> other_magic (?b 0) (?b 1)"
                      using False omb by simp
                    show ?thesis
                      using rr
                    proof
                      assume "r6 = Exn (- 2)"
                      then show ?thesis
                        using hu eu eofA gN nm no True by simp
                    next
                      assume "r6 = Exn (- 3)"
                      then show ?thesis
                        using hu eu eofA gN nm no True by simp
                    qed
                  next
                    case False
                    then show ?thesis
                      using f1 gN by simp
                  qed
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed

text \<open>A valid header: \<open>get_method\<close> reads it and returns the method 8.\<close>

theorem get_method'_correct:
  assumes rd: "rd_ok cs p s" and hd: "hdr_ok cs s" and gh: "gz_header cs p = Some e"
  shows "get_method' first \<bullet> s \<lbrace>\<lambda>r t. r = Result 8 \<and> rd_ok cs e t \<and> hdr_ok cs t \<and> hd_frame s t\<rbrace>"
proof -
  obtain h where gP: "gz_headerP (drop p cs) = Some h" and eh: "e = p + h"
    using gz_header_P[OF gh] by blast
  show ?thesis
    apply (rule runs_to_weaken[OF get_methodT[OF rd hd]])
    using gP eh by (auto simp: hst_def)
qed



end

end
