theory Unzip_Header
  imports Gzip.Unzip_Inflate_Block Gzip.Gzip_Spec
begin

section \<open>Reading the gzip header: \<open>get_byte\<close>, \<open>discard_input_bytes\<close>, \<open>get_method\<close>\<close>

context gzip_all_global_addresses
begin

subsection \<open>Reading single bytes\<close>

text \<open>\<open>rd_ok cs q s\<close>: the input reader is at byte \<open>q\<close> of \<open>cs\<close>.\<close>

definition rd_ok :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rd_ok cs q s \<longleftrightarrow> src_ok cs s \<and> inb_ok cs q s"

lemma rd_ok_eof0: "rd_ok cs q s \<Longrightarrow> q \<le> length cs \<Longrightarrow> src_eof_'' s = 0"
  by (auto simp: rd_ok_def inb_ok_def eof_ok_def)

theorem get_byte'_correct:
  assumes rd: "rd_ok cs q s"
  shows "get_byte' \<bullet> s \<lbrace>\<lambda>r t. r = Result (pbyte8 cs q) \<and> rd_ok cs (Suc q) t \<and> dec_frame s t\<rbrace>"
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
    unfolding get_byte'_def
    apply (rule runs_to_condition)
    subgoal premises p
      apply runs_to_vcg
      using v[OF p] inb_ok_take[OF ib p] sok by (simp_all add: rd_ok_def dec_frame_def dec_erase_def)
    subgoal premises p
    proof -
      have sp: "unat (src_pos_'' s) = min (length cs) q"
        using inb_ok_empty[OF ib p] .
      have eo: "eof_ok cs q s"
        using ib by (simp add: inb_ok_def)
      show ?thesis
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF fill_inbuf'_correct[OF sok sp]])
        apply clarsimp
        subgoal for t
          using src_ok_filled[OF sok] inb_ok_filled[OF _ eo] dec_erase_filled(1,2)
          by (simp add: rd_ok_def dec_frame_def)
        done
    qed
    done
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
  ultimately show ?thesis
    unfolding rd_ok_def by blast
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

text \<open>Discarding \<open>n\<close> bytes, as for the extra field.\<close>

theorem discard_count:
  fixes n :: "addr_bitsize word" and fl :: "32 word"
  assumes rd: "rd_ok cs q s" and hd: "hdr_ok cs s" and qn: "q + unat n \<le> length cs" and n16: "unat n < 2 ^ 16"
    and cr: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' s = crc_step 0 (take q cs)"
  shows "discard_input_bytes' n fl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rd_ok cs (q + unat n) t \<and> hdr_ok cs t \<and>
    hd_frame s t \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (take (q + unat n) cs)) \<and>
    (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s)\<rbrace>"
proof -
  define I where "I = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) (t :: lifted_globals).
    \<exists>m. r = Result m \<and> unat m \<le> unat n \<and> rd_ok cs (q + (unat n - unat m)) t \<and> hdr_ok cs t \<and> hd_frame s t \<and>
      (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (take (q + (unat n - unat m)) cs)) \<and>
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
        and crt: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (take (q + (unat n - unat mm)) cs)"
        and crt0: "fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s"
        using p(2) unfolding I_def by auto
      have m0: "mm \<noteq> 0"
        using p(1) mm by simp
      have m1: "0 < unat mm"
        using m0 by (simp add: unat_gt_0)
      define k where "k = q + (unat n - unat mm)"
      have kl: "k < length cs"
        using qn m1 mm(2) by (simp add: k_def)
      have pb: "pbyte8 cs k = cs ! k"
        using kl by (simp add: pbyte8_def)
      have um: "unat (mm - 1) = unat mm - 1"
        using m1 by (simp add: unat_sub word_le_nat_alt unat_gt_0[symmetric])
      have k1: "q + (unat n - unat (mm - 1)) = Suc k"
        using um m1 mm(2) by (simp add: k_def)
      have nmm: "mm \<noteq> - 1"
        using nm1[OF mm(2)] .
      have cs1: "crc_step (crc_'' t) [cs ! k] = crc_step 0 (take (Suc k) cs)" if "fl && 2 \<noteq> 0"
        using crt that crc_step_snoc[OF kl] by (simp add: k_def)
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
          using nmm um m1 k1 pb cs1 i12 hdr_valid[of cs ta 12] mm(2)
          by (auto simp: I_def intro!: hd_frame_crc_upd hd_frame_write)
        using nmm um m1 k1 pb crt0 i12 hdr_valid mm(2)
        by (auto simp: I_def intro!: hd_frame_write)
    qed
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

lemma zstr_end_step:
  assumes "zstr_end cs p = Some p'"
  shows "p < length cs" "cs ! p = 0 \<Longrightarrow> p' = Suc p" "cs ! p \<noteq> 0 \<Longrightarrow> zstr_end cs (Suc p) = Some p'"
    "p' \<le> length cs"
proof -
  have z: "0 \<in> set (drop p cs)" and p': "p' = p + length (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs)) + 1"
    using assms by (simp_all add: zstr_end_def split: if_splits)
  show pl: "p < length cs"
    using z by (cases "p < length cs") auto
  have d: "drop p cs = cs ! p # drop (Suc p) cs"
    using pl by (simp add: Cons_nth_drop_Suc)
  show "cs ! p = 0 \<Longrightarrow> p' = Suc p"
    using p' d by simp
  show "cs ! p \<noteq> 0 \<Longrightarrow> zstr_end cs (Suc p) = Some p'"
    using p' d z by (simp add: zstr_end_def)
  have "length (takeWhile (\<lambda>b. b \<noteq> 0) (drop p cs)) < length (drop p cs)"
    by (rule length_takeWhile_less) (use z in auto)
  then show "p' \<le> length cs"
    using p' by simp
qed

text \<open>Discarding a zero-terminated string, as for the name and the comment.\<close>

theorem discard_zero:
  fixes fl :: "32 word"
  assumes rd: "rd_ok cs q s" and hd: "hdr_ok cs s" and ze: "zstr_end cs q = Some q'"
    and cr: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' s = crc_step 0 (take q cs)"
  shows "discard_input_bytes' (- 1) fl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rd_ok cs q' t \<and> hdr_ok cs t \<and>
    hd_frame s t \<and> (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (take q' cs)) \<and>
    (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s)\<rbrace>"
proof -
  define G where "G = (\<lambda>p t. rd_ok cs p t \<and> hdr_ok cs t \<and> hd_frame s t \<and>
      (fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (take p cs)) \<and> (fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s))"
  define I where "I = (\<lambda>(r :: (unit option, addr_bitsize word) exception_or_result) (t :: lifted_globals).
    (r = Result (- 1) \<and> (\<exists>p. zstr_end cs p = Some q' \<and> G p t)) \<or> (r = Exn () \<and> G q' t))"
  have m1: "(- 1 :: addr_bitsize word) \<noteq> 0"
    by simp
  show ?thesis
    unfolding discard_input_bytes'_def
    apply (simp only: runs_to_finally_iff)
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_whileLoop_exn[where I = I and R = "measure (\<lambda>(m, t). length cs - rd_pos t)"])
    subgoal by simp
    subgoal unfolding I_def G_def using rd hd cr ze by auto
    subgoal premises p for m t
      using p m1 unfolding I_def by clarsimp
    subgoal premises p for e t
      using p unfolding I_def G_def by (auto simp: Exn_def)
    subgoal premises p for m t
    proof -
      obtain k where mm: "m = - 1" and ze1: "zstr_end cs k = Some q'" and rdt: "rd_ok cs k t"
        and hdt: "hdr_ok cs t" and frt: "hd_frame s t"
        and crt: "fl && 2 \<noteq> 0 \<longrightarrow> crc_'' t = crc_step 0 (take k cs)"
        and crt0: "fl && 2 = 0 \<longrightarrow> crc_'' t = crc_'' s"
        using p(2) unfolding I_def G_def by (auto simp: Exn_def)
      note zs = zstr_end_step[OF ze1]
      have kl: "k < length cs"
        using zs(1) .
      have pb: "pbyte8 cs k = cs ! k"
        using kl by (simp add: pbyte8_def)
      have cs1: "crc_step (crc_'' t) [cs ! k] = crc_step 0 (take (Suc k) cs)" if "fl && 2 \<noteq> 0"
        using crt that crc_step_snoc[OF kl] by simp
      have i12: "in_buf p 13 (p +\<^sub>p 12)" for p :: "8 word ptr"
        by simp
      have pos0: "rd_pos t = k"
        using rd_pos_eq[OF rdt] kl by simp
      have pos1: "rd_pos u = Suc k" if "rd_ok cs (Suc k) u" for u
        using rd_pos_eq[OF that] kl by simp
      have q'l: "q' \<le> length cs"
        using zs(4) .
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
          using pb cs1 i12 hdr_valid[of cs ta 12] zs pos0 pos1 kl
          by (auto simp: I_def G_def intro!: hd_frame_crc_upd hd_frame_write)
        using pb crt0 i12 hdr_valid zs pos0 pos1 kl
        by (auto simp: I_def G_def intro!: hd_frame_write)
    qed
    done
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

definition hst :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "hst cs s0 q t \<longleftrightarrow> rd_ok cs q t \<and> hdr_ok cs t \<and> hd_frame s0 t"

lemma hst_write [simp]:
  "hst cs s0 q t \<Longrightarrow> in_buf (hdr_'' t) 13 p \<Longrightarrow> hst cs s0 q (heap_w8_update (\<lambda>a. a(p := c)) t)"
  by (simp add: hst_def hd_frame_write)

lemma hst_crc [simp]: "hst cs s0 q (crc_''_update f t) = hst cs s0 q t"
  by (simp add: hst_def hd_frame_def dec_erase_def)

lemma hst_hdr: "hst cs s0 q t \<Longrightarrow> hdr_'' t = hdr_'' s0"
  by (simp add: hst_def hd_frame_sel)

lemma hst_write2:
  "hst cs s0 q t \<Longrightarrow> in_buf (hdr_'' s0) 13 p \<Longrightarrow> hst cs s0 q (heap_w8_update (\<lambda>a. a(p := c)) t)"
  by (simp add: hst_hdr hst_write)

lemma hst_hdr_ok: "hst cs s0 q t \<Longrightarrow> hdr_ok cs t"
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
  assumes "hst cs s0 q s"
    and "\<And>t. hst cs s0 (q + 1) t \<Longrightarrow> crc_'' t = crc_'' s \<Longrightarrow> hdr_'' t = hdr_'' s0 \<Longrightarrow>
      (\<forall>p. in_buf (hdr_'' s0) 13 p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<Longrightarrow> P (Result (pbyte8 cs q)) t"
  shows "get_byte' \<bullet> s \<lbrace>P\<rbrace>"
proof -
  have rd: "rd_ok cs q s" and hd: "hdr_ok cs s" and fr: "hd_frame s0 s"
    using assms(1) by (simp_all add: hst_def)
  show ?thesis
    apply (rule runs_to_weaken[OF get_byte'_correct[OF rd]])
    apply clarsimp
    subgoal for t
    proof -
      assume r1: "rd_ok cs (Suc q) t" and f1: "dec_frame s t"
      have "hst cs s0 (q + 1) t"
        using r1 hdr_ok_dec_frame[OF hd f1] hd_frame_trans[OF fr hd_frame_dec_frame[OF f1]]
        by (simp add: hst_def)
      moreover have "hdr_'' t = hdr_'' s0"
        using hd_frame_sel[OF hd_frame_dec_frame[OF f1]] hd_frame_sel[OF fr] by simp
      moreover have "\<forall>p. in_buf (hdr_'' s0) 13 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
        using f1 hdr_not_inbuf[OF hd] hd_frame_sel[OF fr] by (simp add: dec_frame_def)
      ultimately show ?thesis
        using assms(2) crc_dec_frame[OF f1] by blast
    qed
    done
qed

lemma hst_valid:
  assumes "hst cs s0 q t"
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
     unless (UCAST(8 \<rightarrow> 32) c || (UCAST(8 \<rightarrow> 32) ca << 8) = u32_of_ulg (r && 0xFFFF)) (throw (- 1))
   })"

definition gm_name :: "byte \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gm_name flags = unless (uint flags AND 8 = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) flags))"

definition gm_comment :: "byte \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gm_comment flags = unless (uint flags AND 16 = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) flags))"

definition gm_tail :: "byte \<Rightarrow> ulg \<Rightarrow> (int, int, lifted_globals) exn_monad" where
  "gm_tail flags stamp = do {
     liftE (gm_pre flags stamp);
     ret \<leftarrow> liftE (gm_extra flags);
     ret \<leftarrow> liftE (gm_name flags);
     ret \<leftarrow> liftE (gm_comment flags);
     gm_hcrc flags;
     return 8
   }"

lemma get_method_split:
  "get_method' = do {
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s := c)) s);
     c \<leftarrow> get_byte';
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s +\<^sub>p 1));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(hdr_'' s +\<^sub>p 1 := c)) s);
     guard (\<lambda>s. IS_VALID(8 word) s (hdr_'' s));
     ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
     ret \<leftarrow> gets (\<lambda>s. ret \<and> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x8B);
     ret \<leftarrow> condition (\<lambda>s. ret)
       (return (1 :: int))
       (do {
         ret \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s)) = 0x1F);
         gets (\<lambda>s. if ret \<and> UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (hdr_'' s +\<^sub>p 1)) = 0x9E then 1 else 0)
       });
     condition (\<lambda>s. ret \<noteq> 0)
       (do {
         m \<leftarrow> get_byte';
         finally (do {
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
         })
       })
       (finally (return (- 1)))
   }"
  unfolding get_method'_def gm_tail_def gm_pre_def gm_extra_def gm_hcrc_def gm_name_def gm_comment_def
  by (simp add: bind_assoc)

text \<open>The modification time as \<open>get_method\<close> assembles it.\<close>

definition stamp4 :: "byte list \<Rightarrow> ulg" where
  "stamp4 cs = ((UCAST(8 \<rightarrow> addr_bitsize) (cs ! 4) || (UCAST(8 \<rightarrow> addr_bitsize) (cs ! 5) << 8)) ||
     (UCAST(8 \<rightarrow> addr_bitsize) (cs ! 6) << 16)) || (UCAST(8 \<rightarrow> addr_bitsize) (cs ! 7) << 24)"

lemma gz_fields_parts:
  assumes "gz_fields cs f = Some h"
  shows "\<exists>p1 p2 p3. (if bit f FEXTRA then 12 \<le> length cs \<and> p1 = 12 + le_nat (take 2 (drop 10 cs)) else p1 = 10) \<and>
    (if bit f FNAME then zstr_end cs p1 = Some p2 else p2 = p1) \<and>
    (if bit f FCOMMENT then zstr_end cs p2 = Some p3 else p3 = p2) \<and>
    (if bit f FHCRC then p3 + 2 \<le> length cs \<and>
        le_nat (take 2 (drop p3 cs)) = unat (crc32 (take p3 cs)) mod 2 ^ 16 \<and> h = p3 + 2
     else h = p3) \<and> h \<le> length cs"
  using assms unfolding gz_fields_def
  apply (simp only: Option.bind_eq_Some_conv)
  apply (elim exE conjE)
  subgoal for p1 p2 p3 p4
    by (intro exI[of _ p1] exI[of _ p2] exI[of _ p3]) (auto split: if_splits)
  done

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

lemma hst_dec_frame: "hst cs s0 q t \<Longrightarrow> hd_frame t u \<Longrightarrow> rd_ok cs q' u \<Longrightarrow> hdr_ok cs u \<Longrightarrow> hst cs s0 q' u"
  by (auto simp: hst_def intro: hd_frame_trans)

lemma discard_count_hst:
  fixes n :: "addr_bitsize word" and f :: byte
  assumes st: "hst cs s0 q t" and qn: "q + unat n \<le> length cs" and n16: "unat n < 2 ^ 16"
    and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (take q cs)"
  shows "discard_input_bytes' n (UCAST(8 \<rightarrow> 32) f) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 (q + unat n) t' \<and>
    (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (take (q + unat n) cs))\<rbrace>"
  apply (rule runs_to_weaken[OF discard_count[of cs q t n "UCAST(8 \<rightarrow> 32) f"]])
  using st qn n16 cr by (auto simp: flag_fl hst_def intro: hd_frame_trans)

lemma discard_zero_hst:
  fixes f :: byte
  assumes st: "hst cs s0 q t" and ze: "zstr_end cs q = Some q'"
    and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (take q cs)"
  shows "discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) f) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 q' t' \<and>
    (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (take q' cs))\<rbrace>"
  apply (rule runs_to_weaken[OF discard_zero[of cs q t q' "UCAST(8 \<rightarrow> 32) f"]])
  using st ze cr by (auto simp: flag_fl hst_def intro: hd_frame_trans)

text \<open>The optional zero-terminated fields (name, comment).\<close>

lemma opt_zstr:
  fixes f :: byte and m :: int
  assumes st: "hst cs s0 q t" and cr: "bit f 1 \<longrightarrow> crc_'' t = crc_step 0 (take q cs)"
    and mk: "uint f AND m = 0 \<longleftrightarrow> \<not> bit f k"
    and ze: "if bit f k then zstr_end cs q = Some q' else q' = q"
  shows "unless (uint f AND m = 0) (discard_input_bytes' (- 1) (UCAST(8 \<rightarrow> 32) f)) \<bullet> t \<lbrace>\<lambda>r t'.
    r = Result () \<and> hst cs s0 q' t' \<and> (bit f 1 \<longrightarrow> crc_'' t' = crc_step 0 (take q' cs))\<rbrace>"
proof (cases "bit f k")
  case True
  then have z: "zstr_end cs q = Some q'"
    using ze by simp
  show ?thesis
    using True mk by (simp add: runs_to_weaken[OF discard_zero_hst[OF st z cr]])
next
  case False
  then show ?thesis
    using mk ze st cr by runs_to_vcg simp_all
qed

lemma hst_heap:
  assumes st: "hst cs s0 q t"
    and f: "\<forall>p. \<not> in_buf (hdr_'' s0) 13 p \<longrightarrow> f (heap_w8 t) p = heap_w8 t p"
  shows "hst cs s0 q (heap_w8_update f t)"
proof -
  have rd: "rd_ok cs q t" and hd: "hdr_ok cs t" and fr: "hd_frame s0 t" and he: "hdr_'' t = hdr_'' s0"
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
  have ib: "inb_ok cs q t"
    using rd by (simp add: rd_ok_def)
  have iok: "inb_ok cs q (heap_w8_update f t)"
    by (rule inb_ok_cong[OF ib]) (use fi in simp_all)
  have "hd_frame s0 (heap_w8_update f t)"
    using fr f he by (auto simp: hd_frame_def dec_erase_def)
  then show ?thesis
    using sok iok hd by (simp add: hst_def rd_ok_def)
qed

lemma heap_bytes_crc [simp]: "heap_bytes (crc_''_update f s) p n = heap_bytes s p n"
  by (simp add: heap_bytes_def)

lemma stamp4_bytes:
  "UCAST(addr_bitsize \<rightarrow> 8) (stamp4 cs && 0xFF) = cs ! 4" "UCAST(addr_bitsize \<rightarrow> 8) ((stamp4 cs >> 8) && 0xFF) = cs ! 5"
  "UCAST(addr_bitsize \<rightarrow> 8) ((stamp4 cs >> 16) && 0xFF) = cs ! 6" "UCAST(addr_bitsize \<rightarrow> 8) (stamp4 cs >> 24) = cs ! 7"
  unfolding stamp4_def by (simp_all add: stamp_bytes)

lemma less10_cases: "(i :: nat) < 10 \<Longrightarrow> i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7 \<or> i = 8 \<or> i = 9"
  by auto

lemma gm_pre_correct:
  assumes st: "hst cs s0 10 t" and l10: "10 \<le> length cs" and c2: "cs ! 2 = 8"
    and hb: "heap_w8 t (hdr_'' s0) = cs ! 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = cs ! 1"
      "heap_w8 t (hdr_'' s0 +\<^sub>p 8) = cs ! 8" "heap_w8 t (hdr_'' s0 +\<^sub>p 9) = cs ! 9"
  shows "gm_pre (cs ! 3) (stamp4 cs) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 10 t' \<and>
    (bit (cs ! 3) 1 \<longrightarrow> crc_'' t' = crc_step 0 (take 10 cs)) \<and> (\<not> bit (cs ! 3) 1 \<longrightarrow> crc_'' t' = crc_'' t)\<rbrace>"
proof (cases "bit (cs ! 3) 1")
  case False
  then show ?thesis
    unfolding gm_pre_def using st by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have he: "hdr_'' t = hdr_'' s0"
    using hst_hdr[OF st] .
  have T1: "bit (cs ! 3) (Suc 0)"
    using True by simp
  have hb': "heap_w8 t (hdr_'' t) = cs ! 0" "heap_w8 t (hdr_'' t +\<^sub>p 1) = cs ! 1"
      "heap_w8 t (hdr_'' t +\<^sub>p 8) = cs ! 8" "heap_w8 t (hdr_'' t +\<^sub>p 9) = cs ! 9"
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
          ((\<lambda>h. h(hdr_'' t +\<^sub>p 7 := UCAST(addr_bitsize \<rightarrow> 8) (stamp4 cs >> 24))) \<circ>
           ((\<lambda>h. h(hdr_'' t +\<^sub>p 6 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp4 cs >> 16) && 0xFF))) \<circ>
            ((\<lambda>h. h(hdr_'' t +\<^sub>p 5 := UCAST(addr_bitsize \<rightarrow> 8) ((stamp4 cs >> 8) && 0xFF))) \<circ>
             ((\<lambda>h. h(hdr_'' t +\<^sub>p 4 := UCAST(addr_bitsize \<rightarrow> 8) (stamp4 cs && 0xFF))) \<circ>
              ((\<lambda>h. h(hdr_'' t +\<^sub>p 3 := cs ! 3)) \<circ> (\<lambda>h. h(hdr_'' t +\<^sub>p 2 := 8)))))))
          t) (hdr_'' t) 10 = take 10 cs"
          by (rule nth_equalityI) (use l10 c2 hb' in \<open>auto simp: stamp4_bytes dest!: less10_cases\<close>)
        then show ?thesis
          by simp
      qed
      done
    subgoal using st by simp
    subgoal using T1 by simp
    done
qed

lemma gm_extra_correct:
  assumes st: "hst cs s0 10 t" and cr: "bit (cs ! 3) 1 \<longrightarrow> crc_'' t = crc_step 0 (take 10 cs)"
    and p1: "if bit (cs ! 3) 2 then 12 \<le> length cs \<and> p1 = 12 + le_nat (take 2 (drop 10 cs)) else p1 = 10"
    and p1l: "p1 \<le> length cs"
  shows "gm_extra (cs ! 3) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 p1 t' \<and>
    (bit (cs ! 3) 1 \<longrightarrow> crc_'' t' = crc_step 0 (take p1 cs))\<rbrace>"
proof (cases "bit (cs ! 3) 2")
  case False
  then have "p1 = 10"
    using p1 by simp
  then show ?thesis
    unfolding gm_extra_def using False st cr by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have l12: "12 \<le> length cs" and p1e: "p1 = 12 + le_nat (take 2 (drop 10 cs))"
    using p1 True by simp_all
  have he: "hdr_'' t = hdr_'' s0"
    using hst_hdr[OF st] .
  have pb10: "pbyte8 cs 10 = cs ! 10" "pbyte8 cs 11 = cs ! 11"
    using l12 by (simp_all add: pbyte8_def)
  have le2: "le_nat (take 2 (drop 10 cs)) = unat (cs ! 10) + 256 * unat (cs ! 11)"
    using take2_drop[of 10 cs] l12 by (simp add: le_nat2)
  have lenv: "unat (ulg_of_u32 (UCAST(8 \<rightarrow> 32) (cs ! 10) ||
      SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (cs ! 11) << 8))) = unat (cs ! 10) + 256 * unat (cs ! 11)"
    by (simp add: scast_shift8 or_shift8_32 unat_ucast_up_simp)
  have lenv': "unat (UCAST(8 \<rightarrow> 32) (cs ! 10) ||
      SCAST(32 signed \<rightarrow> 32) (UCAST(8 \<rightarrow> 32 signed) (cs ! 11) << 8)) = unat (cs ! 10) + 256 * unat (cs ! 11)"
    by (simp add: scast_shift8 or_shift8_32)
  have tk12: "take 12 cs = take 10 cs @ [cs ! 10, cs ! 11]"
    using take_add[of 10 2 cs] take2_drop[of 10 cs] l12 by simp
  show ?thesis
    unfolding gm_extra_def
    apply (simp add: flag_uint True)
    apply runs_to_vcg
    apply (rule get_byte'_step[OF st])
    apply clarsimp
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    apply (rule get_byte'_step, (rule hst_write2, assumption, simp))
    apply (clarsimp simp: pb10)
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    subgoal using unat_lt2p[of "cs ! 11"] by simp
    subgoal premises p for ta tb
    proof -
      define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' tb +\<^sub>p 11 := cs ! 11)) tb"
      have hX: "hst cs s0 12 X"
        unfolding X_def using hst_write2[OF p(5), of "hdr_'' s0 +\<^sub>p 11" "cs ! 11"] p(7) by simp
      have hX10: "heap_w8 X (hdr_'' s0 +\<^sub>p 10) = cs ! 10" "heap_w8 X (hdr_'' s0 +\<^sub>p 11) = cs ! 11"
        using p(7,8) by (simp_all add: X_def)
      have crX: "crc_'' X = crc_step 0 (take 10 cs)"
        using p(6) cr p(9) by (simp add: X_def)
      have hbX: "heap_bytes X (hdr_'' tb +\<^sub>p 10) 2 = [cs ! 10, cs ! 11]"
        using hX10 p(7) by (simp add: heap_bytes_def X_def ptr_add_add8 numeral_2_eq_2)
      have cr12: "crc_step (crc_'' X) [cs ! 10, cs ! 11] = crc_step 0 (take 12 cs)"
        using crX tk12 by (simp add: crc_step_append)
      have hY: "hst cs s0 12 (X\<lparr>crc_'' := crc_step 0 (take 12 cs)\<rparr>)"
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
        apply (rule runs_to_weaken[OF discard_count_hst[OF hY]])
        subgoal using p1l p1e le2 by (simp add: lenv lenv')
        subgoal using lenv lenv' unat_lt2p[of "cs ! 10"] unat_lt2p[of "cs ! 11"] by simp
        subgoal by simp
        subgoal using p1e le2 by (simp add: lenv lenv')
        done
    qed
    subgoal premises p for ta tb
    proof -
      define X where "X = heap_w8_update (\<lambda>a. a(hdr_'' tb +\<^sub>p 11 := cs ! 11)) tb"
      have hX: "hst cs s0 12 X"
        unfolding X_def using hst_write2[OF p(5), of "hdr_'' s0 +\<^sub>p 11" "cs ! 11"] p(7) by simp
      show ?thesis
        apply (fold X_def)
        apply (rule runs_to_weaken[OF discard_count_hst[OF hX]])
        subgoal using p1l p1e le2 by (simp add: lenv lenv')
        subgoal using lenv lenv' unat_lt2p[of "cs ! 10"] unat_lt2p[of "cs ! 11"] by simp
        subgoal using p(9) by simp
        subgoal using p1e le2 p(9) by (simp add: lenv lenv')
        done
    qed
    done
qed

lemma crc_step0: "crc_step 0 xs = ulg_of_u32 (crc32 xs)"
  by (simp add: crc_step_def crc32_def)

lemma hcrc_eq:
  assumes l: "p + 2 \<le> length cs"
    and ck: "le_nat (take 2 (drop p cs)) = unat (crc32 (take p cs)) mod 2 ^ 16"
  shows "UCAST(8 \<rightarrow> 32) (cs ! p) || (UCAST(8 \<rightarrow> 32) (cs ! Suc p) << 8) =
    u32_of_ulg (crc_step 0 (take p cs) && 0xFFFF)"
proof -
  have m: "(0xFFFF :: ulg) = mask 16"
    by (simp add: mask_eq_exp_minus_1)
  have lhs: "unat (UCAST(8 \<rightarrow> 32) (cs ! p) || (UCAST(8 \<rightarrow> 32) (cs ! Suc p) << 8)) =
      unat (crc32 (take p cs)) mod 2 ^ 16"
    using or_shift8_32[of "cs ! p" "cs ! Suc p"] ck take2_drop[OF l] by (simp add: le_nat2)
  have "unat (crc_step 0 (take p cs) && 0xFFFF) = unat (crc32 (take p cs)) mod 2 ^ 16"
    unfolding m crc_step0 by (simp add: unat_and_mask_mod unat_ucast_up_simp)
  moreover have "unat (crc_step 0 (take p cs) && 0xFFFF) < 2 ^ 32"
    using calculation by simp
  ultimately have rhs: "unat (u32_of_ulg (crc_step 0 (take p cs) && 0xFFFF)) =
      unat (crc32 (take p cs)) mod 2 ^ 16"
    by (simp add: unat_ucast)
  show ?thesis
    using lhs rhs by (simp add: word_unat_eq_iff)
qed

lemma gm_hcrc_correct:
  assumes st: "hst cs s0 p3 t" and cr: "bit (cs ! 3) 1 \<longrightarrow> crc_'' t = crc_step 0 (take p3 cs)"
    and hc: "if bit (cs ! 3) 1 then p3 + 2 \<le> length cs \<and>
        le_nat (take 2 (drop p3 cs)) = unat (crc32 (take p3 cs)) mod 2 ^ 16 \<and> h = p3 + 2
      else h = p3"
  shows "gm_hcrc (cs ! 3) \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> hst cs s0 h t'\<rbrace>"
proof (cases "bit (cs ! 3) 1")
  case False
  then have "h = p3"
    using hc by simp
  then show ?thesis
    unfolding gm_hcrc_def using False st by runs_to_vcg (simp_all add: flag_uint)
next
  case True
  have l: "p3 + 2 \<le> length cs" and ck: "le_nat (take 2 (drop p3 cs)) = unat (crc32 (take p3 cs)) mod 2 ^ 16"
    and he: "h = p3 + 2"
    using hc True by simp_all
  have crt: "crc_'' t = crc_step 0 (take p3 cs)"
    using cr True by simp
  have pb: "pbyte8 cs p3 = cs ! p3" "pbyte8 cs (p3 + 1) = cs ! Suc p3"
    using l by (simp_all add: pbyte8_def)
  have nn: "hdr_'' t \<noteq> NULL"
    using valid8_nonnull[OF hst_valid(2)[OF st]] .
  have c0: "crc_step (crc_'' t) (heap_bytes t (hdr_'' t) (unat (0 :: 32 word))) = crc_'' t"
    using crt crc_step_append[of 0 "take p3 cs" "[]"] by (simp add: heap_bytes_def)
  have c0': "crc_step (crc_'' t) (heap_bytes t (hdr_'' t) 0) = crc_'' t"
    using c0 by simp
  have tt: "t\<lparr>crc_'' := crc_'' t\<rparr> = t"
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
    apply (clarsimp simp: pb)
    apply runs_to_vcg
    apply (rule get_byte'_step, assumption)
    apply (clarsimp simp: pb)
    apply runs_to_vcg
    using hcrc_eq[OF l ck] crt he True l by (simp_all add: pb pbyte8_def)
qed

lemma gm_tail_correct:
  assumes st: "hst cs s0 10 t" and gh: "gz_header cs = Some h"
    and hb: "heap_w8 t (hdr_'' s0) = cs ! 0" "heap_w8 t (hdr_'' s0 +\<^sub>p 1) = cs ! 1"
      "heap_w8 t (hdr_'' s0 +\<^sub>p 8) = cs ! 8" "heap_w8 t (hdr_'' s0 +\<^sub>p 9) = cs ! 9"
  shows "gm_tail (cs ! 3) (stamp4 cs) \<bullet> t \<lbrace>\<lambda>r t'. r = Result 8 \<and> hst cs s0 h t'\<rbrace>"
proof -
  have l10: "10 \<le> length cs" and c2: "cs ! 2 = 8" and gf: "gz_fields cs (cs ! 3) = Some h"
    using gh by (simp_all add: gz_header_def split: if_splits)
  obtain p1 p2 p3 where
    F1: "if bit (cs ! 3) 2 then 12 \<le> length cs \<and> p1 = 12 + le_nat (take 2 (drop 10 cs)) else p1 = 10"
    and F2: "if bit (cs ! 3) 3 then zstr_end cs p1 = Some p2 else p2 = p1"
    and F3: "if bit (cs ! 3) 4 then zstr_end cs p2 = Some p3 else p3 = p2"
    and F4: "if bit (cs ! 3) 1 then p3 + 2 \<le> length cs \<and>
        le_nat (take 2 (drop p3 cs)) = unat (crc32 (take p3 cs)) mod 2 ^ 16 \<and> h = p3 + 2 else h = p3"
    and F5: "h \<le> length cs"
    using gz_fields_parts[OF gf] unfolding FEXTRA_def FNAME_def FCOMMENT_def FHCRC_def by blast
  have m12: "p1 \<le> p2" "p2 \<le> p3" "p3 \<le> h"
    using F2 F3 F4 zstr_end_mono by (auto split: if_splits dest: zstr_end_mono)
  have h1: "p1 \<le> length cs"
    using m12 F5 by simp
  show ?thesis
    unfolding gm_tail_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF gm_pre_correct[OF st l10 c2 hb]])
    apply clarsimp
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF gm_extra_correct[OF _ _ F1 h1]])
      apply assumption
     apply (simp add: One_nat_def)
    apply clarsimp
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF opt_zstr[OF _ _ flag_uint(3) F2, folded gm_name_def]])
      apply assumption
     apply (simp add: One_nat_def)
    apply clarsimp
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF opt_zstr[OF _ _ flag_uint(4) F3, folded gm_comment_def]])
      apply assumption
     apply (simp add: One_nat_def)
    apply clarsimp
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF gm_hcrc_correct[OF _ _ F4]])
      apply assumption
     apply (simp add: One_nat_def)
    apply clarsimp
    done
qed

theorem get_method'_correct:
  assumes rd: "rd_ok cs 0 s" and hd: "hdr_ok cs s" and gh: "gz_header cs = Some h"
  shows "get_method' \<bullet> s \<lbrace>\<lambda>r t. r = Result 8 \<and> rd_ok cs h t \<and> hdr_ok cs t \<and> hd_frame s t\<rbrace>"
proof -
  have l10: "10 \<le> length cs" and c0: "cs ! 0 = 0x1F" and c1: "cs ! 1 = 0x8B" and c2: "cs ! 2 = 8"
    and c3: "cs ! 3 && 0xE0 = 0" and gf: "gz_fields cs (cs ! 3) = Some h"
    using gh by (simp_all add: gz_header_def split: if_splits)
  have pb: "pbyte8 cs j = cs ! j" if "j < 10" for j
    using that l10 by (simp add: pbyte8_def)
  note fb = flag_bits[OF c3]
  have h0: "hst cs s 0 s"
    using rd hd by (simp add: hst_def)
  have pbS: "pbyte8 cs (0) = cs ! 0" "pbyte8 cs (Suc 0) = cs ! 1" "pbyte8 cs (Suc (Suc 0)) = cs ! 2" "pbyte8 cs (Suc (Suc (Suc 0))) = cs ! 3" "pbyte8 cs (Suc (Suc (Suc (Suc 0)))) = cs ! 4" "pbyte8 cs (Suc (Suc (Suc (Suc (Suc 0))))) = cs ! 5" "pbyte8 cs (Suc (Suc (Suc (Suc (Suc (Suc 0)))))) = cs ! 6" "pbyte8 cs (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0))))))) = cs ! 7" "pbyte8 cs (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0)))))))) = cs ! 8" "pbyte8 cs (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0))))))))) = cs ! 9"
    using pb by (simp_all add: eval_nat_numeral)
  have p012: "pbyte8 cs 0 = 0x1F" "pbyte8 cs (Suc 0) = 0x8B" "pbyte8 cs (Suc (Suc 0)) = 8"
    using pbS c0 c1 c2 by simp_all
  show ?thesis
    unfolding get_method_split
    apply runs_to_vcg
    apply (rule get_byte'_step[OF h0])
    apply clarsimp
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    apply (rule get_byte'_step)
     apply (rule hst_write2, assumption, simp)
    apply (clarsimp simp: p012)
    apply runs_to_vcg
    apply (auto intro: hst_valid simp: p012)[2]
    apply (rule get_byte'_step)
     apply (rule hst_write2, assumption, simp)
    apply (clarsimp simp: p012)
    apply runs_to_vcg
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    apply (rule get_byte'_step, (assumption | (rule hst_write2, assumption, simp)))
    apply (clarsimp simp: p012 pbS fb)
    apply runs_to_vcg
    subgoal by (auto intro: hst_valid)
    subgoal premises p for t ta tb tc td te tf tg th ti
    proof -
      have h9: "hst cs s (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0)))))))))) ti"
        using p by simp
      have e10: "Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc (Suc 0))))))))) = (10 :: nat)"
        by simp
      have h10: "hst cs s 10 (heap_w8_update (\<lambda>a. a(hdr_'' ti +\<^sub>p 9 := cs ! 9)) ti)"
        using hst_write2[OF h9[unfolded e10], of "hdr_'' s +\<^sub>p 9" "cs ! 9"] p by simp
      show ?thesis
        apply (rule runs_to_weaken[OF gm_tail_correct[OF h10 gh, unfolded stamp4_def]])
        using p c0 c1 by (auto simp: stamp4_def hst_def)
    qed
    subgoal premises p for t ta
      using p by (auto dest!: spec[where x = "hdr_'' s"])
    done
qed

end

end
