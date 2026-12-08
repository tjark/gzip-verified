theory Unzip_Output
  imports Unzip_Needbits
begin

section \<open>The decoder's output: sliding window and destination buffer\<close>

text \<open>
  Memory layout: \<open>window[0..WSIZE)\<close> and \<open>dst[0..dst_cap)\<close> are valid and disjoint from each other,
  from \<open>inbuf[0..INBUFSIZ)\<close> and from \<open>src[0..src_len)\<close>.
\<close>

definition mem_ok :: "lifted_globals \<Rightarrow> bool" where
  "mem_ok s \<longleftrightarrow> valid_buf s (window_'' s) 32768 \<and> valid_buf s (dst_'' s) (unat (dst_cap_'' s)) \<and>
     (\<forall>j<32768. \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j) \<and>
                \<not> in_buf (src_'' s) (unat (src_len_'' s)) (window_'' s +\<^sub>p int j) \<and>
                \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)) \<and>
     (\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j) \<and>
                \<not> in_buf (src_'' s) (unat (src_len_'' s)) (dst_'' s +\<^sub>p int j)) \<and>
     unat (dst_cap_'' s) \<le> 2 ^ 62"

text \<open>
  \<open>out_hist os s\<close>: the window holds the last 32K bytes of the output \<open>os\<close>, the most recent
  one just before position \<open>outcnt\<close> (cyclically).
\<close>

definition out_hist :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_hist os s \<longleftrightarrow> (\<forall>k < min 32768 (length os).
     heap_w8 s (window_'' s +\<^sub>p int ((unat (outcnt_'' s) + 32767 - k) mod 32768)) =
     os ! (length os - Suc k))"

text \<open>
  \<open>out_raw obs os s\<close>: \<open>obs\<close> is the output of the earlier members, already in \<open>dst\<close>; the output of
  the current member so far is \<open>os\<close>: its first part was flushed to \<open>dst\<close> after \<open>obs\<close>, the last
  \<open>outcnt\<close> bytes are still in the window. Everything fits into \<open>dst\<close>.
\<close>

definition out_raw :: "byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_raw obs os s \<longleftrightarrow> unat (outcnt_'' s) \<le> 32768 \<and> unat (outcnt_'' s) \<le> length os \<and>
     gz_dst_overflow_'' s = 0 \<and> length obs + length os \<le> unat (dst_cap_'' s) \<and> out_hist os s \<and>
     (let d = length os - unat (outcnt_'' s) in
       unat (gz_dst_len_'' s) = length obs + d \<and>
       (\<forall>j<length obs + d. heap_w8 s (dst_'' s +\<^sub>p int j) = (obs @ os) ! j) \<and>
       sint (bytes_out_'' s) = int (length obs + d) \<and> crc_of (crc_'' s) (take d os))"

text \<open>Between calls, the window is not full, and \<open>fresh\<close> says whether nothing was flushed yet.\<close>

definition out_ok :: "byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_ok obs os s \<longleftrightarrow> out_raw obs os s \<and> unat (outcnt_'' s) < 32768 \<and>
     (fresh_'' s \<noteq> 0 \<longrightarrow> length os = unat (outcnt_'' s)) \<and>
     (fresh_'' s = 0 \<longrightarrow> 32768 + unat (outcnt_'' s) \<le> length os)"

text \<open>Writing output changes only the heap in \<open>window\<close> and \<open>dst\<close>, and the output counters.\<close>

definition out_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "out_erase s = s\<lparr>heap_w8 := (\<lambda>_. 0), outcnt_'' := 0, gz_dst_len_'' := 0, fresh_'' := 0,
     crc_'' := 0, bytes_out_'' := 0\<rparr>"

definition out_frame :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_frame s t \<longleftrightarrow> out_erase t = out_erase s \<and>
     (\<forall>p. \<not> in_buf (window_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow>
          heap_w8 t p = heap_w8 s p)"

lemma out_frame_refl [simp]: "out_frame s s"
  by (simp add: out_frame_def)

lemma out_erase_sel:
  assumes "out_erase t = out_erase s"
  shows "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "inbuf_'' t = inbuf_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
proof -
  have "window_'' (out_erase t) = window_'' (out_erase s)" "dst_'' (out_erase t) = dst_'' (out_erase s)"
    "dst_cap_'' (out_erase t) = dst_cap_'' (out_erase s)" "inbuf_'' (out_erase t) = inbuf_'' (out_erase s)"
    "src_'' (out_erase t) = src_'' (out_erase s)" "src_len_'' (out_erase t) = src_len_'' (out_erase s)"
    "gz_dst_overflow_'' (out_erase t) = gz_dst_overflow_'' (out_erase s)"
    using assms by simp_all
  then show "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "inbuf_'' t = inbuf_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
    by (simp_all add: out_erase_def)
qed

context gzip_all_global_addresses
begin

lemma write_dst'_correct:
  assumes "gz_dst_len_'' s < dst_cap_'' s" "valid_buf s (dst_'' s) (unat (dst_cap_'' s))"
  shows "write_dst' c \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> t = gz_dst_len_''_update (\<lambda>a. a + 1)
            (heap_w8_update (\<lambda>a. a(dst_'' s +\<^sub>p uint (gz_dst_len_'' s) := c)) s)\<rbrace>"
proof -
  have "\<forall>j<unat (dst_cap_'' s). IS_VALID(8 word) s (dst_'' s +\<^sub>p int j)"
    using assms(2) by (simp add: valid_buf_def)
  moreover have "unat (gz_dst_len_'' s) < unat (dst_cap_'' s)"
    using assms(1) by (simp add: word_less_nat_alt)
  ultimately have "IS_VALID(8 word) s (dst_'' s +\<^sub>p int (unat (gz_dst_len_'' s)))"
    by blast
  then show ?thesis
    unfolding write_dst'_def using assms(1)
    by runs_to_vcg
qed

end

lemma out_erase_valid:
  assumes "out_erase t = out_erase s"
  shows "IS_VALID(8 word) t p = IS_VALID(8 word) s p"
proof -
  have "IS_VALID(8 word) (out_erase t) p = IS_VALID(8 word) (out_erase s) p"
    using assms by simp
  then show ?thesis
    by (simp add: out_erase_def)
qed

text \<open>The unflushed window bytes are the last \<open>outcnt\<close> output bytes.\<close>

lemma out_raw_window:
  assumes "out_raw obs os s" "j < unat (outcnt_'' s)"
  shows "heap_w8 s (window_'' s +\<^sub>p int j) = os ! (length os - unat (outcnt_'' s) + j)"
proof -
  let ?W = "unat (outcnt_'' s)"
  have W: "?W \<le> 32768" "?W \<le> length os" and h: "out_hist os s"
    using assms(1) by (simp_all add: out_raw_def)
  let ?k = "?W - Suc j"
  have k: "?k < min 32768 (length os)"
    using assms(2) W by (auto simp: min_def)
  have "(?W + 32767 - ?k) mod 32768 = j"
  proof -
    have "?W + 32767 - ?k = 32768 + j"
      using assms(2) by simp
    then show ?thesis
      using assms(2) W by simp
  qed
  moreover have "length os - Suc ?k = length os - ?W + j"
    using assms(2) W by simp
  ultimately show ?thesis
    using h k unfolding out_hist_def by (metis (no_types, lifting))
qed

lemma valid_bufD:
  "valid_buf s p n \<Longrightarrow> j < n \<Longrightarrow> IS_VALID(8 word) s (p +\<^sub>p int j)"
  by (simp add: valid_buf_def)

lemma in_bufI: "j < n \<Longrightarrow> in_buf p n (p +\<^sub>p int j)"
  unfolding in_buf_def by blast

context gzip_all_global_addresses
begin

text \<open>Flushing appends the unflushed window bytes to \<open>dst\<close>.\<close>

theorem flush_window'_correct:
  assumes raw: "out_raw obs os s" and mem: "mem_ok s"
  shows "flush_window' \<bullet> s \<lbrace>\<lambda>r t. outcnt_'' t = 0 \<and> out_erase t = out_erase s \<and> fresh_'' t = fresh_'' s \<and>
      unat (gz_dst_len_'' t) = length obs + length os \<and>
      (\<forall>j<length obs + length os. heap_w8 t (dst_'' s +\<^sub>p int j) = (obs @ os) ! j) \<and>
      (\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
      sint (bytes_out_'' t) = int (length obs + length os) \<and> crc_of (crc_'' t) os\<rbrace>"
proof -
  let ?W = "unat (outcnt_'' s)" and ?N = "obs @ os" and ?d = "length os - unat (outcnt_'' s)"
    and ?D = "length (obs @ os) - unat (outcnt_'' s)"
  have W: "?W \<le> 32768" "?W \<le> length os" and cap: "length ?N \<le> unat (dst_cap_'' s)"
    and dl: "unat (gz_dst_len_'' s) = ?D" and dv: "\<forall>j<?D. heap_w8 s (dst_'' s +\<^sub>p int j) = ?N ! j"
    and bo: "sint (bytes_out_'' s) = int ?D" and cr: "crc_of (crc_'' s) (take ?d os)"
    using raw by (simp_all add: out_raw_def Let_def)
  have cap32: "unat (dst_cap_'' s) < 2 ^ LENGTH(addr_bitsize)"
    using unat_lt2p[of "dst_cap_'' s"] by simp
  have cap62: "unat (dst_cap_'' s) \<le> 2 ^ 62"
    using mem by (simp add: mem_ok_def)
  show ?thesis
  proof (cases "outcnt_'' s = 0")
    case True
    have D: "?D = length ?N"
      using True by simp
    show ?thesis
      unfolding flush_window'_def
      apply runs_to_vcg
      using True dl dv bo cr D by auto
  next
    case False
    have W0: "0 < ?W"
      using False by (simp add: unat_gt_0)
    have vw: "\<forall>i < unat (outcnt_'' s). IS_VALID(8 word) s (window_'' s +\<^sub>p int i)"
      using mem W valid_bufD[of s "window_'' s" 32768] by (simp add: mem_ok_def)
    have nn: "window_'' s \<noteq> NULL"
    proof -
      have "IS_VALID(8 word) s (window_'' s +\<^sub>p int 0)"
        using vw W0 by blast
      then show ?thesis
        by (intro valid8_nonnull) simp
    qed
    have hb: "heap_bytes s (window_'' s) ?W = drop ?d os"
      unfolding heap_bytes_def using out_raw_window[OF raw] W by (intro nth_equalityI) simp_all
    define c1 where "c1 = crc_step (crc_'' s) (drop ?d os)"
    have cc: "(if window_'' s = NULL then 0 else crc_step (crc_'' s) (heap_bytes s (window_'' s) (unat (outcnt_'' s)))) = c1"
      using nn hb unfolding c1_def by simp
    have cr1: "crc_of c1 os"
    proof -
      have nd: "drop ?d os \<noteq> []"
        using W0 W(2) by auto
      show ?thesis
        using crc_of_append[OF cr, of "drop ?d os"] unfolding c1_def by (simp only: nd if_False append_take_drop_id)
    qed
    define I where "I = (\<lambda>(i :: 32 word) t. unat i \<le> ?W \<and> outcnt_'' t = outcnt_'' s \<and>
        out_erase t = out_erase s \<and> fresh_'' t = fresh_'' s \<and> unat (gz_dst_len_'' t) = ?D + unat i \<and>
        (\<forall>j<?D + unat i. heap_w8 t (dst_'' s +\<^sub>p int j) = ?N ! j) \<and>
        (\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
        crc_'' t = c1 \<and> bytes_out_'' t = bytes_out_'' s)"
    show ?thesis
      unfolding flush_window'_def
      apply runs_to_vcg
      subgoal using False by simp
      subgoal using False by simp
      subgoal using False by simp
      subgoal using False by simp
      apply (rule runs_to_weaken[OF updcrc'_correct[where p = "window_'' s" and s = s and n = "outcnt_'' s"]])
      subgoal using vw by simp
      unfolding cc
      apply clarsimp
      apply (rule runs_to_bind)
      apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i, t). ?W - unat i)"])
      subgoal by simp
      subgoal using dl dv by (simp add: I_def out_erase_def)
      subgoal premises x for i t
      proof -
        have i: "unat i \<le> ?W" and oc: "outcnt_'' t = outcnt_'' s"
          and er: "out_erase t = out_erase s" and fr: "fresh_'' t = fresh_'' s"
          and dlt: "unat (gz_dst_len_'' t) = ?D + unat i"
          and dvt: "\<forall>j<?D + unat i. heap_w8 t (dst_'' s +\<^sub>p int j) = ?N ! j"
          and ht: "\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p"
          and ct: "crc_'' t = c1" and bt: "bytes_out_'' t = bytes_out_'' s"
          using x unfolding I_def by simp_all
        have nl: "\<not> i < outcnt_'' t"
          using x by simp
        have ie: "unat i = ?W"
          using i nl oc by (simp add: word_less_nat_alt)
        have bsum: "sint (bytes_out_'' s) + uint (outcnt_'' s) = int (length ?N)"
        proof -
          have u: "uint (outcnt_'' s) = int ?W"
            by (rule uint_nat)
          show ?thesis
            unfolding u using bo W(2) by simp
        qed
        have bnd: "int (length ?N) < 2 ^ 63"
          using cap cap62 by simp
        have bnd2: "int (length ?N) \<le> LONG_MAX" "- LONG_MAX - 1 \<le> int (length ?N)"
          using bnd by (simp_all add: LONG_MAX_def)
        have e: "UCAST(32 \<rightarrow> 64 signed) (outcnt_'' s) = word_of_int (uint (outcnt_'' s))"
          by (rule ucast_eq)
        have sb: "sint (bytes_out_'' s + UCAST(32 \<rightarrow> 64 signed) (outcnt_'' s)) = int (length ?N)"
          unfolding e by (subst sint64_add) (use bsum bnd in simp_all)
        have eq: "?D + unat i = length ?N"
          using ie W(2) by simp
        show ?thesis
          using bt oc bsum bnd2 er fr dlt eq dvt ht sb ct cr1 by (simp add: runs_to_iff out_erase_def)
      qed
      subgoal for i t
      proof -
        assume c: "i < outcnt_'' t" and "I i t"
        then have i: "unat i \<le> ?W" and oc: "outcnt_'' t = outcnt_'' s"
          and er: "out_erase t = out_erase s" and fr: "fresh_'' t = fresh_'' s"
          and dlt: "unat (gz_dst_len_'' t) = ?D + unat i"
          and dvt: "\<forall>j<?D + unat i. heap_w8 t (dst_'' s +\<^sub>p int j) = ?N ! j"
          and ht: "\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p"
          and ct: "crc_'' t = c1" and bt: "bytes_out_'' t = bytes_out_'' s"
          by (auto simp: I_def)
        note sel = out_erase_sel[OF er]
        have iW: "unat i < ?W"
          using c oc by (simp add: word_less_nat_alt)
        have room: "gz_dst_len_'' t < dst_cap_'' t"
          using dlt iW W cap sel by (simp add: word_less_nat_alt)
        have dl1: "unat (gz_dst_len_'' t + 1) = unat (gz_dst_len_'' t) + 1"
        proof -
          have "unat (gz_dst_len_'' t + 1) = unat (gz_dst_len_'' t) + unat (1 :: ulg)"
            using room unat_lt2p[of "dst_cap_'' t"]
            by (intro unat_add_lem[THEN iffD1]) (simp add: word_less_nat_alt)
          then show ?thesis by simp
        qed
        have vd: "valid_buf t (dst_'' t) (unat (dst_cap_'' t))"
          using mem sel by (simp add: mem_ok_def valid_buf_def out_erase_valid[OF er])
        have "\<forall>j<32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)"
          using mem by (simp add: mem_ok_def)
        moreover have "unat i < 32768"
          using iW W by simp
        ultimately have wnd: "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int (unat i))"
          by blast
        have DD: "?D + unat i = length obs + (?d + unat i)"
          using W(2) by simp
        have NN: "?N ! (?D + unat i) = os ! (?d + unat i)"
          unfolding DD by (rule nth_append_length_plus)
        have wv: "heap_w8 t (window_'' t +\<^sub>p uint i) = ?N ! (?D + unat i)"
          unfolding NN using ht[rule_format, OF wnd] out_raw_window[OF raw iW] sel by simp
        have wvalid: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint i)"
          using mem iW W sel valid_bufD[of s "window_'' s" 32768 "unat i"]
          by (simp add: mem_ok_def out_erase_valid[OF er])
        have ul: "uint (gz_dst_len_'' t) = int (?D + unat i)"
        proof -
          have "int (unat (gz_dst_len_'' t)) = int (?D + unat i)"
            using dlt by simp
          then show ?thesis by simp
        qed
        have i1: "unat (i + 1) = unat i + 1"
        proof -
          have "unat (i + 1) = unat i + unat (1 :: 32 word)"
            using iW W by (intro unat_add_lem[THEN iffD1]) simp
          then show ?thesis by simp
        qed
        show ?thesis
          apply runs_to_vcg
          subgoal by (rule wvalid)
          apply (rule runs_to_weaken[OF write_dst'_correct[OF room vd]])
          apply clarsimp
          apply runs_to_vcg
          unfolding I_def
          apply (intro conjI allI impI)
          subgoal using i1 iW by simp
          subgoal using oc by simp
          subgoal using er by (simp add: out_erase_def)
          subgoal using fr by simp
          subgoal using dlt dl1 i1 iW W by simp
          subgoal for j
          proof -
            assume j: "j < ?D + unat (i + 1)"
            show ?thesis
            proof (cases "j = ?D + unat i")
              case True
              have "dst_'' t +\<^sub>p uint (gz_dst_len_'' t) = dst_'' s +\<^sub>p int j"
                using True ul sel by simp
              then show ?thesis
                using True wv by simp
            next
              case False
              then have "j < ?D + unat i"
                using j i1 by simp
              moreover have "dst_'' s +\<^sub>p int j \<noteq> dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
              proof
                assume "dst_'' s +\<^sub>p int j = dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
                then have "dst_'' s +\<^sub>p int j = dst_'' s +\<^sub>p int (?D + unat i)"
                  using ul sel by simp
                then have "j = ?D + unat i"
                  using cap cap32 iW W \<open>j < ?D + unat i\<close> by (intro ptr_add_inj8) simp_all
                with \<open>j < ?D + unat i\<close> show False by simp
              qed
              ultimately show ?thesis
                using dvt by simp
            qed
          qed
          subgoal for p
          proof -
            assume p: "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p"
            have "p \<noteq> dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
            proof
              assume "p = dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
              moreover have "unat (gz_dst_len_'' t) < unat (dst_cap_'' s)"
                using room sel by (simp add: word_less_nat_alt)
              ultimately show False
                using p sel in_bufI[of "unat (gz_dst_len_'' t)" "unat (dst_cap_'' s)" "dst_'' s"]
                by simp
            qed
            then show ?thesis
              using ht p by simp
          qed
          subgoal using ct by simp
          subgoal using bt by simp
          subgoal using iW W i1 by simp
          done
      qed
      done
  qed
qed

end

lemma out_hist_put:
  assumes "out_hist os s" "unat (outcnt_'' s) < 32768" "unat (outcnt_'' s) \<le> length os"
    and "valid_buf s (window_'' s) 32768"
  shows "out_hist (os @ [c])
    (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(window_'' s +\<^sub>p uint (outcnt_'' s) := c)) s))"
  unfolding out_hist_def
proof (intro allI impI)
  fix k
  assume k: "k < min 32768 (length (os @ [c]))"
  let ?W = "unat (outcnt_'' s)"
  let ?P = "window_'' s +\<^sub>p uint (outcnt_'' s)"
  have w1: "unat (outcnt_'' s + 1) = ?W + 1"
  proof -
    have "unat (outcnt_'' s + 1) = ?W + unat (1 :: 32 word)"
      using assms(2) by (intro unat_add_lem[THEN iffD1]) simp
    then show ?thesis by simp
  qed
  let ?X = "outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(?P := c)) s)"
  have hp: "heap_w8 ?X = (heap_w8 s)(?P := c)"
    by simp
  have sx: "window_'' ?X = window_'' s" "outcnt_'' ?X = outcnt_'' s + 1"
    by simp_all
  show "heap_w8 ?X (window_'' ?X +\<^sub>p int ((unat (outcnt_'' ?X) + 32767 - k) mod 32768)) =
      (os @ [c]) ! (length (os @ [c]) - Suc k)"
  proof (cases k)
    case 0
    have "?W + 1 + 32767 - k = ?W + 32768"
      using 0 by simp
    then have "(unat (outcnt_'' s + 1) + 32767 - k) mod 32768 = ?W"
      using w1 assms(2) by simp
    then have "window_'' s +\<^sub>p int ((unat (outcnt_'' s + 1) + 32767 - k) mod 32768) = ?P"
      by simp
    then show ?thesis
      using 0 hp sx by simp
  next
    case (Suc k')
    have k': "k' < 32767" "k' < length os"
      using k Suc by simp_all
    have e1: "unat (outcnt_'' s + 1) + 32767 - k = ?W + 32767 - k'"
      using w1 Suc by simp
    define x where "x = (?W + 32767 - k') mod 32768"
    have x: "x < 32768"
      by (simp add: x_def)
    have ne: "window_'' s +\<^sub>p int x \<noteq> ?P"
    proof
      assume "window_'' s +\<^sub>p int x = ?P"
      then have "window_'' s +\<^sub>p int x = window_'' s +\<^sub>p int ?W"
        by simp
      then have e: "x = ?W"
        using assms(2) x by (intro ptr_add_inj8) simp_all
      have d: "1 \<le> 32767 - k'"
        using k' by simp
      show False
      proof (cases "?W + 32767 - k' < 32768")
        case True
        then have "x = ?W + 32767 - k'"
          by (simp add: x_def)
        with e d show False by simp
      next
        case False
        have "?W + 32767 - k' < 2 * 32768"
          using assms(2) by simp
        then have "x = ?W + 32767 - k' - 32768"
          using False unfolding x_def by (subst mod_if) simp
        with e k' False show False by simp
      qed
    qed
    have old: "heap_w8 s (window_'' s +\<^sub>p int x) = os ! (length os - Suc k')"
      using assms(1) k' unfolding out_hist_def x_def by simp
    have lt: "length os - Suc k' < length os"
      using k' by simp
    have "(os @ [c]) ! (length (os @ [c]) - Suc k) = os ! (length os - Suc k')"
      using Suc lt by (simp add: nth_append)
    moreover have "heap_w8 (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(?P := c)) s))
      (window_'' s +\<^sub>p int ((unat (outcnt_'' s + 1) + 32767 - k) mod 32768)) = heap_w8 s (window_'' s +\<^sub>p int x)"
      unfolding hp e1 x_def[symmetric] using ne by simp
    ultimately show ?thesis
      using old sx by simp
  qed
qed

context gzip_all_global_addresses
begin

text \<open>
  Storing a byte into the window: \<open>slide[w++] = c; if (w == WSIZE) {flush_output(w); w = 0;}\<close> with the
  local copy \<open>w\<close> of \<open>wp\<close>.  The facts below are about the view \<open>s\<close> of the state in which
  \<open>outcnt\<close> holds \<open>w\<close>; \<open>s1\<close> is the view after the store, \<open>s2\<close> the state handed to
  \<open>flush_window\<close> when the window is full.
\<close>

lemma put_window_facts:
  fixes s :: lifted_globals and c :: "8 word"
  assumes ok: "out_ok obs os s" and mem: "mem_ok s" and room: "length obs + length os < unat (dst_cap_'' s)"
  defines "s1 \<equiv> outcnt_''_update (\<lambda>a. a + 1)
      (heap_w8_update (\<lambda>a. a(window_'' s +\<^sub>p uint (outcnt_'' s) := c)) s)"
  defines "s2 \<equiv> s1\<lparr>fresh_'' := 0\<rparr>"
  shows "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (outcnt_'' s))"
    and "outcnt_'' s = 0x7FFF \<Longrightarrow>
         flush_window' \<bullet> s2 \<lbrace>\<lambda>r t. r = Result () \<and> out_ok obs (os @ [c]) t \<and> out_frame s t \<and> outcnt_'' t = 0\<rbrace>"
    and "outcnt_'' s \<noteq> 0x7FFF \<Longrightarrow> out_ok obs (os @ [c]) s1"
    and "out_frame s s1"
proof -
  let ?W = "unat (outcnt_'' s)"
  have raw: "out_raw obs os s" and W: "?W < 32768"
    and fr1: "fresh_'' s \<noteq> 0 \<longrightarrow> length os = ?W" and fr0: "fresh_'' s = 0 \<longrightarrow> 32768 + ?W \<le> length os"
    using ok by (simp_all add: out_ok_def)
  have Wl: "?W \<le> length os" and h: "out_hist os s" and ovf: "gz_dst_overflow_'' s = 0"
    and dl: "unat (gz_dst_len_'' s) = length obs + (length os - ?W)"
    and dv: "\<forall>j<length obs + (length os - ?W). heap_w8 s (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
    and bo: "sint (bytes_out_'' s) = int (length obs + (length os - ?W))" and cr: "crc_of (crc_'' s) (take (length os - ?W) os)"
    using raw by (simp_all add: out_raw_def Let_def)
  have vw: "valid_buf s (window_'' s) 32768"
    using mem by (simp add: mem_ok_def)
  have "IS_VALID(8 word) s (window_'' s +\<^sub>p int ?W)"
    using valid_bufD[OF vw W] .
  then have v: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (outcnt_'' s))"
    by simp
  have w1: "unat (outcnt_'' s1) = ?W + 1"
  proof -
    have "unat (outcnt_'' s + 1) = ?W + unat (1 :: 32 word)"
      using W by (intro unat_add_lem[THEN iffD1]) simp
    then show ?thesis by (simp add: s1_def)
  qed
  have h1: "out_hist (os @ [c]) s1"
    unfolding s1_def by (rule out_hist_put[OF h W Wl vw])
  have wd: "\<forall>j<unat (dst_cap_'' s). dst_'' s +\<^sub>p int j \<noteq> window_'' s +\<^sub>p uint (outcnt_'' s)"
  proof (intro allI impI notI)
    fix j assume j: "j < unat (dst_cap_'' s)" and e: "dst_'' s +\<^sub>p int j = window_'' s +\<^sub>p uint (outcnt_'' s)"
    have "\<forall>j<32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)"
      using mem by (simp add: mem_ok_def)
    then have "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int ?W)"
      using W by blast
    moreover have "in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int ?W)"
      unfolding in_buf_def using e j by (intro exI[of _ j]) simp
    ultimately show False
      by blast
  qed
  have dv1: "\<forall>j<length obs + (length os - ?W). heap_w8 s1 (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
  proof (intro allI impI)
    fix j assume j: "j < length obs + (length os - ?W)"
    then have "j < unat (dst_cap_'' s)"
      using room by simp
    then have "dst_'' s +\<^sub>p int j \<noteq> window_'' s +\<^sub>p uint (outcnt_'' s)"
      using wd by blast
    then show "heap_w8 s1 (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
      using dv j by (simp add: s1_def)
  qed
  have sel1: "gz_dst_overflow_'' s1 = gz_dst_overflow_'' s" "dst_'' s1 = dst_'' s"
    "dst_cap_'' s1 = dst_cap_'' s" "gz_dst_len_'' s1 = gz_dst_len_'' s" "window_'' s1 = window_'' s"
    "fresh_'' s1 = fresh_'' s"
    by (simp_all add: s1_def)
  have raw1: "out_raw obs (os @ [c]) s1"
    unfolding out_raw_def Let_def
    apply (simp add: w1 ovf h1 dl sel1)
    apply (intro conjI allI impI)
    subgoal using W by simp
    subgoal using Wl by simp
    subgoal using room by simp
    subgoal for j
    proof -
      assume j: "j < length obs + (length os - unat (outcnt_'' s))"
      then have jl: "j < length (obs @ os)" by simp
      have "(obs @ os @ [c]) ! j = (obs @ os) ! j"
        using nth_append[of "obs @ os" "[c]" j] jl by simp
      then show ?thesis using dv1 j by simp
    qed
    subgoal using bo by (simp add: s1_def)
    subgoal using cr by (simp add: s1_def)
    done
  have er1: "out_erase s1 = out_erase s"
    by (simp add: s1_def out_erase_def)
  have hp1: "\<forall>p. \<not> in_buf (window_'' s) 32768 p \<longrightarrow> heap_w8 s1 p = heap_w8 s p"
  proof (intro allI impI)
    fix p assume "\<not> in_buf (window_'' s) 32768 p"
    moreover have "in_buf (window_'' s) 32768 (window_'' s +\<^sub>p uint (outcnt_'' s))"
      using in_bufI[OF W, of "window_'' s"] by simp
    ultimately have "p \<noteq> window_'' s +\<^sub>p uint (outcnt_'' s)"
      by blast
    then show "heap_w8 s1 p = heap_w8 s p"
      by (simp add: s1_def)
  qed
  have raw2: "out_raw obs (os @ [c]) s2"
    using raw1 by (simp add: s2_def out_raw_def out_hist_def Let_def)
  have mem1: "mem_ok s1"
    using mem by (simp add: s1_def mem_ok_def valid_buf_def)
  have mem2: "mem_ok s2"
    using mem1 by (simp add: s2_def mem_ok_def valid_buf_def)
  have frame1: "out_frame s s1"
    unfolding out_frame_def using er1 hp1 by blast
  show "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (outcnt_'' s))"
    by (rule v)
  show "out_frame s s1"
    by (rule frame1)
  show "outcnt_'' s = 0x7FFF \<Longrightarrow>
         flush_window' \<bullet> s2 \<lbrace>\<lambda>r t. r = Result () \<and> out_ok obs (os @ [c]) t \<and> out_frame s t \<and> outcnt_'' t = 0\<rbrace>"
    apply (rule runs_to_weaken[OF flush_window'_correct[OF raw2 mem2]])
    apply (elim conjE)
    subgoal premises p for r t
      proof -
        have full: "outcnt_'' s = 0x7FFF" and t0: "outcnt_'' t = 0" and er: "out_erase t = out_erase s2"
          and ft: "fresh_'' t = fresh_'' s2" and dlt: "unat (gz_dst_len_'' t) = length obs + length (os @ [c])"
          and dvt: "\<forall>j<length obs + length (os @ [c]). heap_w8 t (dst_'' s2 +\<^sub>p int j) = (obs @ os @ [c]) ! j"
          and ht: "\<forall>p. \<not> in_buf (dst_'' s2) (unat (dst_cap_'' s2)) p \<longrightarrow> heap_w8 t p = heap_w8 s2 p"
          and rr: "r = Result ()" and bot: "sint (bytes_out_'' t) = int (length obs + length (os @ [c]))"
          and crt: "crc_of (crc_'' t) (os @ [c])"
          using p by simp_all
        note sel = out_erase_sel[OF er]
        have sel2: "window_'' s2 = window_'' s" "dst_'' s2 = dst_'' s" "dst_cap_'' s2 = dst_cap_'' s"
          "gz_dst_overflow_'' s2 = gz_dst_overflow_'' s" "outcnt_'' s2 = outcnt_'' s1"
          by (simp_all add: s2_def s1_def)
        have W1: "?W + 1 = 32768"
          using full by simp
        have hist: "out_hist (os @ [c]) t"
          unfolding out_hist_def
        proof (intro allI impI)
          fix k assume k: "k < min 32768 (length (os @ [c]))"
          have nd: "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int ((32767 - k) mod 32768))"
          proof -
            have "\<forall>j<32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)"
              using mem by (simp add: mem_ok_def)
            moreover have "(32767 - k) mod 32768 < 32768"
              by simp
            ultimately show ?thesis by blast
          qed
          have "heap_w8 s1 (window_'' s +\<^sub>p int ((unat (outcnt_'' s1) + 32767 - k) mod 32768)) =
                (os @ [c]) ! (length (os @ [c]) - Suc k)"
            using h1 k sel1 by (simp add: out_hist_def)
          moreover have "(unat (outcnt_'' s1) + 32767 - k) mod 32768 = (32767 - k) mod 32768"
          proof -
            have "k < 32768" using k by simp
            then have "unat (outcnt_'' s1) + 32767 - k = (32767 - k) + 32768"
              using w1 W1 by simp
            then show ?thesis by simp
          qed
          ultimately show "heap_w8 t (window_'' t +\<^sub>p int ((unat (outcnt_'' t) + 32767 - k) mod 32768)) =
                (os @ [c]) ! (length (os @ [c]) - Suc k)"
            using t0 sel sel2 ht nd by (simp add: s2_def)
        qed
        have ok: "out_ok obs (os @ [c]) t"
          unfolding out_ok_def out_raw_def Let_def
          using t0 sel sel2 ovf room hist dlt dvt ft W1 Wl bot crt by (simp add: s2_def)
        have fr: "out_frame s t"
          unfolding out_frame_def
        proof (intro conjI allI impI)
          show "out_erase t = out_erase s"
            using er er1 by (simp add: s2_def out_erase_def)
          fix q assume "\<not> in_buf (window_'' s) 32768 q \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) q"
          then show "heap_w8 t q = heap_w8 s q"
            using ht hp1 sel2 by (simp add: s2_def)
        qed
        show ?thesis
          using rr ok fr t0 by simp
      qed
    done
  show "outcnt_'' s \<noteq> 0x7FFF \<Longrightarrow> out_ok obs (os @ [c]) s1"
    proof -
      assume "outcnt_'' s \<noteq> 0x7FFF"
      then have nw: "?W \<noteq> 32767"
        by (simp add: word_unat_eq_iff)
      have lt: "unat (outcnt_'' s1) < 32768"
        using w1 W nw by simp
      have f1: "fresh_'' s1 \<noteq> 0 \<longrightarrow> length (os @ [c]) = unat (outcnt_'' s1)"
        using fr1 w1 sel1 by simp
      have f0: "fresh_'' s1 = 0 \<longrightarrow> 32768 + unat (outcnt_'' s1) \<le> length (os @ [c])"
        using fr0 w1 sel1 by simp
      have "out_ok obs (os @ [c]) s1"
        unfolding out_ok_def using raw1 lt f1 f0 by blast
      then show ?thesis
        by simp
    qed
qed

lemma out_ok_outcnt_same: "outcnt_'' t = w \<Longrightarrow> out_ok obs os (t\<lparr>outcnt_'' := w\<rparr>) = out_ok obs os t"
  by (simp add: out_ok_def out_raw_def out_hist_def Let_def)

definition put_slide where
  "put_slide C w = do {
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint w));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(window_'' s +\<^sub>p uint w := C s)) s);
     w \<leftarrow> return (w + 1);
     condition (\<lambda>s. w = 0x8000)
       (do {
          modify (fresh_''_update (\<lambda>old. 0));
          modify (outcnt_''_update (\<lambda>old. 0x8000));
          ret \<leftarrow> flush_window';
          return 0
        })
       (return w)
   }"

lemma put_slide_bind:
  "do {
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint w));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(window_'' s +\<^sub>p uint w := C s)) s);
     w \<leftarrow> return (w + 1);
     w \<leftarrow> condition (\<lambda>s. w = 0x8000)
       (do {
          modify (fresh_''_update (\<lambda>old. 0));
          modify (outcnt_''_update (\<lambda>old. 0x8000));
          ret \<leftarrow> flush_window';
          return 0
        })
       (return w);
     f w
   } = do { w \<leftarrow> put_slide C w; f w }"
  by (simp add: put_slide_def bind_assoc)

theorem put_slide_correct:
  assumes ok: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s" and room: "length obs + length os < unat (dst_cap_'' s)"
  shows "put_slide C w \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>w'. r = Result w' \<and> out_ok obs (os @ [C s]) (t\<lparr>outcnt_'' := w'\<rparr>) \<and> out_frame s t\<rbrace>"
proof -
  define S where "S = s\<lparr>outcnt_'' := w\<rparr>"
  define h where "h = heap_w8_update (\<lambda>h. h(window_'' s +\<^sub>p uint w := C s)) s"
  have okS: "out_ok obs os S"
    using ok by (simp add: S_def)
  have memS: "mem_ok S"
    using mem unfolding S_def mem_ok_def valid_buf_def by simp
  have roomS: "length obs + length os < unat (dst_cap_'' S)"
    using room by (simp add: S_def)
  have W: "unat w < 32768"
    using okS by (simp add: out_ok_def S_def)
  have eS: "out_erase S = out_erase s"
    by (simp add: S_def out_erase_def)
  have frS: "out_frame S t \<Longrightarrow> out_frame s t" for t
    using eS by (simp add: out_frame_def S_def)
  have frh: "out_frame s h"
    unfolding out_frame_def
  proof (intro conjI allI impI)
    show "out_erase h = out_erase s"
      by (simp add: h_def out_erase_def)
    fix p assume "\<not> in_buf (window_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p"
    moreover have "in_buf (window_'' s) 32768 (window_'' s +\<^sub>p uint w)"
      using in_bufI[OF W, of "window_'' s"] by simp
    ultimately have "p \<noteq> window_'' s +\<^sub>p uint w"
      by blast
    then show "heap_w8 h p = heap_w8 s p"
      by (simp add: h_def)
  qed
  note F1 = put_window_facts(1)[OF okS memS roomS]
  note F2 = put_window_facts(2)[OF okS memS roomS, of "C s"]
  note F3 = put_window_facts(3)[OF okS memS roomS, of "C s"]
  have s1: "outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(window_'' S +\<^sub>p uint (outcnt_'' S) := C s)) S) =
            h\<lparr>outcnt_'' := w + 1\<rparr>"
    by (simp add: S_def h_def)
  have v: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint w)"
    using F1 by (simp add: S_def)
  show ?thesis
    unfolding put_slide_def
    apply runs_to_vcg
    subgoal by (rule v)
    subgoal premises p
    proof -
      have w: "outcnt_'' S = 0x7FFF"
        using p by (simp add: S_def)
      have st: "outcnt_''_update (\<lambda>old. 0x8000) (fresh_''_update (\<lambda>old. 0)
                  (heap_w8_update (\<lambda>h. h(window_'' s +\<^sub>p uint w := C s)) s)) =
                (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(window_'' S +\<^sub>p uint (outcnt_'' S) := C s)) S))\<lparr>fresh_'' := 0\<rparr>"
        using w by (simp add: S_def)
      show ?thesis
        unfolding st
        apply (rule runs_to_weaken[OF F2[OF w]])
        subgoal for r t
          apply (elim conjE)
          apply simp
          apply runs_to_vcg
          using frS by (simp add: out_ok_outcnt_same)
        done
    qed
    subgoal premises p
    proof -
      have w: "outcnt_'' S \<noteq> 0x7FFF"
        using p by (simp add: S_def)
      have "out_ok obs (os @ [C s]) (h\<lparr>outcnt_'' := w + 1\<rparr>)"
        using F3[OF w] unfolding s1 .
      then show ?thesis
        using frh by (simp add: h_def)
    qed
    subgoal using frh by (simp add: h_def)
    done
qed

end

end
