theory Unzip_Output
  imports Unzip_Needbits
begin

section \<open>The decoder's output: sliding window and destination buffer\<close>

text \<open>
  Memory layout: \<open>window[0..WSIZE)\<close> and \<open>dst[0..dst_cap)\<close> are valid and disjoint from each other,
  from \<open>inbuf[0..INBUFSIZ)\<close> and from \<open>src[0..src_len)\<close>.
\<close>

text \<open>The result \<open>*t\<close> of \<open>huft_build\<close>, which its helper \<open>huft_tables\<close> writes through \<open>hb_r\<close>.\<close>

abbreviation huft_t :: "lifted_globals \<Rightarrow> 32 word" where
  "huft_t s \<equiv> heap_w32 s (hb_r_'' s)"

text \<open>The output parameter \<open>int *m\<close> of \<open>huft_build\<close> as a pointer into \<open>heap_w32\<close>, and its value.\<close>

abbreviation mptr :: "32 signed word ptr \<Rightarrow> 32 word ptr" where
  "mptr m \<equiv> PTR_COERCE(32 signed word \<rightarrow> 32 word) m"

abbreviation slv :: "lifted_globals \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 signed word" where
  "slv s m \<equiv> UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (mptr m))"

definition mem_ok :: "lifted_globals \<Rightarrow> bool" where
  "mem_ok s \<longleftrightarrow> valid_buf s (window_'' s) 32768 \<and> valid_buf s (dst_'' s) (unat (dst_cap_'' s)) \<and>
     (\<forall>j<32768. \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j) \<and>
                \<not> in_buf (src_'' s) (unat (src_len_'' s)) (window_'' s +\<^sub>p int j) \<and>
                \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)) \<and>
     (\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j) \<and>
                \<not> in_buf (src_'' s) (unat (src_len_'' s)) (dst_'' s +\<^sub>p int j))"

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
  \<open>outcnt\<close> bytes are still in the window. Everything fits into \<open>dst\<close>. The part about \<open>dst\<close>
  holds until the input is read past its end: then \<open>fill_inbuf\<close> flushes the window, like Gzip
  before it exits, and nothing is written afterwards (T6).
\<close>

text \<open>
  \<open>dst_hold xs s\<close>: \<open>dst\<close> holds the bytes \<open>xs\<close> written so far, as far as they fit into its \<open>dst_cap\<close>
  bytes; \<open>gz_dst_overflow\<close> is set exactly when they do not fit.
\<close>

definition dst_hold :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dst_hold xs s \<longleftrightarrow> unat (gz_dst_len_'' s) = min (length xs) (unat (dst_cap_'' s)) \<and>
     (gz_dst_overflow_'' s \<noteq> 0 \<longleftrightarrow> unat (dst_cap_'' s) < length xs) \<and>
     (\<forall>j < min (length xs) (unat (dst_cap_'' s)). heap_w8 s (dst_'' s +\<^sub>p int j) = xs ! j)"

text \<open>
  The output is bounded by \<open>out_lim = 2^63 - 1\<close> bytes, so that Gzip's byte count \<open>bytes_out\<close> (a signed 64-bit
  \<open>off_t\<close>) cannot overflow.
\<close>

lemma dst_hold_cong:
  assumes "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
    "dst_cap_'' t = dst_cap_'' s" "dst_'' t = dst_'' s"
    "\<forall>j<unat (dst_cap_'' s). heap_w8 t (dst_'' s +\<^sub>p int j) = heap_w8 s (dst_'' s +\<^sub>p int j)"
  shows "dst_hold xs t = dst_hold xs s"
  using assms unfolding dst_hold_def by auto

lemma dst_hold_eqI: "dst_hold xs s \<Longrightarrow> xs = ys \<Longrightarrow> dst_hold ys s"
  by simp

lemma dst_hold_upd [simp]:
  "dst_hold xs (outcnt_''_update f1 s) = dst_hold xs s" "dst_hold xs (crc_''_update f2 s) = dst_hold xs s"
  "dst_hold xs (bytes_out_''_update f3 s) = dst_hold xs s" "dst_hold xs (fresh_''_update f4 s) = dst_hold xs s"
  "dst_hold xs (bb_''_update f5 s) = dst_hold xs s" "dst_hold xs (bk_''_update f6 s) = dst_hold xs s"
  "dst_hold xs (inptr_''_update f7 s) = dst_hold xs s" "dst_hold xs (insize_''_update f8 s) = dst_hold xs s"
  "dst_hold xs (src_pos_''_update f9 s) = dst_hold xs s" "dst_hold xs (src_eof_''_update f10 s) = dst_hold xs s"
  "dst_hold xs (exit_code_''_update f11 s) = dst_hold xs s"
  "dst_hold xs (huft_used_''_update f13 s) = dst_hold xs s" "dst_hold xs (hb_r_''_update f14 s) = dst_hold xs s"
  "dst_hold xs (ll_''_update f16 s) = dst_hold xs s"
  "dst_hold xs (bytes_in_''_update f17 s) = dst_hold xs s" "dst_hold xs (heap_w32_update f18 s) = dst_hold xs s"
  by (simp_all add: dst_hold_def)

text \<open>
  The output is \<open>X\<close>: the buffer \<open>outp\<close> of \<open>cap\<close> bytes holds as much of it as fits, and the
  overflow flag says whether all of it fits.
\<close>

definition outfacts :: "byte list \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "outfacts X outp cap t \<longleftrightarrow> unat (gz_dst_len_'' t) = min (length X) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length X) \<and>
     (\<forall>j < min (length X) (unat cap). heap_w8 t (outp +\<^sub>p int j) = X ! j)"

lemma dst_hold_outfacts: "dst_hold X t \<Longrightarrow> outfacts X (dst_'' t) (dst_cap_'' t) t"
  by (simp add: dst_hold_def outfacts_def)

definition out_lim :: nat where
  "out_lim = 2 ^ 63 - 1"

definition out_raw :: "byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_raw obs os s \<longleftrightarrow> unat (outcnt_'' s) \<le> 32768 \<and> unat (outcnt_'' s) \<le> length os \<and>
     length obs + length os \<le> out_lim \<and> out_hist os s \<and>
     (src_eof_'' s = 0 \<longrightarrow>
       (let d = length os - unat (outcnt_'' s) in
         dst_hold (obs @ take d os) s \<and>
         sint (bytes_out_'' s) = int (length obs + d) \<and> crc_of (crc_'' s) (take d os)))"

text \<open>Between calls, the window is not full, and \<open>fresh\<close> says whether nothing was flushed yet.\<close>

definition out_ok :: "byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_ok obs os s \<longleftrightarrow> out_raw obs os s \<and> unat (outcnt_'' s) < 32768 \<and>
     (fresh_'' s \<noteq> 0 \<longrightarrow> length os = unat (outcnt_'' s)) \<and>
     (fresh_'' s = 0 \<longrightarrow> 32768 + unat (outcnt_'' s) \<le> length os)"

text \<open>Writing output changes only the heap in \<open>window\<close> and \<open>dst\<close>, and the output counters.\<close>

definition out_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "out_erase s = s\<lparr>heap_w8 := (\<lambda>_. 0), outcnt_'' := 0, gz_dst_len_'' := 0, gz_dst_overflow_'' := 0,
     fresh_'' := 0, crc_'' := 0, bytes_out_'' := 0\<rparr>"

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
proof -
  have "window_'' (out_erase t) = window_'' (out_erase s)" "dst_'' (out_erase t) = dst_'' (out_erase s)"
    "dst_cap_'' (out_erase t) = dst_cap_'' (out_erase s)" "inbuf_'' (out_erase t) = inbuf_'' (out_erase s)"
    "src_'' (out_erase t) = src_'' (out_erase s)" "src_len_'' (out_erase t) = src_len_'' (out_erase s)"
    using assms by simp_all
  then show "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "inbuf_'' t = inbuf_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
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

text \<open>Writing a byte to \<open>dst\<close>: it is stored if it fits, otherwise the overflow flag is set.\<close>

lemma dst_hold_write:
  assumes h: "dst_hold xs t" and v: "valid_buf t (dst_'' t) (unat (dst_cap_'' t))"
  shows "write_dst' c \<bullet> t \<lbrace>\<lambda>r u. r = Result () \<and> dst_hold (xs @ [c]) u \<and> out_erase u = out_erase t \<and>
    outcnt_'' u = outcnt_'' t \<and> fresh_'' u = fresh_'' t \<and> crc_'' u = crc_'' t \<and> bytes_out_'' u = bytes_out_'' t \<and>
    (\<forall>p. \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<longrightarrow> heap_w8 u p = heap_w8 t p)\<rbrace>"
proof -
  define L where "L = unat (gz_dst_len_'' t)"
  define C where "C = unat (dst_cap_'' t)"
  have hl: "L = min (length xs) C" and ho: "(gz_dst_overflow_'' t \<noteq> 0) = (C < length xs)"
    and hv: "\<forall>j < min (length xs) C. heap_w8 t (dst_'' t +\<^sub>p int j) = xs ! j"
    using h by (simp_all add: dst_hold_def L_def C_def)
  have C64: "C < 2 ^ LENGTH(addr_bitsize)"
    unfolding C_def by (rule unat_lt2p)
  show ?thesis
  proof (cases "gz_dst_len_'' t < dst_cap_'' t")
    case True
    have LC: "L < C"
      using True by (simp add: L_def C_def word_less_nat_alt)
    have Lx: "L = length xs" and xC: "length xs < C"
      using hl LC by (auto simp: min_def split: if_splits)
    have l1: "unat (gz_dst_len_'' t + 1) = L + 1"
    proof -
      have "unat (gz_dst_len_'' t + 1) = unat (gz_dst_len_'' t) + unat (1 :: ulg)"
        using LC C64 by (intro unat_add_lem[THEN iffD1]) (simp add: L_def)
      then show ?thesis
        by (simp add: L_def)
    qed
    have ul: "uint (gz_dst_len_'' t) = int L"
      unfolding L_def by (rule uint_nat)
    show ?thesis
      apply (rule runs_to_weaken[OF write_dst'_correct[OF True v]])
      apply (simp only: simp_thms)
      apply (elim conjE)
      apply hypsubst
      unfolding dst_hold_def
      apply (intro conjI allI impI)
      subgoal using l1 Lx xC by (simp add: C_def)
      subgoal using ho xC by (simp add: C_def)
      subgoal for r u j
      proof -
        assume j: "j < min (length (xs @ [c])) (unat (dst_cap_'' (gz_dst_len_''_update (\<lambda>a. a + 1)
          (heap_w8_update (\<lambda>a. a(dst_'' t +\<^sub>p uint (gz_dst_len_'' t) := c)) t))))"
        then have j1: "j < length xs + 1"
          by simp
        show ?thesis
        proof (cases "j = length xs")
          case True
          then show ?thesis
            using ul Lx by simp
        next
          case False
          then have jx: "j < length xs"
            using j1 by simp
          have ne: "dst_'' t +\<^sub>p int j \<noteq> dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
          proof
            assume "dst_'' t +\<^sub>p int j = dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
            then have "dst_'' t +\<^sub>p int j = dst_'' t +\<^sub>p int L"
              using ul by simp
            then have "j = L"
              using jx xC C64 Lx by (intro ptr_add_inj8) simp_all
            with jx Lx show False
              by simp
          qed
          have "j < min (length xs) C"
            using jx xC by simp
          then show ?thesis
            using hv ne jx by (simp add: nth_append)
        qed
      qed
      subgoal by (simp add: out_erase_def)
      subgoal by simp
      subgoal by simp
      subgoal by simp
      subgoal by simp
      subgoal for r u p
      proof -
        assume p: "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p"
        have "p \<noteq> dst_'' t +\<^sub>p uint (gz_dst_len_'' t)"
          using p LC ul unfolding in_buf_def C_def by auto
        then show ?thesis
          by simp
      qed
      done
  next
    case False
    have LC: "L = C" and xC: "C \<le> length xs"
      using False hl by (auto simp: L_def C_def word_less_nat_alt min_def split: if_splits)
    show ?thesis
      unfolding write_dst'_def using False
      apply runs_to_vcg
      unfolding dst_hold_def
      apply (intro conjI allI impI)
      subgoal using hl xC by (simp add: L_def C_def min_def)
      subgoal using xC by (simp add: C_def)
      subgoal for j
        using hv xC by (simp add: C_def min_def nth_append split: if_splits)
      subgoal by (simp add: out_erase_def)
      done
  qed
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

text \<open>After the input was read past its end, \<open>flush_window\<close> writes nothing (T6).\<close>

lemma flush_window'_eof:
  assumes "src_eof_'' s \<noteq> 0"
  shows "flush_window' \<bullet> s \<lbrace>\<lambda>r t. t = s\<lparr>outcnt_'' := 0\<rparr>\<rbrace>"
  unfolding flush_window'_def using assms by runs_to_vcg simp_all

theorem flush_window'_correct0:
  assumes raw: "out_raw obs os s" and mem: "mem_ok s" and E: "src_eof_'' s = 0"
  shows "flush_window' \<bullet> s \<lbrace>\<lambda>r t. outcnt_'' t = 0 \<and> out_erase t = out_erase s \<and> fresh_'' t = fresh_'' s \<and>
      dst_hold (obs @ os) t \<and>
      (\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
      sint (bytes_out_'' t) = int (length obs + length os) \<and> crc_of (crc_'' t) os\<rbrace>"
proof -
  let ?W = "unat (outcnt_'' s)" and ?N = "obs @ os" and ?d = "length os - unat (outcnt_'' s)"
    and ?D = "length (obs @ os) - unat (outcnt_'' s)"
  have W: "?W \<le> 32768" "?W \<le> length os" and lN: "length ?N \<le> out_lim"
    and dh0: "dst_hold (obs @ take ?d os) s"
    and bo: "sint (bytes_out_'' s) = int ?D" and cr: "crc_of (crc_'' s) (take ?d os)"
    using raw E by (simp_all add: out_raw_def Let_def)
  have tk: "take ?D ?N = obs @ take ?d os"
    using W(2) by (simp add: take_append)
  have dh: "dst_hold (take ?D ?N) s"
    using dh0 tk by simp
  show ?thesis
  proof (cases "outcnt_'' s = 0")
    case True
    have D: "take ?D ?N = ?N"
      using True by simp
    show ?thesis
      unfolding flush_window'_def
      apply runs_to_vcg
      using True dh D bo cr by auto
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
        out_erase t = out_erase s \<and> fresh_'' t = fresh_'' s \<and> dst_hold (take (?D + unat i) ?N) t \<and>
        (\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
        crc_'' t = c1 \<and> bytes_out_'' t = bytes_out_'' s)"
    show ?thesis
      unfolding flush_window'_def
      apply runs_to_vcg
      apply ((simp add: False E; fail)+)
      apply (rule runs_to_weaken[OF updcrc'_correct[where p = "window_'' s" and s = s and n = "outcnt_'' s"]])
      subgoal using vw by simp
      unfolding cc
      apply clarsimp
      apply (rule runs_to_bind)
      apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i, t). ?W - unat i)"])
      subgoal by simp
      subgoal using dh by (simp add: I_def out_erase_def)
      subgoal premises x for i t
      proof -
        have i: "unat i \<le> ?W" and oc: "outcnt_'' t = outcnt_'' s"
          and er: "out_erase t = out_erase s" and fr: "fresh_'' t = fresh_'' s"
          and dht: "dst_hold (take (?D + unat i) ?N) t"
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
          using lN by (simp add: out_lim_def)
        have bnd2: "int (length ?N) \<le> LONG_MAX" "- LONG_MAX - 1 \<le> int (length ?N)"
          using bnd by (simp_all add: LONG_MAX_def)
        have e: "UCAST(32 \<rightarrow> 64 signed) (outcnt_'' s) = word_of_int (uint (outcnt_'' s))"
          by (rule ucast_eq)
        have sb: "sint (bytes_out_'' s + UCAST(32 \<rightarrow> 64 signed) (outcnt_'' s)) = int (length ?N)"
          unfolding e by (subst sint64_add) (use bsum bnd in simp_all)
        have eq: "take (?D + unat i) ?N = ?N"
          using ie W(2) by simp
        show ?thesis
          using bt oc bsum bnd2 er fr dht eq ht sb ct cr1 by (simp add: runs_to_iff out_erase_def)
      qed
      subgoal for i t
      proof -
        assume c: "i < outcnt_'' t" and "I i t"
        then have i: "unat i \<le> ?W" and oc: "outcnt_'' t = outcnt_'' s"
          and er: "out_erase t = out_erase s" and fr: "fresh_'' t = fresh_'' s"
          and dht: "dst_hold (take (?D + unat i) ?N) t"
          and ht: "\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p"
          and ct: "crc_'' t = c1" and bt: "bytes_out_'' t = bytes_out_'' s"
          by (auto simp: I_def)
        note sel = out_erase_sel[OF er]
        have iW: "unat i < ?W"
          using c oc by (simp add: word_less_nat_alt)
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
        have i1: "unat (i + 1) = unat i + 1"
        proof -
          have "unat (i + 1) = unat i + unat (1 :: 32 word)"
            using iW W by (intro unat_add_lem[THEN iffD1]) simp
          then show ?thesis by simp
        qed
        have tk1: "take (?D + unat i) ?N @ [?N ! (?D + unat i)] = take (?D + unat (i + 1)) ?N"
        proof -
          have lt: "?D + unat i < length ?N"
            using iW W(2) by simp
          have e: "?D + unat (i + 1) = Suc (?D + unat i)"
            using i1 by simp
          show ?thesis
            unfolding e by (rule take_Suc_conv_app_nth[OF lt, symmetric])
        qed
        show ?thesis
          apply runs_to_vcg
          subgoal by (rule wvalid)
          apply (rule runs_to_weaken[OF dst_hold_write[OF dht vd]])
          apply (elim conjE)
          apply (simp only: case_exception_or_result_Result)
          apply runs_to_vcg
          unfolding I_def
          apply (intro conjI allI impI)
          subgoal using i1 iW by simp
          subgoal using oc by simp
          subgoal using er by simp
          subgoal using fr by simp
          subgoal premises u for u
            apply (rule dst_hold_eqI[OF u(1)])
            using wv tk1 by simp
          subgoal premises u for u p
            using u ht sel by simp
          subgoal using ct by simp
          subgoal using bt by simp
          subgoal using iW W i1 by simp
          done
      qed
      done
  qed
qed

text \<open>Both cases: the facts about \<open>dst\<close> hold if the input was not read past its end.\<close>

theorem flush_window'_correct:
  assumes raw: "out_raw obs os s" and mem: "mem_ok s"
  shows "flush_window' \<bullet> s \<lbrace>\<lambda>r t. outcnt_'' t = 0 \<and> out_erase t = out_erase s \<and> fresh_'' t = fresh_'' s \<and>
      (\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
      src_eof_'' t = src_eof_'' s \<and>
      (src_eof_'' s = 0 \<longrightarrow> dst_hold (obs @ os) t \<and>
        sint (bytes_out_'' t) = int (length obs + length os) \<and> crc_of (crc_'' t) os)\<rbrace>"
proof (cases "src_eof_'' s = 0")
  case True
  have e: "src_eof_'' t = src_eof_'' s" if "out_erase t = out_erase s" for t
    using arg_cong[OF that, of src_eof_''] by (simp add: out_erase_def)
  show ?thesis
    apply (rule runs_to_weaken[OF flush_window'_correct0[OF raw mem True]])
    subgoal for r t
      apply (elim conjE)
      apply (frule e)
      apply (intro conjI impI)
             apply assumption+
      done
    done
next
  case False
  show ?thesis
    by (rule runs_to_weaken[OF flush_window'_eof[OF False]]) (use False in \<open>simp add: out_erase_def\<close>)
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
  assumes ok: "out_ok obs os s" and mem: "mem_ok s" and room: "length obs + length os < out_lim"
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
  have Wl: "?W \<le> length os" and h: "out_hist os s"
    using raw by (simp_all add: out_raw_def Let_def)
  have dh: "dst_hold (obs @ take (length os - ?W) os) s"
    and bo: "sint (bytes_out_'' s) = int (length obs + (length os - ?W))" and cr: "crc_of (crc_'' s) (take (length os - ?W) os)"
    if E: "src_eof_'' s = 0"
    using raw E by (simp_all add: out_raw_def Let_def)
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
  have dh1: "dst_hold X s1" if "dst_hold X s" for X
    using that wd unfolding dst_hold_def by (simp add: s1_def)
  have tk: "take (length (os @ [c]) - (?W + 1)) (os @ [c]) = take (length os - ?W) os"
    using Wl by simp
  have sel1: "gz_dst_overflow_'' s1 = gz_dst_overflow_'' s" "dst_'' s1 = dst_'' s"
    "dst_cap_'' s1 = dst_cap_'' s" "gz_dst_len_'' s1 = gz_dst_len_'' s" "window_'' s1 = window_'' s"
    "fresh_'' s1 = fresh_'' s" "src_eof_'' s1 = src_eof_'' s"
    by (simp_all add: s1_def)
  have raw1: "out_raw obs (os @ [c]) s1"
    unfolding out_raw_def Let_def
    apply (simp only: w1 h1 sel1 tk)
    apply (intro conjI allI impI)
    subgoal using W by simp
    subgoal using Wl by simp
    subgoal using room by simp
    subgoal by (rule TrueI)
    subgoal using dh1[OF dh] by simp
    subgoal using bo Wl by (simp add: s1_def)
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
          and ft: "fresh_'' t = fresh_'' s2"
          and ht: "\<forall>p. \<not> in_buf (dst_'' s2) (unat (dst_cap_'' s2)) p \<longrightarrow> heap_w8 t p = heap_w8 s2 p"
          and rr: "r = Result ()" and et: "src_eof_'' t = src_eof_'' s2"
          using p by simp_all
        have dht: "dst_hold (obs @ os @ [c]) t"
          and bot: "sint (bytes_out_'' t) = int (length obs + length (os @ [c]))"
          and crt: "crc_of (crc_'' t) (os @ [c])"
          if E: "src_eof_'' t = 0"
          using p E et by simp_all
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
          using t0 sel sel2 room hist dht ft W1 Wl bot crt et sel1 by (simp add: s2_def)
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
  assumes ok: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s" and room: "length obs + length os < out_lim"
  shows "put_slide C w \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>w'. r = Result w' \<and> out_ok obs (os @ [C s]) (t\<lparr>outcnt_'' := w'\<rparr>) \<and> out_frame s t\<rbrace>"
proof -
  define S where "S = s\<lparr>outcnt_'' := w\<rparr>"
  define h where "h = heap_w8_update (\<lambda>h. h(window_'' s +\<^sub>p uint w := C s)) s"
  have okS: "out_ok obs os S"
    using ok by (simp add: S_def)
  have memS: "mem_ok S"
    using mem unfolding S_def mem_ok_def valid_buf_def by simp
  have roomS: "length obs + length os < out_lim"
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


section \<open>Reading input inside the decoder\<close>

text \<open>
  When the decoder reads past the end of the input, \<open>fill_inbuf\<close> flushes the window (T6). That
  changes the output fields and \<open>dst\<close>, but nothing else: \<open>dec_framef\<close>.
\<close>

definition oerase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "oerase s = s\<lparr>outcnt_'' := 0, gz_dst_len_'' := 0, gz_dst_overflow_'' := 0, crc_'' := 0, bytes_out_'' := 0\<rparr>"

definition dec_framef :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_framef s t \<longleftrightarrow> dec_erase (oerase t) = dec_erase (oerase s) \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
     (src_eof_'' s \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0)"

lemma dec_framef_refl [simp]: "dec_framef s s"
  by (simp add: dec_framef_def)

lemma dec_framef_sel:
  assumes "dec_erase (oerase t) = dec_erase (oerase s)"
  shows "inbuf_'' t = inbuf_'' s" "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "src_'' t = src_'' s" "src_len_'' t = src_len_'' s" "fresh_'' t = fresh_'' s" "huft_pool_'' t = huft_pool_'' s"
  using arg_cong[OF assms, of inbuf_''] arg_cong[OF assms, of window_''] arg_cong[OF assms, of dst_'']
    arg_cong[OF assms, of dst_cap_''] arg_cong[OF assms, of src_''] arg_cong[OF assms, of src_len_'']
    arg_cong[OF assms, of fresh_''] arg_cong[OF assms, of huft_pool_'']
  by (simp_all add: dec_erase_def oerase_def)

lemma dec_erase_oerase_eq:
  assumes "dec_erase t = dec_erase s"
  shows "dec_erase (oerase t) = dec_erase (oerase s)"
proof -
  have c: "dec_erase (oerase x) = oerase (dec_erase x)" for x
    by (cases x) (simp add: dec_erase_def oerase_def)
  show ?thesis
    by (simp only: c assms)
qed

lemma dec_framel_framef:
  assumes "dec_framel s t"
  shows "dec_framef s t"
proof -
  have e: "dec_erase (t\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (s\<lparr>outcnt_'' := 0\<rparr>)"
    and h: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    and m: "src_eof_'' s \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0"
    using assms by (simp_all add: dec_framel_def)
  have c: "dec_erase (oerase x) = (dec_erase (x\<lparr>outcnt_'' := 0\<rparr>))\<lparr>gz_dst_len_'' := 0, gz_dst_overflow_'' := 0, crc_'' := 0, bytes_out_'' := 0\<rparr>" for x
    by (cases x) (simp add: dec_erase_def oerase_def)
  have "dec_erase (oerase t) = dec_erase (oerase s)"
    unfolding c by (simp only: e)
  then show ?thesis
    using h m by (simp add: dec_framef_def)
qed

lemma dec_framef_trans:
  assumes "dec_framef s t" "dec_framef t u"
  shows "dec_framef s u"
proof -
  have e: "dec_erase (oerase t) = dec_erase (oerase s)"
    using assms(1) by (simp add: dec_framef_def)
  note sel = dec_framef_sel[OF e]
  show ?thesis
    using assms sel by (auto simp: dec_framef_def)
qed

lemma mem_ok_erase: "mem_ok (dec_erase (oerase x)) = mem_ok x"
  by (simp add: mem_ok_def valid_buf_def dec_erase_def oerase_def)

lemma mem_ok_framef: "mem_ok s \<Longrightarrow> dec_framef s t \<Longrightarrow> mem_ok t"
  by (metis dec_framef_def mem_ok_erase)

text \<open>\<open>out_raw\<close> (at the decoder's window position \<open>w\<close>) survives reading input.\<close>

lemma out_raw_framel:
  assumes raw: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s" and fr: "dec_framel s t"
  shows "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)"
proof -
  have e: "dec_erase (t\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (s\<lparr>outcnt_'' := 0\<rparr>)"
    and ht: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    and mo: "src_eof_'' t = 0 \<Longrightarrow> src_eof_'' s = 0"
    using fr by (auto simp: dec_framel_def)
  have sel: "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
    "bytes_out_'' t = bytes_out_'' s" "crc_'' t = crc_'' s" "inbuf_'' t = inbuf_'' s"
    using arg_cong[OF e, of window_''] arg_cong[OF e, of dst_''] arg_cong[OF e, of dst_cap_'']
      arg_cong[OF e, of gz_dst_len_''] arg_cong[OF e, of gz_dst_overflow_''] arg_cong[OF e, of bytes_out_'']
      arg_cong[OF e, of crc_''] arg_cong[OF e, of inbuf_'']
    by (simp_all add: dec_erase_def)
  have win: "\<forall>j<32768. \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j)"
    and din: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
    using mem by (simp_all add: mem_ok_def)
  have hw: "heap_w8 t (window_'' s +\<^sub>p int j) = heap_w8 s (window_'' s +\<^sub>p int j)" if "j < 32768" for j
    using ht win that by blast
  have hd: "heap_w8 t (dst_'' s +\<^sub>p int j) = heap_w8 s (dst_'' s +\<^sub>p int j)"
    if "j < unat (dst_cap_'' s)" for j
    using ht din that by blast
  have cap: "length obs + length os \<le> out_lim"
    using raw by (simp add: out_raw_def)
  have hist: "out_hist os (t\<lparr>outcnt_'' := w\<rparr>)"
    using raw hw unfolding out_raw_def out_hist_def by (simp add: sel)
  have dh: "dst_hold X t = dst_hold X s" for X
    by (rule dst_hold_cong) (use sel hd in simp_all)
  show ?thesis
    using raw hist dh mo unfolding out_raw_def Let_def by (auto simp: sel)
qed

context gzip_all_global_addresses
begin

text \<open>The loop of \<open>NEEDBITS(n)\<close>, as AutoCorres2 produces it at every use.\<close>

theorem NEEDBITS_loop:
  assumes ok: "dec_oklr cs i b k s" and la0: "la L k s" and n: "n \<le> 16"
    and raw: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s"
  shows "whileLoop (\<lambda>(b, k) s. k < n)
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
      (b, k) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_oklr cs i b' k' t \<and> la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and>
       dec_framef s t \<and> out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and>
       (src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)) \<and>
       (outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)\<rbrace>"
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>(b, k) t. dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and>
       dec_framef s t \<and> out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and>
       (src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)) \<and>
       (outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)"
        and R = "measure (\<lambda>((b, k), t). 32 - unat k)"])
  subgoal by simp
  subgoal using ok la_mono[OF la0, of "max L (unat n - 1)"] raw mem by simp
  subgoal by (auto simp: not_less)
  apply (simp only: split_paired_all prod.case)
  subgoal for b k t
  proof -
    assume lt: "k < n" and okfr: "dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and>
       dec_framef s t \<and> out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and>
       (src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)) \<and>
       (outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)"
    then have ok: "dec_oklr cs i b k t" and lk: "la (max L (unat n - 1)) k t" and ff: "dec_framef s t"
      and rawt: "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" and memt: "mem_ok t"
      and sg: "src_eof_'' t = 0 \<Longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
      and hg: "(outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)"
      by simp_all
    define kn where "kn = unat k"
    define q where "q = (i + kn) div 8"
    have k15: "kn \<le> 15"
      using lt n by (simp add: kn_def word_less_nat_alt word_le_nat_alt)
    have bk8: "unat (k + 8) = kn + 8"
    proof -
      have "unat (k + 8) = unat k + unat (8 :: 32 word)"
        using k15 by (intro unat_add_lem[THEN iffD1]) (simp add: kn_def)
      then show ?thesis by (simp add: kn_def)
    qed
    have sok: "src_ok cs t" and md: "(i + kn) mod 8 = 0"
      and bo: "buf_ok cs i kn (unat b)" and ib: "inb_ok cs q t"
      using ok by (simp_all add: dec_oklr_def kn_def q_def)
    have kM: "kn + 8 \<le> 8 + max L (unat n - 1)"
      using lt by (simp add: kn_def word_less_nat_alt)
    have laF: "la (max L (unat n - 1)) (k + 8) ta" if "filled cs q0 t0 ta" for q0 t0 ta
      using la_filled[OF that, of "k + 8"] bk8 kM by (simp add: kn_def)
    have nb: "buf_ok cs i (kn + 8) (unat (b || (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs q) << kn)))"
      using buf_ok_or[OF bo md k15] by (simp add: q_def)
    have md': "(i + (kn + 8)) mod 8 = 0" and q': "(i + (kn + 8)) div 8 = Suc q"
      using md by (simp_all add: q_def) presburger+
    have finb: "inbuf_'' t = inbuf_'' s"
      by (rule dec_framef_sel(1)[OF ff[unfolded dec_framef_def, THEN conjunct1]])
    have v: "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p uint (inptr_'' t))" if T: "inptr_'' t < insize_'' t"
    proof -
      have "unat (inptr_'' t) < 32768"
        using ib T by (simp add: inb_ok_def word_less_nat_alt)
      moreover have "\<forall>j<32768. IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int j)"
        using sok by (simp add: src_ok_def valid_buf_def)
      ultimately have "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int (unat (inptr_'' t)))"
        by blast
      then show ?thesis by simp
    qed
    have sok': "src_ok cs (t\<lparr>outcnt_'' := w\<rparr>)"
      using sok by simp
    have eoq: "eof_ok cs q (t\<lparr>outcnt_'' := w\<rparr>)"
      using ib by (simp add: inb_ok_def eof_ok_def)
    show ?thesis
      apply runs_to_vcg
      subgoal by (rule v)
      subgoal premises p
        unfolding dec_oklr_def
        using sok k15 bk8 nb md' q' inb_ok_take[OF ib p] by (simp add: kn_def)
      subgoal premises p
      proof -
        have "unat (inptr_'' t) < 32768"
          using ib p by (simp add: inb_ok_def word_less_nat_alt)
        moreover have "unat (k + 8) = unat k + 8"
          using bk8 by (simp add: kn_def)
        ultimately show ?thesis
          using la_read[OF lk] by simp
      qed
      subgoal using ff by (simp add: dec_framef_def dec_erase_def oerase_def)
      subgoal using rawt by (simp add: out_raw_def out_hist_def Let_def)
      subgoal using memt by (simp add: mem_ok_def valid_buf_def)
      subgoal using sg by (simp add: dec_framel_def dec_erase_def)
      subgoal using bk8 k15 sg by (simp add: kn_def)
      subgoal using hg by simp
      subgoal using hg by simp
      subgoal using bk8 k15 by (simp add: kn_def)
      subgoal premises p
      proof -
        have sp': "unat (src_pos_'' (t\<lparr>outcnt_'' := w\<rparr>)) = min (length cs) q"
          using inb_ok_empty[OF ib p] by simp
        show ?thesis
        proof (cases "q < length cs")
          case qlt: True
          have e0: "src_eof_'' t = 0"
            using ib qlt by (auto simp: inb_ok_def eof_ok_def)
          have fr: "dec_framel s t" and oc: "outcnt_'' s = w \<longrightarrow> outcnt_'' t = w"
            using sg[OF e0] by simp_all
          show ?thesis
            apply (rule runs_to_weaken[OF fill_inbuf'_correct[OF sok' sp' disjI2[OF qlt]]])
            apply clarsimp
            subgoal premises w for ta
            proof -
              have fl: "filled cs q (t\<lparr>outcnt_'' := w\<rparr>) ta"
                using w by simp
              have mo: "src_eof_'' t \<noteq> 0 \<longrightarrow> src_eof_'' ta \<noteq> 0"
                using filled_mono[OF fl] by simp
              have d1: "dec_framel s ta"
                using dec_framel_filled[OF fr dec_erase_filled(1)[OF fl] _ mo] dec_erase_filled(2)[OF fl] by simp
              have d2: "dec_framel t ta"
                using dec_framel_filled[OF dec_framel_refl[of t] dec_erase_filled(1)[OF fl] _ mo]
                  dec_erase_filled(2)[OF fl] by simp
              have F: "la (max L (unat n - 1)) (k + 8) ta" "inb_ok cs (Suc q) ta" "src_ok cs ta"
                  "outcnt_'' ta = w" "dec_framef s ta" "out_raw obs os (ta\<lparr>outcnt_'' := w\<rparr>)" "mem_ok ta"
                  "bb_'' ta = bb_'' t" "bk_'' ta = bk_'' t"
                using laF[OF fl] inb_ok_filled[OF fl eoq] src_ok_filled[OF sok' fl] filled_outcnt[OF fl]
                  dec_framef_trans[OF ff dec_framel_framef[OF d2]] out_raw_framel[OF rawt memt d2]
                  mem_ok_framef[OF memt dec_framel_framef[OF d2]] dec_erase_filled(4,5)[OF fl]
                by simp_all
              show ?thesis
                apply runs_to_vcg
                using k15 bk8 kM nb md' q' F d1 by (auto simp: dec_oklr_def kn_def)
            qed
            done
        next
          case qge: False
          then have q: "length cs \<le> q"
            by simp
          define t1 where "t1 = t\<lparr>outcnt_'' := w\<rparr>"
          have raw2: "out_raw obs os (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
            if "\<forall>p. \<not> in_buf (inbuf_'' t1) 32768 p \<longrightarrow> h p = heap_w8 t1 p" for h
          proof -
            have "dec_framel t1 (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
              using that by (simp add: dec_framel_def dec_erase_def)
            moreover have "out_raw obs os (t1\<lparr>outcnt_'' := w\<rparr>)"
              using rawt by (simp add: t1_def)
            moreover have "mem_ok t1"
              using memt by (simp add: t1_def mem_ok_def valid_buf_def)
            ultimately have r: "out_raw obs os ((t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)\<lparr>outcnt_'' := w\<rparr>)"
              using out_raw_framel by blast
            have eq: "(t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)\<lparr>outcnt_'' := w\<rparr> = t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>"
              by (cases t) (simp add: t1_def)
            show ?thesis
              using r unfolding eq .
          qed
          have mem2: "mem_ok (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)" for h
            using memt by (simp add: t1_def mem_ok_def valid_buf_def)
          have vinb: "IS_VALID(8 word) t (inbuf_'' t)"
          proof -
            have "\<forall>j<32768. IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int j)"
              using sok by (simp add: src_ok_def valid_buf_def)
            then have "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int 0)"
              by (rule allE[of _ 0]) simp
            then show ?thesis by simp
          qed
          let ?Q = "\<lambda>h u. outcnt_'' u = 0 \<and> out_erase u = out_erase (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>) \<and>
              fresh_'' u = fresh_'' t \<and> src_eof_'' u = src_eof_'' t \<and>
              (\<forall>p. \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<longrightarrow> heap_w8 u p = h p)"
          have FL: "flush_window' \<bullet> (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>) \<lbrace>\<lambda>r u. r = Result () \<and>
              inbuf_'' u = inbuf_'' t1 \<and> IS_VALID(8 word) u (inbuf_'' t1) \<and> ?Q h u\<rbrace>"
            if "\<forall>p. \<not> in_buf (inbuf_'' t1) 32768 p \<longrightarrow> h p = heap_w8 t1 p" "length cs \<le> q" "(0::int) = 0" for h
            apply (rule runs_to_weaken[OF flush_window'_correct[OF raw2[OF that(1)] mem2]])
            using vinb by (auto simp: t1_def dest: out_erase_sel out_erase_valid)
          show ?thesis
            apply (fold t1_def)
            apply (rule runs_to_weaken[OF fill_inbuf'_flush[OF sok'[folded t1_def] sp'[folded t1_def] FL, where e = 0]])
              apply assumption+
            using q apply (simp split: if_split_asm)
            apply (elim exE conjE)
            subgoal premises w for ta h u
            proof -
              have hfr: "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> h p = heap_w8 t p"
                using w by (simp add: t1_def)
              have er: "out_erase u = out_erase (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
                and uo: "outcnt_'' u = 0" and uf: "fresh_'' u = fresh_'' t" and ue: "src_eof_'' u = src_eof_'' t"
                and uh: "\<forall>p. \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<longrightarrow> heap_w8 u p = h p"
                and ta: "ta = u\<lparr>src_eof_'' := 1, heap_w8 := (heap_w8 u)(inbuf_'' t := 0), insize_'' := 1, inptr_'' := 1\<rparr>"
                using w by (simp_all add: t1_def)
              note sel = out_erase_sel[OF er]
              define x where "x = u\<lparr>insize_'' := insize_'' t\<rparr>"
              have inb0: "in_buf (inbuf_'' t) 32768 (inbuf_'' t)"
                unfolding in_buf_def by (rule exI[of _ 0]) simp
              have mem_t: "\<forall>j<unat (dst_cap_'' t). \<not> in_buf (inbuf_'' t) 32768 (dst_'' t +\<^sub>p int j) \<and>
                  \<not> in_buf (src_'' t) (unat (src_len_'' t)) (dst_'' t +\<^sub>p int j)"
                and mem_w: "\<forall>j<32768. \<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j) \<and>
                  \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int j)"
                using memt by (simp_all add: mem_ok_def)
              have hx: "heap_w8 x p = heap_w8 t p"
                if "\<not> in_buf (inbuf_'' t) 32768 p" "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p" for p
                using uh hfr that by (simp add: x_def)
              have nsrc_dst: "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (src_'' t +\<^sub>p int k)"
                if "k < unat (src_len_'' t)" for k
              proof
                assume "in_buf (dst_'' t) (unat (dst_cap_'' t)) (src_'' t +\<^sub>p int k)"
                then obtain j where j: "j < unat (dst_cap_'' t)" "src_'' t +\<^sub>p int k = dst_'' t +\<^sub>p int j"
                  unfolding in_buf_def by blast
                have "dst_'' t +\<^sub>p int j \<noteq> src_'' t +\<^sub>p int k"
                  using mem_t j(1) that unfolding in_buf_def by blast
                then show False
                  using j(2) by simp
              qed
              have nsrc_inb: "\<not> in_buf (inbuf_'' t) 32768 (src_'' t +\<^sub>p int k)"
                if "k < length cs" for k
                using sok that by (simp add: src_ok_def)
              have spu: "src_pos_'' u = src_pos_'' t"
                using arg_cong[OF er, of src_pos_''] by (simp add: out_erase_def t1_def)
              have sokx: "src_ok cs x"
                using sok nsrc_dst nsrc_inb hx sel spu
                unfolding src_ok_def bytes_at_def valid_buf_def
                by (auto simp: x_def t1_def out_erase_valid[OF er])
              have eox: "eof_ok cs q x"
                using eoq ue by (simp add: x_def t1_def eof_ok_def)
              have flx: "filled cs q x ta"
                unfolding filled_def
                apply (rule exI[of _ "(heap_w8 u)(inbuf_'' t := 0)"], rule exI[of _ 1], rule exI[of _ "src_pos_'' u"])
                using q sp' sel spu ta inb0 by (auto simp: x_def t1_def eof_upd_def pbyte8_def)
              have hwin: "heap_w8 ta (window_'' t +\<^sub>p int j) = heap_w8 t (window_'' t +\<^sub>p int j)" if "j < 32768" for j
              proof -
                have n1: "\<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j)"
                  and n2: "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int j)"
                  using mem_w that by simp_all
                have ne: "window_'' t +\<^sub>p int j \<noteq> inbuf_'' t"
                proof
                  assume "window_'' t +\<^sub>p int j = inbuf_'' t"
                  with n1 inb0 show False
                    by simp
                qed
                show ?thesis
                  using hx[OF n1 n2] ne ta by (simp add: x_def)
              qed
              have dff: "dec_framef t ta"
              proof -
                have c: "dec_erase (oerase y) = (dec_erase (out_erase y))\<lparr>fresh_'' := fresh_'' y\<rparr>" for y
                  by (cases y) (simp add: dec_erase_def oerase_def out_erase_def)
                have c1: "dec_erase (out_erase (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)) = dec_erase (out_erase t)"
                  by (cases t) (simp add: t1_def dec_erase_def out_erase_def)
                have c2: "dec_erase (oerase ta) = dec_erase (oerase u)"
                  unfolding ta by (cases u) (simp add: dec_erase_def oerase_def)
                have "dec_erase (oerase u) = dec_erase (oerase t)"
                  unfolding c er c1 uf by (rule refl)
                then have e: "dec_erase (oerase ta) = dec_erase (oerase t)"
                  by (simp only: c2)
                have hp: "heap_w8 ta p = heap_w8 t p"
                  if "\<not> in_buf (inbuf_'' t) 32768 p" "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p" for p
                proof -
                  have "p \<noteq> inbuf_'' t"
                    using that(1) inb0 by blast
                  then show ?thesis
                    using hx[OF that] ta by (simp add: x_def)
                qed
                show ?thesis
                  unfolding dec_framef_def using e hp ta by simp
              qed
              have rawa: "out_raw obs os (ta\<lparr>outcnt_'' := w\<rparr>)"
                using rawt hwin sel ta unfolding out_raw_def out_hist_def Let_def by (simp add: t1_def)
              have mema: "mem_ok ta"
                using mem_ok_framef[OF memt dff] .
              have G: "la (max L (unat n - 1)) (k + 8) ta" "inb_ok cs (Suc q) ta" "src_ok cs ta"
                  "dec_framef s ta" "src_eof_'' ta \<noteq> 0" "outcnt_'' ta = 0"
                using laF[OF flx] src_ok_filled[OF sokx flx] inb_ok_filled[OF flx eox]
                  dec_framef_trans[OF ff dff] ta uo by simp_all
              show ?thesis
                apply runs_to_vcg
                using k15 bk8 kM nb md' q' G rawa mema by (auto simp: dec_oklr_def kn_def)
            qed
            done
        qed
      qed
      done
  qed
  done


text \<open>The variant in \<open>inflate_codes\<close>, with a guard on the shift distance.\<close>

theorem NEEDBITS_loopg:
  assumes ok: "dec_oklr cs i b k s" and la0: "la L k s" and n: "n \<le> 16"
    and raw: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s"
  shows "whileLoop (\<lambda>(b, k) s. k < n)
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
      (b, k) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_oklr cs i b' k' t \<and> la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and>
       dec_framef s t \<and> out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and>
       (src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)) \<and>
       (outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)\<rbrace>"
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>(b, k) t. dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and>
       dec_framef s t \<and> out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and>
       (src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)) \<and>
       (outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)"
        and R = "measure (\<lambda>((b, k), t). 32 - unat k)"])
  subgoal by simp
  subgoal using ok la_mono[OF la0, of "max L (unat n - 1)"] raw mem by simp
  subgoal by (auto simp: not_less)
  apply (simp only: split_paired_all prod.case)
  subgoal for b k t
  proof -
    assume lt: "k < n" and okfr: "dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and>
       dec_framef s t \<and> out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and>
       (src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)) \<and>
       (outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)"
    then have ok: "dec_oklr cs i b k t" and lk: "la (max L (unat n - 1)) k t" and ff: "dec_framef s t"
      and rawt: "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" and memt: "mem_ok t"
      and sg: "src_eof_'' t = 0 \<Longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
      and hg: "(outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0 \<longrightarrow> outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0)"
      by simp_all
    define kn where "kn = unat k"
    define q where "q = (i + kn) div 8"
    have k15: "kn \<le> 15"
      using lt n by (simp add: kn_def word_less_nat_alt word_le_nat_alt)
    have bk8: "unat (k + 8) = kn + 8"
    proof -
      have "unat (k + 8) = unat k + unat (8 :: 32 word)"
        using k15 by (intro unat_add_lem[THEN iffD1]) (simp add: kn_def)
      then show ?thesis by (simp add: kn_def)
    qed
    have sok: "src_ok cs t" and md: "(i + kn) mod 8 = 0"
      and bo: "buf_ok cs i kn (unat b)" and ib: "inb_ok cs q t"
      using ok by (simp_all add: dec_oklr_def kn_def q_def)
    have kM: "kn + 8 \<le> 8 + max L (unat n - 1)"
      using lt by (simp add: kn_def word_less_nat_alt)
    have laF: "la (max L (unat n - 1)) (k + 8) ta" if "filled cs q0 t0 ta" for q0 t0 ta
      using la_filled[OF that, of "k + 8"] bk8 kM by (simp add: kn_def)
    have nb: "buf_ok cs i (kn + 8) (unat (b || (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs q) << kn)))"
      using buf_ok_or[OF bo md k15] by (simp add: q_def)
    have md': "(i + (kn + 8)) mod 8 = 0" and q': "(i + (kn + 8)) div 8 = Suc q"
      using md by (simp_all add: q_def) presburger+
    have finb: "inbuf_'' t = inbuf_'' s"
      by (rule dec_framef_sel(1)[OF ff[unfolded dec_framef_def, THEN conjunct1]])
    have v: "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p uint (inptr_'' t))" if T: "inptr_'' t < insize_'' t"
    proof -
      have "unat (inptr_'' t) < 32768"
        using ib T by (simp add: inb_ok_def word_less_nat_alt)
      moreover have "\<forall>j<32768. IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int j)"
        using sok by (simp add: src_ok_def valid_buf_def)
      ultimately have "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int (unat (inptr_'' t)))"
        by blast
      then show ?thesis by simp
    qed
    have sok': "src_ok cs (t\<lparr>outcnt_'' := w\<rparr>)"
      using sok by simp
    have eoq: "eof_ok cs q (t\<lparr>outcnt_'' := w\<rparr>)"
      using ib by (simp add: inb_ok_def eof_ok_def)
    show ?thesis
      apply runs_to_vcg
      subgoal using k15 by (simp add: kn_def word_less_nat_alt)
      subgoal by (rule v)
      subgoal premises p
        unfolding dec_oklr_def
        using sok k15 bk8 nb md' q' inb_ok_take[OF ib p] by (simp add: kn_def)
      subgoal premises p
      proof -
        have "unat (inptr_'' t) < 32768"
          using ib p by (simp add: inb_ok_def word_less_nat_alt)
        moreover have "unat (k + 8) = unat k + 8"
          using bk8 by (simp add: kn_def)
        ultimately show ?thesis
          using la_read[OF lk] by simp
      qed
      subgoal using ff by (simp add: dec_framef_def dec_erase_def oerase_def)
      subgoal using rawt by (simp add: out_raw_def out_hist_def Let_def)
      subgoal using memt by (simp add: mem_ok_def valid_buf_def)
      subgoal using sg by (simp add: dec_framel_def dec_erase_def)
      subgoal using bk8 k15 sg by (simp add: kn_def)
      subgoal using hg by simp
      subgoal using hg by simp
      subgoal using bk8 k15 by (simp add: kn_def)
      subgoal premises p
      proof -
        have sp': "unat (src_pos_'' (t\<lparr>outcnt_'' := w\<rparr>)) = min (length cs) q"
          using inb_ok_empty[OF ib p] by simp
        show ?thesis
        proof (cases "q < length cs")
          case qlt: True
          have e0: "src_eof_'' t = 0"
            using ib qlt by (auto simp: inb_ok_def eof_ok_def)
          have fr: "dec_framel s t" and oc: "outcnt_'' s = w \<longrightarrow> outcnt_'' t = w"
            using sg[OF e0] by simp_all
          show ?thesis
            apply (rule runs_to_weaken[OF fill_inbuf'_correct[OF sok' sp' disjI2[OF qlt]]])
            apply clarsimp
            subgoal premises w for ta
            proof -
              have fl: "filled cs q (t\<lparr>outcnt_'' := w\<rparr>) ta"
                using w by simp
              have mo: "src_eof_'' t \<noteq> 0 \<longrightarrow> src_eof_'' ta \<noteq> 0"
                using filled_mono[OF fl] by simp
              have d1: "dec_framel s ta"
                using dec_framel_filled[OF fr dec_erase_filled(1)[OF fl] _ mo] dec_erase_filled(2)[OF fl] by simp
              have d2: "dec_framel t ta"
                using dec_framel_filled[OF dec_framel_refl[of t] dec_erase_filled(1)[OF fl] _ mo]
                  dec_erase_filled(2)[OF fl] by simp
              have F: "la (max L (unat n - 1)) (k + 8) ta" "inb_ok cs (Suc q) ta" "src_ok cs ta"
                  "outcnt_'' ta = w" "dec_framef s ta" "out_raw obs os (ta\<lparr>outcnt_'' := w\<rparr>)" "mem_ok ta"
                  "bb_'' ta = bb_'' t" "bk_'' ta = bk_'' t"
                using laF[OF fl] inb_ok_filled[OF fl eoq] src_ok_filled[OF sok' fl] filled_outcnt[OF fl]
                  dec_framef_trans[OF ff dec_framel_framef[OF d2]] out_raw_framel[OF rawt memt d2]
                  mem_ok_framef[OF memt dec_framel_framef[OF d2]] dec_erase_filled(4,5)[OF fl]
                by simp_all
              show ?thesis
                apply runs_to_vcg
                subgoal using k15 by (simp add: kn_def word_less_nat_alt)
                using k15 bk8 kM nb md' q' F d1 by (auto simp: dec_oklr_def kn_def)
            qed
            done
        next
          case qge: False
          then have q: "length cs \<le> q"
            by simp
          define t1 where "t1 = t\<lparr>outcnt_'' := w\<rparr>"
          have raw2: "out_raw obs os (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
            if "\<forall>p. \<not> in_buf (inbuf_'' t1) 32768 p \<longrightarrow> h p = heap_w8 t1 p" for h
          proof -
            have "dec_framel t1 (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
              using that by (simp add: dec_framel_def dec_erase_def)
            moreover have "out_raw obs os (t1\<lparr>outcnt_'' := w\<rparr>)"
              using rawt by (simp add: t1_def)
            moreover have "mem_ok t1"
              using memt by (simp add: t1_def mem_ok_def valid_buf_def)
            ultimately have r: "out_raw obs os ((t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)\<lparr>outcnt_'' := w\<rparr>)"
              using out_raw_framel by blast
            have eq: "(t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)\<lparr>outcnt_'' := w\<rparr> = t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>"
              by (cases t) (simp add: t1_def)
            show ?thesis
              using r unfolding eq .
          qed
          have mem2: "mem_ok (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)" for h
            using memt by (simp add: t1_def mem_ok_def valid_buf_def)
          have vinb: "IS_VALID(8 word) t (inbuf_'' t)"
          proof -
            have "\<forall>j<32768. IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int j)"
              using sok by (simp add: src_ok_def valid_buf_def)
            then have "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p int 0)"
              by (rule allE[of _ 0]) simp
            then show ?thesis by simp
          qed
          let ?Q = "\<lambda>h u. outcnt_'' u = 0 \<and> out_erase u = out_erase (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>) \<and>
              fresh_'' u = fresh_'' t \<and> src_eof_'' u = src_eof_'' t \<and>
              (\<forall>p. \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<longrightarrow> heap_w8 u p = h p)"
          have FL: "flush_window' \<bullet> (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>) \<lbrace>\<lambda>r u. r = Result () \<and>
              inbuf_'' u = inbuf_'' t1 \<and> IS_VALID(8 word) u (inbuf_'' t1) \<and> ?Q h u\<rbrace>"
            if "\<forall>p. \<not> in_buf (inbuf_'' t1) 32768 p \<longrightarrow> h p = heap_w8 t1 p" "length cs \<le> q" "(0::int) = 0" for h
            apply (rule runs_to_weaken[OF flush_window'_correct[OF raw2[OF that(1)] mem2]])
            using vinb by (auto simp: t1_def dest: out_erase_sel out_erase_valid)
          show ?thesis
            apply (fold t1_def)
            apply (rule runs_to_weaken[OF fill_inbuf'_flush[OF sok'[folded t1_def] sp'[folded t1_def] FL, where e = 0]])
              apply assumption+
            using q apply (simp split: if_split_asm)
            apply (elim exE conjE)
            subgoal premises w for ta h u
            proof -
              have hfr: "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> h p = heap_w8 t p"
                using w by (simp add: t1_def)
              have er: "out_erase u = out_erase (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
                and uo: "outcnt_'' u = 0" and uf: "fresh_'' u = fresh_'' t" and ue: "src_eof_'' u = src_eof_'' t"
                and uh: "\<forall>p. \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<longrightarrow> heap_w8 u p = h p"
                and ta: "ta = u\<lparr>src_eof_'' := 1, heap_w8 := (heap_w8 u)(inbuf_'' t := 0), insize_'' := 1, inptr_'' := 1\<rparr>"
                using w by (simp_all add: t1_def)
              note sel = out_erase_sel[OF er]
              define x where "x = u\<lparr>insize_'' := insize_'' t\<rparr>"
              have inb0: "in_buf (inbuf_'' t) 32768 (inbuf_'' t)"
                unfolding in_buf_def by (rule exI[of _ 0]) simp
              have mem_t: "\<forall>j<unat (dst_cap_'' t). \<not> in_buf (inbuf_'' t) 32768 (dst_'' t +\<^sub>p int j) \<and>
                  \<not> in_buf (src_'' t) (unat (src_len_'' t)) (dst_'' t +\<^sub>p int j)"
                and mem_w: "\<forall>j<32768. \<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j) \<and>
                  \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int j)"
                using memt by (simp_all add: mem_ok_def)
              have hx: "heap_w8 x p = heap_w8 t p"
                if "\<not> in_buf (inbuf_'' t) 32768 p" "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p" for p
                using uh hfr that by (simp add: x_def)
              have nsrc_dst: "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (src_'' t +\<^sub>p int k)"
                if "k < unat (src_len_'' t)" for k
              proof
                assume "in_buf (dst_'' t) (unat (dst_cap_'' t)) (src_'' t +\<^sub>p int k)"
                then obtain j where j: "j < unat (dst_cap_'' t)" "src_'' t +\<^sub>p int k = dst_'' t +\<^sub>p int j"
                  unfolding in_buf_def by blast
                have "dst_'' t +\<^sub>p int j \<noteq> src_'' t +\<^sub>p int k"
                  using mem_t j(1) that unfolding in_buf_def by blast
                then show False
                  using j(2) by simp
              qed
              have nsrc_inb: "\<not> in_buf (inbuf_'' t) 32768 (src_'' t +\<^sub>p int k)"
                if "k < length cs" for k
                using sok that by (simp add: src_ok_def)
              have spu: "src_pos_'' u = src_pos_'' t"
                using arg_cong[OF er, of src_pos_''] by (simp add: out_erase_def t1_def)
              have sokx: "src_ok cs x"
                using sok nsrc_dst nsrc_inb hx sel spu
                unfolding src_ok_def bytes_at_def valid_buf_def
                by (auto simp: x_def t1_def out_erase_valid[OF er])
              have eox: "eof_ok cs q x"
                using eoq ue by (simp add: x_def t1_def eof_ok_def)
              have flx: "filled cs q x ta"
                unfolding filled_def
                apply (rule exI[of _ "(heap_w8 u)(inbuf_'' t := 0)"], rule exI[of _ 1], rule exI[of _ "src_pos_'' u"])
                using q sp' sel spu ta inb0 by (auto simp: x_def t1_def eof_upd_def pbyte8_def)
              have hwin: "heap_w8 ta (window_'' t +\<^sub>p int j) = heap_w8 t (window_'' t +\<^sub>p int j)" if "j < 32768" for j
              proof -
                have n1: "\<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j)"
                  and n2: "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int j)"
                  using mem_w that by simp_all
                have ne: "window_'' t +\<^sub>p int j \<noteq> inbuf_'' t"
                proof
                  assume "window_'' t +\<^sub>p int j = inbuf_'' t"
                  with n1 inb0 show False
                    by simp
                qed
                show ?thesis
                  using hx[OF n1 n2] ne ta by (simp add: x_def)
              qed
              have dff: "dec_framef t ta"
              proof -
                have c: "dec_erase (oerase y) = (dec_erase (out_erase y))\<lparr>fresh_'' := fresh_'' y\<rparr>" for y
                  by (cases y) (simp add: dec_erase_def oerase_def out_erase_def)
                have c1: "dec_erase (out_erase (t1\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)) = dec_erase (out_erase t)"
                  by (cases t) (simp add: t1_def dec_erase_def out_erase_def)
                have c2: "dec_erase (oerase ta) = dec_erase (oerase u)"
                  unfolding ta by (cases u) (simp add: dec_erase_def oerase_def)
                have "dec_erase (oerase u) = dec_erase (oerase t)"
                  unfolding c er c1 uf by (rule refl)
                then have e: "dec_erase (oerase ta) = dec_erase (oerase t)"
                  by (simp only: c2)
                have hp: "heap_w8 ta p = heap_w8 t p"
                  if "\<not> in_buf (inbuf_'' t) 32768 p" "\<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p" for p
                proof -
                  have "p \<noteq> inbuf_'' t"
                    using that(1) inb0 by blast
                  then show ?thesis
                    using hx[OF that] ta by (simp add: x_def)
                qed
                show ?thesis
                  unfolding dec_framef_def using e hp ta by simp
              qed
              have rawa: "out_raw obs os (ta\<lparr>outcnt_'' := w\<rparr>)"
                using rawt hwin sel ta unfolding out_raw_def out_hist_def Let_def by (simp add: t1_def)
              have mema: "mem_ok ta"
                using mem_ok_framef[OF memt dff] .
              have G: "la (max L (unat n - 1)) (k + 8) ta" "inb_ok cs (Suc q) ta" "src_ok cs ta"
                  "dec_framef s ta" "src_eof_'' ta \<noteq> 0" "outcnt_'' ta = 0"
                using laF[OF flx] src_ok_filled[OF sokx flx] inb_ok_filled[OF flx eox]
                  dec_framef_trans[OF ff dff] ta uo by simp_all
              show ?thesis
                apply runs_to_vcg
                subgoal using k15 by (simp add: kn_def word_less_nat_alt)
                using k15 bk8 kM nb md' q' G rawa mema by (auto simp: dec_oklr_def kn_def)
            qed
            done
        qed
      qed
      done
  qed
  done

end

end
