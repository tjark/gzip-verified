theory Unzip_Needbits
  imports Unzip_Input
begin

section \<open>The decoder's input state and \<open>needbits\<close>\<close>

text \<open>
  \<open>dec_ok cs i s\<close>: the decoder has consumed the first \<open>i\<close> bits of \<open>cs\<close> (padded with zeros);
  \<open>bb\<close> holds the next \<open>bk\<close> bits; the unread bytes \<open>inbuf[inptr..insize)\<close> are the next
  bytes of the stream, and \<open>src_pos\<close> counts the bytes taken from \<open>src\<close>.
\<close>

text \<open>
  \<open>inb_ok cs q s\<close>: the unread input buffer holds the stream bytes from \<open>q\<close> on, and the bytes
  already read from it, \<open>inbuf[0..inptr)\<close>, are the stream bytes just before \<open>q\<close> (\<open>inb_hist\<close>).
  The history is what makes Gzip's rewind \<open>while (bk >= 8) inptr--\<close> after the last block
  correct.
\<close>

definition inb_hist :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "inb_hist cs q s \<longleftrightarrow> unat (inptr_'' s) \<le> q \<and>
     (\<forall>j<unat (inptr_'' s). heap_w8 s (inbuf_'' s +\<^sub>p int j) = pbyte8 cs (q - unat (inptr_'' s) + j))"

text \<open>\<open>src_eof\<close> is set exactly when the input has been read past its end (T18).\<close>

definition eof_ok :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "eof_ok cs q s \<longleftrightarrow> (src_eof_'' s \<noteq> 0 \<longleftrightarrow> length cs < q)"

lemma eof_ok_in: "eof_ok cs q s \<Longrightarrow> src_eof_'' s = 0 \<Longrightarrow> q \<le> length cs"
  by (auto simp: eof_ok_def)

lemma eof_ok_zero: "eof_ok cs q s \<Longrightarrow> q \<le> length cs \<Longrightarrow> src_eof_'' s = 0"
  by (auto simp: eof_ok_def)

definition inb_ok :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "inb_ok cs q s \<longleftrightarrow> unat (inptr_'' s) \<le> unat (insize_'' s) \<and> unat (insize_'' s) \<le> 32768 \<and>
     (let m = unat (insize_'' s) - unat (inptr_'' s) in
       (\<forall>j<m. heap_w8 s (inbuf_'' s +\<^sub>p int (unat (inptr_'' s) + j)) = pbyte8 cs (q + j)) \<and>
       unat (src_pos_'' s) = min (length cs) (q + m) \<and> (length cs < q + m \<longrightarrow> m = 0)) \<and>
     inb_hist cs q s \<and> eof_ok cs q s"

text \<open>\<open>inb_ok\<close> only depends on the input counters and the input buffer.\<close>

lemma inb_ok_cong:
  assumes ok: "inb_ok cs q s" and e: "inbuf_'' t = inbuf_'' s" "inptr_'' t = inptr_'' s"
    "insize_'' t = insize_'' s" "src_pos_'' t = src_pos_'' s" "src_eof_'' t = src_eof_'' s"
    and h: "\<forall>j<32768. heap_w8 t (inbuf_'' s +\<^sub>p int j) = heap_w8 s (inbuf_'' s +\<^sub>p int j)"
  shows "inb_ok cs q t"
proof -
  have le: "unat (inptr_'' s) \<le> unat (insize_'' s)" "unat (insize_'' s) \<le> 32768"
    using ok by (simp_all add: inb_ok_def)
  have h1: "heap_w8 t (inbuf_'' s +\<^sub>p int (unat (inptr_'' s) + j)) = heap_w8 s (inbuf_'' s +\<^sub>p int (unat (inptr_'' s) + j))"
    if "j < unat (insize_'' s) - unat (inptr_'' s)" for j
    using h[rule_format, of "unat (inptr_'' s) + j"] that le by simp
  have h2: "heap_w8 t (inbuf_'' s +\<^sub>p int j) = heap_w8 s (inbuf_'' s +\<^sub>p int j)"
    if "j < unat (inptr_'' s)" for j
    using h[rule_format, of j] that le by simp
  show ?thesis
    using ok le h1 h2 unfolding inb_ok_def inb_hist_def eof_ok_def Let_def e by simp
qed

text \<open>
  \<open>la L k s\<close>: the bit buffer of \<open>k\<close> bits holds at most \<open>L\<close> bits beyond the bytes that are
  still in the input buffer before \<open>inptr\<close> (the lookahead). Between codes it is at most 7,
  so that the whole bytes in the bit buffer can be given back by \<open>inptr--\<close>. \<open>NEEDBITS(n)\<close>
  raises it to at most \<open>n - 1\<close> (a refill happens with fewer than \<open>n\<close> bits and sets
  \<open>inptr\<close> to 1), and \<open>DUMPBITS(d)\<close> lowers it by \<open>d\<close>.
\<close>

definition la :: "nat \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "la L k s \<longleftrightarrow> unat k \<le> 8 * unat (inptr_'' s) + L"

lemma la_mono: "la L k s \<Longrightarrow> L \<le> L' \<Longrightarrow> la L' k s"
  by (simp add: la_def)

lemma la_dump:
  assumes "la L k s" "n \<le> k"
  shows "la (L - unat n) (k - n) s"
proof -
  have "unat (k - n) = unat k - unat n"
    using assms(2) by (simp add: unat_sub)
  then show ?thesis
    using assms(1) by (simp add: la_def)
qed

lemma la_read:
  assumes "la L k s" "unat (k + 8) = unat k + 8" "unat (inptr_'' s) < 32768"
  shows "la L (k + 8) (inptr_''_update (\<lambda>a. a + 1) s)"
proof -
  have "unat (inptr_'' s + 1) = unat (inptr_'' s) + unat (1 :: 32 word)"
    using assms(3) by (intro unat_add_lem[THEN iffD1]) simp
  then show ?thesis
    using assms(1,2) by (simp add: la_def)
qed

definition dec_ok :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_ok cs i s \<longleftrightarrow> src_ok cs s \<and> unat (bk_'' s) \<le> 24 \<and> (i + unat (bk_'' s)) mod 8 = 0 \<and>
     buf_ok cs i (unat (bk_'' s)) (unat (bb_'' s)) \<and> inb_ok cs ((i + unat (bk_'' s)) div 8) s \<and>
     la 7 (bk_'' s) s"

text \<open>Reading input changes only the bit buffer, the input buffer and its counters.\<close>

definition dec_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "dec_erase s = s\<lparr>heap_w8 := (\<lambda>_. 0), bb_'' := 0, bk_'' := 0, inptr_'' := 0, insize_'' := 0,
                    src_pos_'' := 0, src_eof_'' := 0\<rparr>"

definition dec_frame :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_frame s t \<longleftrightarrow> dec_erase t = dec_erase s \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> heap_w8 t p = heap_w8 s p)"

lemma dec_frame_refl [simp]: "dec_frame s s"
  by (simp add: dec_frame_def)

lemma dec_frame_inbuf:
  assumes "dec_frame s t"
  shows "inbuf_'' t = inbuf_'' s"
proof -
  from assms have "inbuf_'' (dec_erase t) = inbuf_'' (dec_erase s)"
    by (simp add: dec_frame_def)
  then show ?thesis
    by (simp add: dec_erase_def)
qed

lemma pbyte_pbyte8: "pbyte cs q = unat (pbyte8 cs q)"
  by (simp add: pbyte_def pbyte8_def)

lemma unat_or_shift8:
  fixes x :: ulg and c :: "8 word"
  assumes x: "unat x < 2 ^ k" and k: "k \<le> 24"
  shows "unat (x || (UCAST(8 \<rightarrow> addr_bitsize) c << k)) = unat x + unat c * 2 ^ k"
proof -
  let ?y = "UCAST(8 \<rightarrow> addr_bitsize) c << k"
  have tb: "take_bit k (unat x) = unat x"
    using x by (simp add: take_bit_nat_eq_self_iff)
  have bx: "\<not> bit x m" if "k \<le> m" for m
  proof
    assume "bit x m"
    then have "bit (unat x) m"
      by (simp add: bit_unsigned_iff bit_imp_possible_bit)
    then have "bit (take_bit k (unat x)) m"
      by (simp add: tb)
    with that show False
      by (simp add: bit_take_bit_iff)
  qed
  have "x + ?y = x || ?y"
    by (rule disjunctive_add) (use bx in \<open>auto simp: bit_shiftl_iff\<close>)
  moreover have uy: "unat ?y = unat c * 2 ^ k"
  proof -
    have c: "unat c < 256"
      using unat_lt2p[of c] by simp
    have p: "(2::nat) ^ k \<le> 2 ^ 24"
      using k by (rule power_increasing) simp
    have "unat (UCAST(8 \<rightarrow> addr_bitsize) c) = unat c"
      by (simp add: unat_ucast_up_simp)
    moreover have "unat (2 ^ k :: ulg) = 2 ^ k"
      using k by (simp add: unat_p2)
    moreover have "2 ^ k * unat c < 2 ^ LENGTH(addr_bitsize)"
    proof -
      have "2 ^ k * unat c \<le> 2 ^ 24 * unat c"
        using p by (rule mult_le_mono1)
      also have "\<dots> < 2 ^ 24 * 256"
        using c by simp
      finally show ?thesis using ulg_2p32 by simp
    qed
    ultimately show ?thesis
      by (simp add: shiftl_t2n unat_mult_lem[THEN iffD1] mult.commute)
  qed
  moreover have "unat (x + ?y) = unat x + unat ?y"
  proof (rule unat_add_lem[THEN iffD1])
    have c: "unat c \<le> 255"
      using unat_lt2p[of c] by simp
    have "unat x + unat c * 2 ^ k < 2 ^ k + 255 * 2 ^ k"
      using x c by (meson add_less_le_mono mult_le_mono1)
    also have "\<dots> = 256 * 2 ^ k" by simp
    also have "\<dots> \<le> 256 * 2 ^ 24"
      using power_increasing[OF k, of "2::nat"] by simp
    finally show "unat x + unat ?y < 2 ^ LENGTH(addr_bitsize)"
      using uy ulg_2p32 by simp
  qed
  ultimately show ?thesis
    using uy by simp
qed

lemma scast_word_of_int_uint [simp]:
  "SCAST(32 signed \<rightarrow> 8) (word_of_int (uint (b :: 8 word))) = b"
  by (rule word_eqI) (auto simp: bit_simps)

text \<open>Adding a byte to the bit buffer.\<close>

lemma buf_ok_or:
  assumes "buf_ok cs i k (unat bb)" "(i + k) mod 8 = 0" "k \<le> 15"
  shows "buf_ok cs i (k + 8) (unat (bb || (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs ((i + k) div 8)) << k)))"
proof -
  have "unat bb < 2 ^ k"
    using assms(1) pbits_less by (simp add: buf_ok_def)
  then have "unat (bb || (UCAST(8 \<rightarrow> addr_bitsize) (pbyte8 cs ((i + k) div 8)) << k)) =
             unat bb + pbyte cs ((i + k) div 8) * 2 ^ k"
    using assms(3) by (simp add: unat_or_shift8 pbyte_pbyte8)
  then show ?thesis
    using buf_ok_needbyte[OF assms(1,2)] by simp
qed

text \<open>Taking a byte from a non-empty input buffer.\<close>

lemma inb_ok_take:
  assumes "inb_ok cs q t" "inptr_'' t < insize_'' t"
  shows "heap_w8 t (inbuf_'' t +\<^sub>p uint (inptr_'' t)) = pbyte8 cs q"
    "inb_ok cs (Suc q) (inptr_''_update (\<lambda>a. a + 1) t)"
proof -
  let ?m = "unat (insize_'' t) - unat (inptr_'' t)"
  have lt: "unat (inptr_'' t) < unat (insize_'' t)"
    using assms(2) by (simp add: word_less_nat_alt)
  have le: "unat (insize_'' t) \<le> 32768"
    using assms(1) by (simp add: inb_ok_def)
  have hv: "\<forall>j<?m. heap_w8 t (inbuf_'' t +\<^sub>p int (unat (inptr_'' t) + j)) = pbyte8 cs (q + j)"
    and sp: "unat (src_pos_'' t) = min (length cs) (q + ?m)"
    and pad: "length cs < q + ?m \<longrightarrow> ?m = 0"
    using assms(1) by (simp_all add: inb_ok_def Let_def)
  have m0: "0 < ?m"
    using lt by simp
  from hv[rule_format, OF m0] show "heap_w8 t (inbuf_'' t +\<^sub>p uint (inptr_'' t)) = pbyte8 cs q"
    by simp
  have i1: "unat (inptr_'' t + 1) = unat (inptr_'' t) + 1"
  proof -
    have "unat (inptr_'' t + 1) = unat (inptr_'' t) + unat (1 :: 32 word)"
      using lt le by (intro unat_add_lem[THEN iffD1]) simp
    then show ?thesis by simp
  qed
  have hi: "inb_hist cs q t"
    using assms(1) by (simp add: inb_ok_def)
  have eo0: "eof_ok cs q t"
    using assms(1) by (simp add: inb_ok_def)
  have "Suc q \<le> length cs"
    using pad m0 by linarith
  then have eo: "eof_ok cs (Suc q) (inptr_''_update (\<lambda>a. a + 1) t)"
    using eo0 by (auto simp: eof_ok_def)
  have hist: "inb_hist cs (Suc q) (inptr_''_update (\<lambda>a. a + 1) t)"
    unfolding inb_hist_def eof_ok_def
  proof (intro conjI allI impI)
    show "unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t)) \<le> Suc q"
      using hi i1 by (simp add: inb_hist_def eof_ok_def)
  next
    fix j assume j: "j < unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t))"
    have iq: "unat (inptr_'' t) \<le> q"
      using hi by (simp add: inb_hist_def eof_ok_def)
    show "heap_w8 (inptr_''_update (\<lambda>a. a + 1) t) (inbuf_'' (inptr_''_update (\<lambda>a. a + 1) t) +\<^sub>p int j) =
        pbyte8 cs (Suc q - unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t)) + j)"
    proof (cases "j < unat (inptr_'' t)")
      case True
      then show ?thesis
        using hi i1 iq by (simp add: inb_hist_def eof_ok_def)
    next
      case False
      then have "j = unat (inptr_'' t)"
        using j i1 by simp
      then show ?thesis
        using hv[rule_format, OF m0] i1 iq by simp
    qed
  qed
  show "inb_ok cs (Suc q) (inptr_''_update (\<lambda>a. a + 1) t)"
    unfolding inb_ok_def Let_def
  proof (intro conjI allI impI)
    show "unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t)) \<le> unat (insize_'' (inptr_''_update (\<lambda>a. a + 1) t))"
      using lt i1 by simp
    show "unat (insize_'' (inptr_''_update (\<lambda>a. a + 1) t)) \<le> 32768"
      using le by simp
  next
    fix j
    assume "j < unat (insize_'' (inptr_''_update (\<lambda>a. a + 1) t)) - unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t))"
    then have "Suc j < ?m"
      using i1 by simp
    then have "heap_w8 t (inbuf_'' t +\<^sub>p int (unat (inptr_'' t) + Suc j)) = pbyte8 cs (q + Suc j)"
      using hv by blast
    then show "heap_w8 (inptr_''_update (\<lambda>a. a + 1) t)
        (inbuf_'' (inptr_''_update (\<lambda>a. a + 1) t) +\<^sub>p int (unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t)) + j)) =
        pbyte8 cs (Suc q + j)"
      using i1 by simp
  next
    show "unat (src_pos_'' (inptr_''_update (\<lambda>a. a + 1) t)) = min (length cs)
        (Suc q + (unat (insize_'' (inptr_''_update (\<lambda>a. a + 1) t)) - unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t))))"
      using sp lt i1 by simp
  next
    assume "length cs < Suc q + (unat (insize_'' (inptr_''_update (\<lambda>a. a + 1) t)) - unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t)))"
    then show "unat (insize_'' (inptr_''_update (\<lambda>a. a + 1) t)) - unat (inptr_'' (inptr_''_update (\<lambda>a. a + 1) t)) = 0"
      using pad lt i1 by simp
  qed (rule hist, rule eo)
qed

text \<open>An empty input buffer is refilled by \<open>fill_inbuf\<close>.\<close>

lemma inb_ok_empty:
  assumes "inb_ok cs q t" "\<not> inptr_'' t < insize_'' t"
  shows "unat (src_pos_'' t) = min (length cs) q"
  using assms by (simp add: inb_ok_def Let_def word_less_nat_alt)

lemma inb_ok_filled:
  assumes "filled cs q t t1" and eo: "eof_ok cs q t"
  shows "inb_ok cs (Suc q) t1"
proof -
  obtain h n sp where t1: "t1 = t\<lparr>heap_w8 := h, insize_'' := n, inptr_'' := 1, src_pos_'' := sp,
      src_eof_'' := eof_upd cs q t\<rparr>"
    and n: "1 \<le> unat n" "unat n \<le> 32768"
    and hv: "\<forall>j<unat n. h (inbuf_'' t +\<^sub>p int j) = pbyte8 cs (q + j)"
    and sp: "unat sp = min (length cs) (q + unat n)"
    and pad: "length cs < q + unat n \<longrightarrow> unat n = 1"
    using assms by (auto simp: filled_def)
  have f: "heap_w8 t1 = h" "insize_'' t1 = n" "inptr_'' t1 = 1" "src_pos_'' t1 = sp"
    "src_eof_'' t1 = eof_upd cs q t" "inbuf_'' t1 = inbuf_'' t"
    unfolding t1 by simp_all
  show ?thesis
    unfolding inb_ok_def Let_def f
  proof (intro conjI allI impI)
    fix j
    assume "j < unat n - unat (1 :: 32 word)"
    then have "Suc j < unat n" by simp
    then have "h (inbuf_'' t +\<^sub>p int (Suc j)) = pbyte8 cs (q + Suc j)"
      using hv by blast
    then show "h (inbuf_'' t +\<^sub>p int (unat (1 :: 32 word) + j)) = pbyte8 cs (Suc q + j)"
      by simp
  next
    show "inb_hist cs (Suc q) t1"
      using hv[rule_format, of 0] n by (simp add: inb_hist_def eof_ok_def f)
  next
    show "eof_ok cs (Suc q) t1"
      using eo by (auto simp: eof_ok_def eof_upd_def f)
  qed (use n sp pad in auto)
qed

text \<open>The input state does not depend on the bit buffer.\<close>

lemma src_ok_upd [simp]:
  "src_ok cs (bb_''_update fb t) = src_ok cs t"
  "src_ok cs (bk_''_update f t) = src_ok cs t"
  "src_ok cs (inptr_''_update f t) = src_ok cs t"
  by (simp_all add: src_ok_def bytes_at_def valid_buf_def)

lemma inb_ok_upd [simp]:
  "inb_ok cs q (bb_''_update fb t) = inb_ok cs q t"
  "inb_ok cs q (bk_''_update f t) = inb_ok cs q t"
  by (simp_all add: inb_ok_def inb_hist_def eof_ok_def)

lemma src_ok_filled:
  assumes "src_ok cs t" "filled cs q t t1"
  shows "src_ok cs t1"
proof -
  obtain h n sp where t1: "t1 = t\<lparr>heap_w8 := h, insize_'' := n, inptr_'' := 1, src_pos_'' := sp, src_eof_'' := eof_upd cs q t\<rparr>"
    and fr: "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> h p = heap_w8 t p"
    and fe: "unat n < 32768 \<longrightarrow> unat sp = length cs" and n1: "1 \<le> unat n"
    using assms(2) by (auto simp: filled_def)
  have "unat (src_len_'' t) = length cs"
    using assms(1) by (simp add: src_ok_def)
  moreover have "n \<noteq> 0"
    using n1 by auto
  ultimately have "fill_end t1"
    using fe unfolding t1 fill_end_def by (simp add: word_unat_eq_iff)
  then show ?thesis
    using assms(1) fr unfolding t1 by (auto simp: src_ok_def bytes_at_def valid_buf_def fill_end_def)
qed

lemma dec_erase_upd [simp]:
  "dec_erase (bb_''_update fb x) = dec_erase x"
  "dec_erase (bk_''_update f x) = dec_erase x"
  by (simp_all add: dec_erase_def)

lemma dec_erase_filled:
  assumes "filled cs q t t1"
  shows "dec_erase t1 = dec_erase t"
    "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> heap_w8 t1 p = heap_w8 t p"
    "inbuf_'' t1 = inbuf_'' t" "bb_'' t1 = bb_'' t" "bk_'' t1 = bk_'' t"
  using assms by (auto simp: filled_def dec_erase_def)

subsection \<open>The decoder state in the local copies \<open>b\<close>, \<open>k\<close>, \<open>w\<close>\<close>

text \<open>
  The functions of inflate.c work on local copies \<open>b\<close>, \<open>k\<close>, \<open>w\<close> of \<open>bb\<close>, \<open>bk\<close>, \<open>wp\<close> (= \<open>outcnt\<close>)
  and write them back at the end.  \<open>dec_okl cs i b k s\<close> is \<open>dec_ok\<close> with the bit buffer in \<open>b\<close>, \<open>k\<close>.
  Inside such a function, \<open>outcnt\<close> is not meaningful (NEEDBITS sets it to \<open>w\<close> before
  \<open>fill_inbuf\<close>), so the frame ignores it.
\<close>

definition dec_oklr :: "byte list \<Rightarrow> nat \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_oklr cs i b k s \<longleftrightarrow> src_ok cs s \<and> unat k \<le> 24 \<and> (i + unat k) mod 8 = 0 \<and>
     buf_ok cs i (unat k) (unat b) \<and> inb_ok cs ((i + unat k) div 8) s"

text \<open>Between codes, the lookahead is at most 7.\<close>

definition dec_okl :: "byte list \<Rightarrow> nat \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_okl cs i b k s \<longleftrightarrow> dec_oklr cs i b k s \<and> la 7 k s"

lemma la_filled:
  assumes "filled cs q s t" "unat k \<le> 8 + L"
  shows "la L k t"
  using assms by (auto simp: filled_def la_def)

lemma dec_ok_dec_okl: "dec_ok cs i s \<longleftrightarrow> dec_okl cs i (bb_'' s) (bk_'' s) s"
  by (simp add: dec_ok_def dec_okl_def dec_oklr_def)

text \<open>Three bytes before the end of the input, \<open>src_eof\<close> is not set (T18).\<close>

lemma dec_oklr_eof0:
  assumes "dec_oklr cs i b k s" "i + 24 \<le> 8 * length cs"
  shows "src_eof_'' s = 0"
proof -
  have "inb_ok cs ((i + unat k) div 8) s" "unat k \<le> 24"
    using assms(1) by (simp_all add: dec_oklr_def)
  moreover have "(i + unat k) div 8 \<le> length cs"
    using assms(2) \<open>unat k \<le> 24\<close> by simp
  ultimately show ?thesis
    by (auto simp: inb_ok_def eof_ok_def)
qed

lemma dec_ok_eof0: "dec_ok cs i s \<Longrightarrow> i + 24 \<le> 8 * length cs \<Longrightarrow> src_eof_'' s = 0"
  by (rule dec_oklr_eof0[of cs i "bb_'' s" "bk_'' s"]) (simp_all add: dec_ok_def dec_oklr_def)

definition dec_framel :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_framel s t \<longleftrightarrow> dec_erase (t\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (s\<lparr>outcnt_'' := 0\<rparr>) \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> heap_w8 t p = heap_w8 s p)"

lemma dec_framel_refl [simp]: "dec_framel s s"
  by (simp add: dec_framel_def)

lemma dec_framel_inbuf:
  assumes "dec_framel s t"
  shows "inbuf_'' t = inbuf_'' s"
proof -
  from assms have "inbuf_'' (dec_erase (t\<lparr>outcnt_'' := 0\<rparr>)) = inbuf_'' (dec_erase (s\<lparr>outcnt_'' := 0\<rparr>))"
    by (simp add: dec_framel_def)
  then show ?thesis
    by (simp add: dec_erase_def)
qed

lemma dec_framel_trans:
  assumes "dec_framel s t" "dec_framel t u"
  shows "dec_framel s u"
proof -
  have "inbuf_'' t = inbuf_'' s"
    using assms(1) by (rule dec_framel_inbuf)
  then show ?thesis
    using assms by (auto simp: dec_framel_def)
qed

lemma dec_erase_outcnt: "dec_erase (x\<lparr>outcnt_'' := c\<rparr>) = (dec_erase x)\<lparr>outcnt_'' := c\<rparr>"
  by (simp add: dec_erase_def)

lemma dec_framel_filled:
  assumes "dec_framel s t" "dec_erase u = dec_erase (t\<lparr>outcnt_'' := w\<rparr>)"
    "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> heap_w8 u p = heap_w8 t p"
  shows "dec_framel s u"
proof -
  have "dec_erase (u\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (t\<lparr>outcnt_'' := 0\<rparr>)"
    using arg_cong[OF assms(2), of "\<lambda>r. r\<lparr>outcnt_'' := 0\<rparr>"] by (simp add: dec_erase_outcnt)
  moreover have "inbuf_'' t = inbuf_'' s"
    using assms(1) by (rule dec_framel_inbuf)
  ultimately show ?thesis
    using assms(1,3) by (auto simp: dec_framel_def)
qed

lemma src_ok_outcnt [simp]: "src_ok cs (outcnt_''_update f t) = src_ok cs t"
  by (simp add: src_ok_def bytes_at_def valid_buf_def)

lemma filled_outcnt: "filled cs q s t \<Longrightarrow> outcnt_'' t = outcnt_'' s"
  by (auto simp: filled_def)

lemma inb_ok_outcnt [simp]: "inb_ok cs q (outcnt_''_update f t) = inb_ok cs q t"
  by (simp add: inb_ok_def inb_hist_def eof_ok_def)

context gzip_all_global_addresses
begin

text \<open>The loop of \<open>NEEDBITS(n)\<close>, as AutoCorres2 produces it at every use.\<close>

theorem NEEDBITS_loop:
  assumes ok: "dec_oklr cs i b k s" and la0: "la L k s" and n: "n \<le> 16"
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
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_oklr cs i b' k' t \<and> la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and> dec_framel s t \<and>
       (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)\<rbrace>"
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>(b, k) t. dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and> dec_framel s t \<and>
       (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
        and R = "measure (\<lambda>((b, k), t). 32 - unat k)"])
  subgoal by simp
  subgoal using ok la_mono[OF la0, of "max L (unat n - 1)"] by simp
  subgoal by (auto simp: not_less)
  apply (simp only: split_paired_all prod.case)
  subgoal for b k t
  proof -
    assume lt: "k < n" and okfr: "dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and> dec_framel s t \<and>
      (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
    then have ok: "dec_oklr cs i b k t" and lk: "la (max L (unat n - 1)) k t" and fr: "dec_framel s t"
      and oc: "outcnt_'' s = w \<longrightarrow> outcnt_'' t = w"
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
      using fr by (rule dec_framel_inbuf)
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
      subgoal
        using fr by (simp add: dec_framel_def dec_erase_def)
      subgoal using oc by simp
      subgoal using bk8 k15 by (simp add: kn_def)
      subgoal premises p
      proof -
        have sp': "unat (src_pos_'' (t\<lparr>outcnt_'' := w\<rparr>)) = min (length cs) q"
          using inb_ok_empty[OF ib p] by simp
        show ?thesis
          apply (rule runs_to_weaken[OF fill_inbuf'_correct[OF sok' sp']])
          apply clarsimp
          apply runs_to_vcg
          subgoal for ta
            apply (frule laF)
            apply (frule dec_erase_filled(1))
            apply (frule dec_erase_filled(2))
            apply (frule inb_ok_filled[OF _ eoq])
            apply (frule src_ok_filled[OF sok'])
            apply (frule filled_outcnt)
            using k15 bk8 kM nb md' q' dec_framel_filled[OF fr] by (auto simp: dec_oklr_def kn_def)
          done
      qed
      done
  qed
  done


text \<open>The variant in \<open>inflate_codes\<close>, with a guard on the shift distance.\<close>

theorem NEEDBITS_loopg:
  assumes ok: "dec_oklr cs i b k s" and la0: "la L k s" and n: "n \<le> 16"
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
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_oklr cs i b' k' t \<and> la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and> dec_framel s t \<and>
       (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)\<rbrace>"
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>(b, k) t. dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and> dec_framel s t \<and>
       (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
        and R = "measure (\<lambda>((b, k), t). 32 - unat k)"])
  subgoal by simp
  subgoal using ok la_mono[OF la0, of "max L (unat n - 1)"] by simp
  subgoal by (auto simp: not_less)
  apply (simp only: split_paired_all prod.case)
  subgoal for b k t
  proof -
    assume lt: "k < n" and okfr: "dec_oklr cs i b k t \<and> la (max L (unat n - 1)) k t \<and> dec_framel s t \<and>
      (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
    then have ok: "dec_oklr cs i b k t" and lk: "la (max L (unat n - 1)) k t" and fr: "dec_framel s t"
      and oc: "outcnt_'' s = w \<longrightarrow> outcnt_'' t = w"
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
      using fr by (rule dec_framel_inbuf)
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
      subgoal
        using fr by (simp add: dec_framel_def dec_erase_def)
      subgoal using oc by simp
      subgoal using bk8 k15 by (simp add: kn_def)
      subgoal premises p
      proof -
        have sp': "unat (src_pos_'' (t\<lparr>outcnt_'' := w\<rparr>)) = min (length cs) q"
          using inb_ok_empty[OF ib p] by simp
        show ?thesis
          apply (rule runs_to_weaken[OF fill_inbuf'_correct[OF sok' sp']])
          apply clarsimp
          apply runs_to_vcg
          subgoal using k15 by (simp add: kn_def word_less_nat_alt)
          subgoal for ta
            apply (frule laF)
            apply (frule dec_erase_filled(1))
            apply (frule dec_erase_filled(2))
            apply (frule inb_ok_filled[OF _ eoq])
            apply (frule src_ok_filled[OF sok'])
            apply (frule filled_outcnt)
            using k15 bk8 kM nb md' q' dec_framel_filled[OF fr] by (auto simp: dec_oklr_def kn_def)
          subgoal for ta using laF by simp
          subgoal for ta
            apply (frule dec_erase_filled(1), frule dec_erase_filled(2))
            using dec_framel_filled[OF fr] by (auto simp: dec_erase_def)
          subgoal for ta by (frule filled_outcnt) simp
          subgoal using bk8 k15 by (simp add: kn_def)
          done
      qed
      done
  qed
  done

end

end
