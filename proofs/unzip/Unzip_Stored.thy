theory Unzip_Stored
  imports Unzip_Output
begin

section \<open>Stored blocks\<close>

subsection \<open>Input and output do not interfere\<close>

lemma not_in_buf_swap:
  assumes "\<forall>j<n. \<not> in_buf q m (p +\<^sub>p int j)" "j' < m"
  shows "\<not> in_buf p n (q +\<^sub>p int j')"
proof
  assume "in_buf p n (q +\<^sub>p int j')"
  then obtain j where j: "j < n" "q +\<^sub>p int j' = p +\<^sub>p int j"
    unfolding in_buf_def by blast
  then have "in_buf q m (p +\<^sub>p int j)"
    unfolding in_buf_def using assms(2) by (intro exI[of _ j']) simp
  with assms(1) j(1) show False
    by blast
qed

lemma dec_erase_sel:
  assumes "dec_erase t = dec_erase s"
  shows "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "fresh_'' t = fresh_'' s"
    "src_'' t = src_'' s" "src_len_'' t = src_len_'' s" "inbuf_'' t = inbuf_'' s"
    "crc_'' t = crc_'' s" "bytes_out_'' t = bytes_out_'' s"
proof -
  have "window_'' (dec_erase t) = window_'' (dec_erase s)" "dst_'' (dec_erase t) = dst_'' (dec_erase s)"
    "dst_cap_'' (dec_erase t) = dst_cap_'' (dec_erase s)" "outcnt_'' (dec_erase t) = outcnt_'' (dec_erase s)"
    "gz_dst_len_'' (dec_erase t) = gz_dst_len_'' (dec_erase s)"
    "gz_dst_overflow_'' (dec_erase t) = gz_dst_overflow_'' (dec_erase s)"
    "fresh_'' (dec_erase t) = fresh_'' (dec_erase s)" "src_'' (dec_erase t) = src_'' (dec_erase s)"
    "src_len_'' (dec_erase t) = src_len_'' (dec_erase s)" "inbuf_'' (dec_erase t) = inbuf_'' (dec_erase s)"
    "crc_'' (dec_erase t) = crc_'' (dec_erase s)" "bytes_out_'' (dec_erase t) = bytes_out_'' (dec_erase s)"
    using assms by simp_all
  then show "window_'' t = window_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "fresh_'' t = fresh_'' s"
    "src_'' t = src_'' s" "src_len_'' t = src_len_'' s" "inbuf_'' t = inbuf_'' s"
    "crc_'' t = crc_'' s" "bytes_out_'' t = bytes_out_'' s"
    by (simp_all add: dec_erase_def)
qed

lemma dec_erase_valid:
  assumes "dec_erase t = dec_erase s"
  shows "IS_VALID(8 word) t p = IS_VALID(8 word) s p"
proof -
  have "IS_VALID(8 word) (dec_erase t) p = IS_VALID(8 word) (dec_erase s) p"
    using assms by simp
  then show ?thesis
    by (simp add: dec_erase_def)
qed

lemma out_erase_sel2:
  assumes "out_erase t = out_erase s"
  shows "bb_'' t = bb_'' s" "bk_'' t = bk_'' s" "inptr_'' t = inptr_'' s" "insize_'' t = insize_'' s"
    "src_pos_'' t = src_pos_'' s" "src_eof_'' t = src_eof_'' s"
proof -
  have "bb_'' (out_erase t) = bb_'' (out_erase s)" "bk_'' (out_erase t) = bk_'' (out_erase s)"
    "inptr_'' (out_erase t) = inptr_'' (out_erase s)" "insize_'' (out_erase t) = insize_'' (out_erase s)"
    "src_pos_'' (out_erase t) = src_pos_'' (out_erase s)" "src_eof_'' (out_erase t) = src_eof_'' (out_erase s)"
    using assms by simp_all
  then show "bb_'' t = bb_'' s" "bk_'' t = bk_'' s" "inptr_'' t = inptr_'' s" "insize_'' t = insize_'' s"
    "src_pos_'' t = src_pos_'' s" "src_eof_'' t = src_eof_'' s"
    by (simp_all add: out_erase_def)
qed

text \<open>Writing output keeps the input state.\<close>

lemma dec_ok_out_frame:
  assumes dec: "dec_ok cs i s" and mem: "mem_ok s" and fr: "out_frame s t"
  shows "dec_ok cs i t"
proof -
  have er: "out_erase t = out_erase s" and ht: "\<forall>p. \<not> in_buf (window_'' s) 32768 p \<and>
      \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    using fr by (simp_all add: out_frame_def)
  note sel = out_erase_sel[OF er] out_erase_sel2[OF er]
  note val = out_erase_valid[OF er]
  have sok: "src_ok cs s"
    using dec by (simp add: dec_ok_def la_def)
  have slen: "unat (src_len_'' s) = length cs"
    using sok by (simp add: src_ok_def)
  have wsrc: "\<forall>j<32768. \<not> in_buf (src_'' s) (unat (src_len_'' s)) (window_'' s +\<^sub>p int j)"
    and dsrc: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (src_'' s) (unat (src_len_'' s)) (dst_'' s +\<^sub>p int j)"
    and win: "\<forall>j<32768. \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j)"
    and din: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
    using mem by (simp_all add: mem_ok_def)
  have hsrc: "heap_w8 t (src_'' s +\<^sub>p int k) = heap_w8 s (src_'' s +\<^sub>p int k)" if "k < length cs" for k
  proof -
    have "\<not> in_buf (window_'' s) 32768 (src_'' s +\<^sub>p int k)"
      using not_in_buf_swap[OF wsrc] that slen by simp
    moreover have "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (src_'' s +\<^sub>p int k)"
      using not_in_buf_swap[OF dsrc] that slen by simp
    ultimately show ?thesis
      using ht by blast
  qed
  have hin: "heap_w8 t (inbuf_'' s +\<^sub>p int j) = heap_w8 s (inbuf_'' s +\<^sub>p int j)" if "j < 32768" for j
  proof -
    have "\<not> in_buf (window_'' s) 32768 (inbuf_'' s +\<^sub>p int j)"
      using not_in_buf_swap[OF win] that by simp
    moreover have "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int j)"
      using not_in_buf_swap[OF din] that by simp
    ultimately show ?thesis
      using ht by blast
  qed
  have sok': "src_ok cs t"
    using sok hsrc unfolding src_ok_def bytes_at_def valid_buf_def by (simp add: sel val)
  have ib: "inb_ok cs ((i + unat (bk_'' s)) div 8) s"
    using dec by (simp add: dec_ok_def la_def)
  have ib': "inb_ok cs ((i + unat (bk_'' s)) div 8) t"
    by (rule inb_ok_cong[OF ib]) (use hin in \<open>simp_all add: sel\<close>)
  show ?thesis
    using dec sok' ib' sel by (simp add: dec_ok_def la_def)
qed

lemma dec_okl_out_frame:
  assumes dec: "dec_okl cs i b k s" and mem: "mem_ok s" and fr: "out_frame s t"
  shows "dec_okl cs i b k t"
proof -
  have er: "out_erase t = out_erase s" and ht: "\<forall>p. \<not> in_buf (window_'' s) 32768 p \<and>
      \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    using fr by (simp_all add: out_frame_def)
  note sel = out_erase_sel[OF er] out_erase_sel2[OF er]
  note val = out_erase_valid[OF er]
  have sok: "src_ok cs s"
    using dec by (simp add: dec_okl_def dec_oklr_def la_def)
  have slen: "unat (src_len_'' s) = length cs"
    using sok by (simp add: src_ok_def)
  have wsrc: "\<forall>j<32768. \<not> in_buf (src_'' s) (unat (src_len_'' s)) (window_'' s +\<^sub>p int j)"
    and dsrc: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (src_'' s) (unat (src_len_'' s)) (dst_'' s +\<^sub>p int j)"
    and win: "\<forall>j<32768. \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j)"
    and din: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
    using mem by (simp_all add: mem_ok_def)
  have hsrc: "heap_w8 t (src_'' s +\<^sub>p int k) = heap_w8 s (src_'' s +\<^sub>p int k)" if "k < length cs" for k
  proof -
    have "\<not> in_buf (window_'' s) 32768 (src_'' s +\<^sub>p int k)"
      using not_in_buf_swap[OF wsrc] that slen by simp
    moreover have "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (src_'' s +\<^sub>p int k)"
      using not_in_buf_swap[OF dsrc] that slen by simp
    ultimately show ?thesis
      using ht by blast
  qed
  have hin: "heap_w8 t (inbuf_'' s +\<^sub>p int j) = heap_w8 s (inbuf_'' s +\<^sub>p int j)" if "j < 32768" for j
  proof -
    have "\<not> in_buf (window_'' s) 32768 (inbuf_'' s +\<^sub>p int j)"
      using not_in_buf_swap[OF win] that by simp
    moreover have "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int j)"
      using not_in_buf_swap[OF din] that by simp
    ultimately show ?thesis
      using ht by blast
  qed
  have sok': "src_ok cs t"
    using sok hsrc unfolding src_ok_def bytes_at_def valid_buf_def by (simp add: sel val)
  have ib: "inb_ok cs ((i + unat (k)) div 8) s"
    using dec by (simp add: dec_okl_def dec_oklr_def la_def)
  have ib': "inb_ok cs ((i + unat (k)) div 8) t"
    by (rule inb_ok_cong[OF ib]) (use hin in \<open>simp_all add: sel\<close>)
  show ?thesis
    using dec sok' ib' sel by (simp add: dec_okl_def dec_oklr_def la_def)
qed

text \<open>Reading input keeps the output state and the memory layout.\<close>

lemma out_ok_dec_frame:
  assumes ok: "out_ok obs os s" and mem: "mem_ok s" and fr: "dec_frame s t"
  shows "out_ok obs os t"
proof -
  have er: "dec_erase t = dec_erase s"
    and ht: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    and mo: "src_eof_'' t = 0 \<Longrightarrow> src_eof_'' s = 0"
    using fr by (auto simp: dec_frame_def)
  note sel = dec_erase_sel[OF er]
  have win: "\<forall>j<32768. \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j)"
    and din: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
    using mem by (simp_all add: mem_ok_def)
  have hw: "heap_w8 t (window_'' s +\<^sub>p int j) = heap_w8 s (window_'' s +\<^sub>p int j)" if "j < 32768" for j
    using ht win that by blast
  have hd: "heap_w8 t (dst_'' s +\<^sub>p int j) = heap_w8 s (dst_'' s +\<^sub>p int j)"
    if "j < unat (dst_cap_'' s)" for j
    using ht din that by blast
  have hist: "out_hist os t"
    using ok hw unfolding out_ok_def out_raw_def out_hist_def by (simp add: sel)
  have dl: "\<forall>j<length obs + (length os - unat (outcnt_'' s)). heap_w8 t (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
    if E: "src_eof_'' s = 0"
  proof (intro allI impI)
    fix j assume j: "j < length obs + (length os - unat (outcnt_'' s))"
    have "length obs + length os \<le> unat (dst_cap_'' s)"
      using ok by (simp add: out_ok_def out_raw_def)
    then have "j < unat (dst_cap_'' s)"
      using j by simp
    then show "heap_w8 t (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
      using hd ok j E by (simp add: out_ok_def out_raw_def Let_def)
  qed
  show ?thesis
    using ok hist dl mo unfolding out_ok_def out_raw_def Let_def by (auto simp: sel)
qed

lemma mem_ok_dec_frame:
  assumes "mem_ok s" "dec_frame s t"
  shows "mem_ok t"
proof -
  have er: "dec_erase t = dec_erase s"
    using assms(2) by (simp add: dec_frame_def)
  show ?thesis
    using assms(1) unfolding mem_ok_def valid_buf_def
    by (simp add: dec_erase_sel[OF er] dec_erase_valid[OF er])
qed

lemma mem_ok_out_frame:
  assumes "mem_ok s" "out_frame s t"
  shows "mem_ok t"
proof -
  have er: "out_erase t = out_erase s"
    using assms(2) by (simp add: out_frame_def)
  show ?thesis
    using assms(1) unfolding mem_ok_def valid_buf_def
    by (simp add: out_erase_sel[OF er] out_erase_valid[OF er])
qed

lemma dec_frame_trans:
  assumes "dec_frame s t" "dec_frame t u"
  shows "dec_frame s u"
proof -
  have e1: "dec_erase t = dec_erase s" and e2: "dec_erase u = dec_erase t"
    and h1: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    and h2: "\<forall>p. \<not> in_buf (inbuf_'' t) 32768 p \<longrightarrow> heap_w8 u p = heap_w8 t p"
    and m1: "src_eof_'' s \<noteq> 0 \<longrightarrow> src_eof_'' t \<noteq> 0" and m2: "src_eof_'' t \<noteq> 0 \<longrightarrow> src_eof_'' u \<noteq> 0"
    using assms by (simp_all add: dec_frame_def)
  have "inbuf_'' t = inbuf_'' s"
    using dec_erase_sel(10)[OF e1] .
  then show ?thesis
    unfolding dec_frame_def using e1 e2 h1 h2 m1 m2 by simp
qed

lemma unat_and_mask_mod: "unat (w AND mask n) = unat (w :: 'a::len word) mod 2 ^ n"
proof -
  have "w AND mask n = take_bit n w"
    by (simp add: take_bit_eq_mask)
  then have "unat (w AND mask n) = take_bit n (unat w)"
    by (simp add: unsigned_take_bit_eq)
  then show ?thesis
    by (simp add: take_bit_eq_mod)
qed

subsection \<open>Primitives on the whole decoder state\<close>

definition dec_state :: "byte list \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_state cs obs i os s \<longleftrightarrow> dec_ok cs i s \<and> out_ok obs os s \<and> mem_ok s"

lemma dumpbits_frame: "dec_frame s (s\<lparr>bb_'' := x, bk_'' := y\<rparr>)"
  by (simp add: dec_frame_def dec_erase_def)

subsection \<open>Arithmetic and bit facts\<close>

lemma mask16: "(0xFFFF :: ulg) = mask 16"
  by (simp add: mask_def)

lemma unat_and_FFFF: "unat (b AND 0xFFFF) = unat (b :: ulg) mod 65536"
  using unat_and_mask_mod[of b 16] by (simp add: mask16)

lemma unat_not_and_FFFF: "unat (NOT b AND 0xFFFF) = 65535 - unat ((b :: ulg) AND 0xFFFF)"
proof -
  have "(NOT b AND mask 16) + (b AND mask 16) = (NOT b AND mask 16) OR (b AND mask 16)"
    by (rule disjunctive_add) (auto simp: bit_simps)
  also have "\<dots> = mask 16"
    by (rule bit_eqI) (auto simp: bit_simps)
  finally have e: "(NOT b AND mask 16) + (b AND mask 16) = (mask 16 :: ulg)" .
  have l1: "unat (NOT b AND mask 16) < 65536" and l2: "unat (b AND mask 16) < 65536"
    using unat_and_mask_mod[of "NOT b" 16] unat_and_mask_mod[of b 16] by simp_all
  have "unat ((NOT b AND mask 16) + (b AND mask 16)) = unat (NOT b AND mask 16) + unat (b AND mask 16)"
    using l1 l2 by (intro unat_add_lem[THEN iffD1]) simp
  then have "unat (NOT b AND mask 16) + unat (b AND mask 16) = 65535"
    using e by (simp add: mask_def)
  then show ?thesis
    by (simp add: mask16)
qed

text \<open>\<open>inflate_stored\<close> casts the bit buffer to \<open>unsigned\<close> before masking it.\<close>

lemma ucast_ulg_and_FFFF [simp]:
  "UCAST(addr_bitsize \<rightarrow> 32) b AND 0xFFFF = UCAST(addr_bitsize \<rightarrow> 32) (b AND 0xFFFF)"
  by (rule word_eqI) (auto simp: bit_simps)

lemma unat_ucast_ulg_and_FFFF [simp]:
  "unat (UCAST(addr_bitsize \<rightarrow> 32) (b AND 0xFFFF)) = unat (b AND 0xFFFF)"
  by (simp add: unat_ucast unat_and_FFFF)

lemma ucast8_of_nat: "UCAST(addr_bitsize \<rightarrow> 8) w = of_nat (unat w mod 256)"
proof -
  have "unat (UCAST(addr_bitsize \<rightarrow> 8) w) = unat w mod 256"
    by (simp add: unat_ucast)
  moreover have "unat (of_nat (unat w mod 256) :: 8 word) = unat w mod 256"
    by (simp add: unat_of_nat)
  ultimately show ?thesis
    by (simp add: word_unat_eq_iff)
qed

text \<open>\<open>DUMPBITS(k & 7)\<close> goes to the next byte boundary.\<close>

lemma round_up_byte:
  assumes "(i + k) mod 8 = (0::nat)"
  shows "i + k mod 8 = (i + 7) div 8 * 8"
proof -
  obtain q where q: "i + k = 8 * q"
    using assms by (metis div_mult_mod_eq mult.commute add_0_right)
  obtain a where a: "k = 8 * a + k mod 8"
    by (metis div_mult_mod_eq mult.commute)
  have r: "k mod 8 < 8" by simp
  have qa: "a \<le> q" using q a by linarith
  show ?thesis
  proof (cases "k mod 8 = 0")
    case True
    then have "i = 8 * (q - a)" using q a by linarith
    then show ?thesis using True by simp
  next
    case False
    define d where "d = 7 - k mod 8"
    have d: "d < 8" by (simp add: d_def)
    have "i + 7 = 8 * (q - a) + d" and e: "i + k mod 8 = 8 * (q - a)"
      using q a r qa False unfolding d_def by linarith+
    moreover have "(8 * (q - a) + d) div 8 = q - a"
      using d by simp
    ultimately show ?thesis by simp
  qed
qed

text \<open>The specification of stored blocks, step by step.\<close>

lemma inflate_stored_SomeE:
  assumes "inflate_stored bs i = Some (ts, i')"
  obtains n xs where "get_bits bs ((i + 7) div 8 * 8) 16 = Some (n, (i + 7) div 8 * 8 + 16)"
    "get_bits bs ((i + 7) div 8 * 8 + 16) 16 = Some (65535 - n, (i + 7) div 8 * 8 + 32)"
    "get_bytes bs ((i + 7) div 8 * 8 + 32) n = Some (xs, (i + 7) div 8 * 8 + 32 + 8 * n)"
    "ts = map Lit xs" "i' = (i + 7) div 8 * 8 + 32 + 8 * n" "n < 65536"
proof -
  let ?p = "(i + 7) div 8 * 8"
  from assms obtain y1 where g1: "get_bits bs ?p 16 = Some y1"
    and r1: "(case y1 of (n, j) \<Rightarrow> get_bits bs j 16 \<bind> (\<lambda>(n', j). if n' \<noteq> 65535 - n then None
       else get_bytes bs j n \<bind> (\<lambda>(xs, j). Some (map Lit xs, j)))) = Some (ts, i')"
    unfolding inflate_stored_def by (auto simp: bind_eq_Some_conv)
  obtain n j where y1: "y1 = (n, j)" by fastforce
  from r1 y1 obtain y2 where g2: "get_bits bs j 16 = Some y2"
    and r2: "(case y2 of (n', j) \<Rightarrow> if n' \<noteq> 65535 - n then None
       else get_bytes bs j n \<bind> (\<lambda>(xs, j). Some (map Lit xs, j))) = Some (ts, i')"
    by (auto simp: bind_eq_Some_conv)
  obtain n' j' where y2: "y2 = (n', j')" by fastforce
  from r2 y2 have n': "n' = 65535 - n"
    and r3: "get_bytes bs j' n \<bind> (\<lambda>(xs, j). Some (map Lit xs, j)) = Some (ts, i')"
    by (auto split: if_splits)
  from r3 obtain y3 where g3: "get_bytes bs j' n = Some y3"
    and r4: "(case y3 of (xs, j) \<Rightarrow> Some (map Lit xs, j)) = Some (ts, i')"
    by (auto simp: bind_eq_Some_conv)
  obtain xs j'' where y3: "y3 = (xs, j'')" by fastforce
  have j: "j = ?p + 16"
    using g1 y1 by (simp add: get_bits_def split: if_splits)
  have n: "n < 65536"
    using g1 y1 bits_nat_less[of "take 16 (drop ?p bs)"]
    by (auto simp: get_bits_def split: if_splits)
  have j': "j' = ?p + 32"
    using g2 y2 j by (simp add: get_bits_def split: if_splits)
  have j'': "j'' = ?p + 32 + 8 * n"
    using g3 y3 j' by (simp add: get_bytes_def split: if_splits)
  have "ts = map Lit xs" "i' = j''"
    using r4 y3 by simp_all
  then show ?thesis
    using that g1 g2 g3 y1 y2 y3 j j' j'' n' n by simp
qed

context gzip_all_global_addresses
begin

text \<open>Everything but the decoder and output state.\<close>

definition doe :: "lifted_globals \<Rightarrow> lifted_globals" where
  "doe y = out_erase (dec_erase y)"

lemma doe_dec: "dec_erase t = dec_erase s \<Longrightarrow> doe t = doe s"
  by (simp add: doe_def)

lemma doe_oerase: "dec_erase (oerase t) = dec_erase (oerase s) \<Longrightarrow> doe t = doe s"
proof -
  have "doe x = out_erase (dec_erase (oerase x))" for x
    by (simp add: doe_def out_erase_def dec_erase_def oerase_def)
  then show "dec_erase (oerase t) = dec_erase (oerase s) \<Longrightarrow> doe t = doe s"
    by metis
qed

lemma doe_comm: "out_erase (dec_erase y) = dec_erase (out_erase y)"
  by (simp add: out_erase_def dec_erase_def)

lemma doe_out: "out_erase t = out_erase s \<Longrightarrow> doe t = doe s"
  by (simp add: doe_def doe_comm)

lemma doe_dump [simp]: "doe (s\<lparr>bb_'' := x, bk_'' := y\<rparr>) = doe s"
  by (simp add: doe_def dec_erase_def out_erase_def)

lemma doe_upd [simp]:
  "doe (outcnt_''_update f x) = doe x" "doe (bb_''_update fb x) = doe x" "doe (bk_''_update f x) = doe x"
  by (simp_all add: doe_def dec_erase_def out_erase_def)

lemma doe_writeback [simp]: "doe (s\<lparr>outcnt_'' := w, bb_'' := x, bk_'' := y\<rparr>) = doe s"
  by (simp add: doe_def dec_erase_def out_erase_def)

subsection \<open>The decoder state with the local copies \<open>b\<close>, \<open>k\<close>, \<open>w\<close>\<close>

text \<open>
  \<open>dec_statel cs obs i os b k w s\<close>: \<open>dec_state\<close> with the bit buffer in the locals \<open>b\<close>, \<open>k\<close> and the
  window position in the local \<open>w\<close>; the globals \<open>bb\<close>, \<open>bk\<close>, \<open>outcnt\<close> are not meaningful.
\<close>

definition dec_statel :: "byte list \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_statel cs obs i os b k w s \<longleftrightarrow> dec_okl cs i b k s \<and> out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok s"

text \<open>Inside a code (after \<open>NEEDBITS\<close>, before \<open>DUMPBITS\<close>), the lookahead is tracked separately.\<close>

definition dec_statelr :: "byte list \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_statelr cs obs i os b k w s \<longleftrightarrow> dec_oklr cs i b k s \<and> out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok s"

lemma dec_statel_r: "dec_statel cs obs i os b k w s \<longleftrightarrow> dec_statelr cs obs i os b k w s \<and> la 7 k s"
  by (auto simp: dec_statel_def dec_statelr_def dec_okl_def)

lemma out_ok_bbk [simp]:
  "out_ok obs os (bb_''_update fb x) = out_ok obs os x" "out_ok obs os (bk_''_update f x) = out_ok obs os x"
  by (simp_all add: out_ok_def out_raw_def out_hist_def)

lemma mem_ok_upd [simp]:
  "mem_ok (bb_''_update fb x) = mem_ok x" "mem_ok (bk_''_update f x) = mem_ok x"
  "mem_ok (outcnt_''_update f x) = mem_ok x"
  by (simp_all add: mem_ok_def valid_buf_def)

lemma dec_okl_outcnt [simp]: "dec_okl cs i b k (outcnt_''_update f x) = dec_okl cs i b k x"
  by (simp add: dec_okl_def dec_oklr_def la_def)

lemma dec_okl_bbk [simp]:
  "dec_okl cs i b k (bb_''_update fb x) = dec_okl cs i b k x" "dec_okl cs i b k (bk_''_update f x) = dec_okl cs i b k x"
  by (simp_all add: dec_okl_def dec_oklr_def la_def)

lemma dec_state_statel: "dec_state cs obs i os s \<longleftrightarrow> dec_statel cs obs i os (bb_'' s) (bk_'' s) (outcnt_'' s) s"
  by (simp add: dec_state_def dec_statel_def dec_ok_dec_okl out_ok_outcnt_same)

lemma statel_writeback:
  assumes "dec_statel cs obs i os b k w s"
  shows "dec_state cs obs i os (s\<lparr>outcnt_'' := w, bb_'' := b, bk_'' := k\<rparr>)"
proof -
  have "dec_okl cs i b k s" "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" "mem_ok s"
    using assms by (simp_all add: dec_statel_def)
  then show ?thesis
    unfolding dec_state_def dec_ok_dec_okl by simp
qed

lemma DUMPBITS_statelr:
  assumes "dec_statelr cs obs i os b k w s" "n \<le> k"
  shows "dec_statelr cs obs (i + unat n) os (b >> unat n) (k - n) w s"
proof -
  have d: "dec_oklr cs i b k s"
    using assms(1) by (simp add: dec_statelr_def)
  have kk: "unat (k - n) = unat k - unat n" "unat n \<le> unat k"
    using assms(2) by (simp_all add: unat_sub word_le_nat_alt)
  have bo: "buf_ok cs i (unat k) (unat b)"
    using d by (simp add: dec_oklr_def)
  have "buf_ok cs (i + unat n) (unat k - unat n) (unat b div 2 ^ unat n)"
    using buf_ok_dump[OF bo kk(2)] .
  moreover have "i + unat n + (unat k - unat n) = i + unat k"
    using kk by simp
  moreover have "unat k \<le> 24"
    using d by (simp add: dec_oklr_def)
  ultimately show ?thesis
    using assms(1) kk by (simp add: dec_statelr_def dec_oklr_def shiftr_div_2n')
qed

lemma DUMPBITS_statel:
  assumes "dec_statel cs obs i os b k w s" "n \<le> k"
  shows "dec_statel cs obs (i + unat n) os (b >> unat n) (k - n) w s"
proof -
  have r: "dec_statelr cs obs i os b k w s" and l: "la 7 k s"
    using assms(1) by (simp_all add: dec_statel_r)
  have "la 7 (k - n) s"
    using la_mono[OF la_dump[OF l assms(2)]] by simp
  then show ?thesis
    using DUMPBITS_statelr[OF r assms(2)] by (simp add: dec_statel_r)
qed

text \<open>\<open>NEEDBITS(n)\<close> followed by \<open>DUMPBITS(d)\<close> with \<open>n \<le> d + 8\<close> keeps the lookahead at most 7.\<close>

lemma la_need_dump:
  assumes "la (max 7 (unat n - 1)) k s" "d \<le> k" "unat n \<le> unat d + 8"
  shows "la 7 (k - d) s"
  using la_mono[OF la_dump[OF assms(1,2)]] assms(3) by simp

lemma dec_framel_out_ok:
  assumes ok: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s" and fr: "dec_framel s t"
  shows "out_ok obs os (t\<lparr>outcnt_'' := w\<rparr>)"
proof -
  have "dec_frame (s\<lparr>outcnt_'' := w\<rparr>) (t\<lparr>outcnt_'' := w\<rparr>)"
  proof -
    have "dec_erase (t\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (s\<lparr>outcnt_'' := 0\<rparr>)"
      using fr by (simp add: dec_framel_def)
    then have "(dec_erase (t\<lparr>outcnt_'' := 0\<rparr>))\<lparr>outcnt_'' := w\<rparr> = (dec_erase (s\<lparr>outcnt_'' := 0\<rparr>))\<lparr>outcnt_'' := w\<rparr>"
      by simp
    then have "dec_erase (t\<lparr>outcnt_'' := w\<rparr>) = dec_erase (s\<lparr>outcnt_'' := w\<rparr>)"
      by (simp add: dec_erase_outcnt)
    then show ?thesis
      using fr by (simp add: dec_frame_def dec_framel_def)
  qed
  moreover have "mem_ok (s\<lparr>outcnt_'' := w\<rparr>)"
    using mem by (simp add: mem_ok_def valid_buf_def)
  ultimately show ?thesis
    using out_ok_dec_frame[OF ok] by blast
qed

lemma dec_framel_mem_ok:
  assumes "mem_ok s" "dec_framel s t"
  shows "mem_ok t"
proof -
  have "dec_frame (s\<lparr>outcnt_'' := 0\<rparr>) (t\<lparr>outcnt_'' := 0\<rparr>)"
    using assms(2) by (simp add: dec_frame_def dec_framel_def)
  moreover have "mem_ok (s\<lparr>outcnt_'' := 0\<rparr>)"
    using assms(1) by (simp add: mem_ok_def valid_buf_def)
  ultimately have "mem_ok (t\<lparr>outcnt_'' := 0\<rparr>)"
    using mem_ok_dec_frame by blast
  then show ?thesis
    by (simp add: mem_ok_def valid_buf_def)
qed

lemma dec_framef_doe:
  assumes "dec_framef s t"
  shows "doe t = doe s" "dst_cap_'' t = dst_cap_'' s"
proof -
  have e: "dec_erase (oerase t) = dec_erase (oerase s)"
    using assms by (simp add: dec_framef_def)
  then have "out_erase (dec_erase (oerase t)) = out_erase (dec_erase (oerase s))"
    by simp
  then show "doe t = doe s"
    by (simp add: doe_def dec_erase_def out_erase_def oerase_def)
  show "dst_cap_'' t = dst_cap_'' s"
    using dec_framef_sel(4)[OF e] .
qed

lemma dec_framel_doe:
  assumes "dec_framel s t"
  shows "doe t = doe s" "dst_cap_'' t = dst_cap_'' s"
proof -
  have e: "dec_erase (t\<lparr>outcnt_'' := 0\<rparr>) = dec_erase (s\<lparr>outcnt_'' := 0\<rparr>)"
    using assms by (simp add: dec_framel_def)
  then have "out_erase (dec_erase (t\<lparr>outcnt_'' := 0\<rparr>)) = out_erase (dec_erase (s\<lparr>outcnt_'' := 0\<rparr>))"
    by simp
  then show "doe t = doe s"
    by (simp add: doe_def dec_erase_def out_erase_def)
  have "dst_cap_'' (dec_erase (t\<lparr>outcnt_'' := 0\<rparr>)) = dst_cap_'' (dec_erase (s\<lparr>outcnt_'' := 0\<rparr>))"
    using e by simp
  then show "dst_cap_'' t = dst_cap_'' s"
    by (simp add: dec_erase_def)
qed

lemma NEEDBITS_full:
  assumes "dec_statelr cs obs i os b k w s" "la L k s" "n \<le> 16"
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
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', k') \<and> dec_statelr cs obs i os b' k' w t \<and> la (max L (unat n - 1)) k' t \<and> n \<le> k' \<and>
       dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and> (src_eof_'' t = 0 \<longrightarrow> outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)\<rbrace>"
proof -
  have d: "dec_oklr cs i b k s" and o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using assms(1) by (simp_all add: dec_statelr_def)
  have r: "out_raw obs os (s\<lparr>outcnt_'' := w\<rparr>)"
    using o by (simp add: out_ok_def)
  show ?thesis
    apply (rule runs_to_weaken[OF NEEDBITS_loop[OF d assms(2,3) r m]])
    subgoal premises p for r t
    proof -
      obtain b' k' where q: "r = Result (b', k')" "dec_oklr cs i b' k' t" "n \<le> k'" "dec_framef s t"
        "out_raw obs os (t\<lparr>outcnt_'' := w\<rparr>)" "mem_ok t"
        "src_eof_'' t = 0 \<longrightarrow> dec_framel s t \<and> (outcnt_'' s = w \<longrightarrow> outcnt_'' t = w)"
        "la (max L (unat n - 1)) k' t"
        using p by blast
      have e: "dec_erase (oerase t) = dec_erase (oerase s)"
        using q(4) by (simp add: dec_framef_def)
      have "out_ok obs os (t\<lparr>outcnt_'' := w\<rparr>)"
        using q(5) o dec_framef_sel(7)[OF e] by (simp add: out_ok_def)
      moreover have "doe t = doe s" "dst_cap_'' t = dst_cap_'' s"
        using dec_framef_doe[OF q(4)] by simp_all
      ultimately show ?thesis
        using q unfolding dec_statelr_def by blast
    qed
    done
qed

lemma put_slide_full:
  assumes "dec_statel cs obs i os b k w s" "length obs + length os < unat (dst_cap_'' s)"
  shows "put_slide C w \<bullet> s \<lbrace>\<lambda>r t. \<exists>w'. r = Result w' \<and> dec_statel cs obs i (os @ [C s]) b k w' t \<and>
           dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s\<rbrace>"
proof -
  have d: "dec_okl cs i b k s" and o: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and m: "mem_ok s"
    using assms(1) by (simp_all add: dec_statel_def)
  show ?thesis
  proof (rule runs_to_weaken[OF put_slide_correct[OF o m assms(2)]])
    fix r t
    assume a: "\<exists>w'. r = Result w' \<and> out_ok obs (os @ [C s]) (t\<lparr>outcnt_'' := w'\<rparr>) \<and> out_frame s t"
    then obtain w' where a: "r = Result w'" "out_ok obs (os @ [C s]) (t\<lparr>outcnt_'' := w'\<rparr>)" "out_frame s t"
      by blast
    then have er: "out_erase t = out_erase s"
      by (simp add: out_frame_def)
    have dt: "dec_okl cs i b k t"
      using dec_okl_out_frame[OF d m a(3)] .
    have "mem_ok t"
      using mem_ok_out_frame[OF m a(3)] .
    then show "\<exists>w'. r = Result w' \<and> dec_statel cs obs i (os @ [C s]) b k w' t \<and>
           dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s"
      using a dt out_erase_sel[OF er] doe_out[OF er] by (auto simp: dec_statel_def)
  qed
qed

subsection \<open>Reading values from the bit buffer\<close>

lemma read16:
  assumes "dec_statelr cs obs j os b k w t" "16 \<le> k" "get_bits (bytes_bits cs) j 16 = Some (v, j + 16)"
  shows "unat (b AND 0xFFFF) = v"
proof -
  have bo: "buf_ok cs j (unat k) (unat b)"
    using assms(1) by (simp add: dec_statelr_def dec_oklr_def)
  have le: "16 \<le> unat k"
    using assms(2) by (simp add: word_le_nat_alt)
  have "j + 16 \<le> 8 * length cs"
    using assms(3) by (simp add: get_bits_def split: if_splits)
  then have "get_bits (bytes_bits cs) j 16 = Some (unat b mod 2 ^ 16, j + 16)"
    using buf_ok_get_bits[OF bo le] by simp
  then show ?thesis
    using assms(3) by (simp add: unat_and_FFFF)
qed

lemma read_byte:
  assumes "dec_statelr cs obs j os b k w t" "8 \<le> k" "j + 8 \<le> 8 * length cs"
  shows "UCAST(addr_bitsize \<rightarrow> 8) b = of_nat (bits_nat (take 8 (drop j (bytes_bits cs))))"
proof -
  have bo: "buf_ok cs j (unat k) (unat b)"
    using assms(1) by (simp add: dec_statelr_def dec_oklr_def)
  have le: "8 \<le> unat k"
    using assms(2) by (simp add: word_le_nat_alt)
  have "get_bits (bytes_bits cs) j 8 = Some (unat b mod 2 ^ 8, j + 8)"
    using buf_ok_get_bits[OF bo le assms(3)] .
  then have "bits_nat (take 8 (drop j (bytes_bits cs))) = unat b mod 256"
    by (simp add: get_bits_def split: if_splits)
  then show ?thesis
    by (simp add: ucast8_of_nat)
qed

subsection \<open>\<open>inflate_stored\<close>\<close>

theorem inflate_stored'_correct:
  assumes st: "dec_state cs obs i os s"
    and sp: "inflate_stored (bytes_bits cs) i = Some (map Lit xs, i')"
    and room: "length obs + length os + length xs \<le> unat (dst_cap_'' s)"
  shows "inflate_stored' \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> dec_state cs obs i' (os @ xs) t \<and> doe t = doe s\<rbrace>"
proof -
  let ?p = "(i + 7) div 8 * 8" and ?bs = "bytes_bits cs"
  obtain n ys where g1: "get_bits ?bs ?p 16 = Some (n, ?p + 16)"
    and g2: "get_bits ?bs (?p + 16) 16 = Some (65535 - n, ?p + 32)"
    and g3: "get_bytes ?bs (?p + 32) n = Some (ys, ?p + 32 + 8 * n)"
    and ts: "map Lit xs = map Lit ys" and i': "i' = ?p + 32 + 8 * n" and n: "n < 65536"
    by (rule inflate_stored_SomeE[OF sp])
  have ys: "ys = xs"
    using ts by (simp add: inj_map_eq_map inj_def)
  have stl: "dec_statel cs obs i os (bb_'' s) (bk_'' s) (outcnt_'' s) s"
    using st by (simp add: dec_state_statel)
  have d: "dec_ok cs i s"
    using st by (simp add: dec_state_def)
  have p: "i + unat (bk_'' s AND 7) = ?p"
  proof -
    have "unat (bk_'' s AND 7) = unat (bk_'' s) mod 8"
      using unat_and_mask_mod[of "bk_'' s" 3] by (simp add: mask_def)
    moreover have "(i + unat (bk_'' s)) mod 8 = 0"
      using d by (simp add: dec_ok_def la_def)
    ultimately show ?thesis
      using round_up_byte by simp
  qed
  have le7: "bk_'' s AND 7 \<le> bk_'' s"
    by (rule word_and_le2)
  have st0: "dec_statel cs obs ?p os (bb_'' s >> unat (bk_'' s AND 7)) (bk_'' s - (bk_'' s AND 7)) (outcnt_'' s) s"
    using DUMPBITS_statel[OF stl le7] p by simp
  note st0' = st0[unfolded dec_statel_r]
  have len_bs: "length ?bs = 8 * length cs"
    by (rule length_bytes_bits)
  have nx: "length xs = n" and xs: "xs = map (\<lambda>k. of_nat (bits_nat (take 8 (drop (?p + 32 + 8 * k) ?bs)))) [0..<n]"
    and inb: "?p + 32 + 8 * n \<le> 8 * length cs"
    using g3 ys len_bs by (auto simp: get_bytes_def split: if_splits)
  have b7: "bk_'' s AND 7 < ulg_width"
  proof -
    have "unat (bk_'' s AND 7) < 8"
      using unat_and_mask_mod[of "bk_'' s" 3] by (simp add: mask_def)
    then show ?thesis
      by (simp add: word_less_nat_alt)
  qed
  define I where "I = (\<lambda>(b :: ulg, k :: 32 word, m :: 32 word, w :: 32 word) t. \<exists>j \<le> n. unat m = n - j \<and>
      dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b k w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s)"
  show ?thesis
    unfolding inflate_stored'_def
    apply (simp only: put_slide_bind)
    apply runs_to_vcg
    subgoal by (rule b7)
    apply (rule runs_to_weaken[OF NEEDBITS_full[OF st0'[THEN conjunct1] st0'[THEN conjunct2]]], simp)
    apply clarsimp
    subgoal premises p0 for t b' k'
    proof -
      from p0 have s1: "dec_statelr cs obs ?p os b' k' (outcnt_'' s) t" and s1l: "la 15 k' t" and s1k: "0x10 \<le> k'"
        and c1: "dst_cap_'' t = dst_cap_'' s" and d1: "doe t = doe s"
        by simp_all
      have v1: "unat (b' AND 0xFFFF) = n"
        using read16[OF s1 s1k] g1 by simp
      have st2: "dec_statel cs obs (?p + 16) os (b' >> 16) (k' - 0x10) (outcnt_'' s) t"
      proof -
        have "la (max 7 (unat (0x10 :: 32 word) - 1)) k' t"
          using s1l by simp
        then have "la 7 (k' - 0x10) t"
          by (rule la_need_dump[OF _ s1k]) simp
        then show ?thesis
          using DUMPBITS_statelr[OF s1 s1k] by (simp add: dec_statel_r)
      qed
      note st2' = st2[unfolded dec_statel_r]
      show ?thesis
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF NEEDBITS_full[OF st2'[THEN conjunct1] st2'[THEN conjunct2]]], simp)
        apply clarsimp
        subgoal premises p1 for t2 b2 k2
        proof -
          from p1 have s3: "dec_statelr cs obs (?p + 16) os b2 k2 (outcnt_'' s) t2" and s3l: "la 15 k2 t2"
            and s3k: "0x10 \<le> k2"
            and c2: "dst_cap_'' t2 = dst_cap_'' s" and d2: "doe t2 = doe s"
            using c1 d1 by simp_all
          have v3: "unat (b2 AND 0xFFFF) = 65535 - n"
            using read16[OF s3 s3k] g2 by simp
          have eq: "b' AND 0xFFFF = NOT b2 AND 0xFFFF"
            using v1 v3 unat_not_and_FFFF[of b2] n by (simp add: word_unat_eq_iff)
          have st4: "dec_statel cs obs (?p + 32) os (b2 >> 16) (k2 - 0x10) (outcnt_'' s) t2"
          proof -
            have "la (max 7 (unat (0x10 :: 32 word) - 1)) k2 t2"
              using s3l by simp
            then have "la 7 (k2 - 0x10) t2"
              by (rule la_need_dump[OF _ s3k]) simp
            then show ?thesis
              using DUMPBITS_statelr[OF s3 s3k] by (simp add: dec_statel_r add.assoc)
          qed
          have m0: "unat (NOT b2 AND 0xFFFF) = n"
            using v1 eq by simp
          show ?thesis
            apply runs_to_vcg
            subgoal using eq by simp
            apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((b, k, m, w), t). unat m)"])
            subgoal by simp
            subgoal
              unfolding I_def using st4 c2 d2 m0 by (auto intro!: exI[of _ 0])
            apply (simp only: split_paired_all prod.case)
            subgoal premises pe for b k m w t
            proof -
              obtain j where j: "j \<le> n" "unat m = n - j"
                and sj: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b k w t"
                and cj: "dst_cap_'' t = dst_cap_'' s" and dj: "doe t = doe s"
                using pe unfolding I_def by auto
              have jn: "j = n"
                using j pe by simp
              have tx: "take n xs = xs"
                using nx by simp
              show ?thesis
                using statel_writeback[OF sj] dj jn tx i' by (simp add: runs_to_iff)
            qed
            apply (simp only: split_paired_all prod.case)
            subgoal premises pb for b k m w t
            proof -
              obtain j where j: "j \<le> n" "unat m = n - j"
                and sj: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b k w t"
                and cj: "dst_cap_'' t = dst_cap_'' s" and dj: "doe t = doe s"
                using pb unfolding I_def by auto
              have m0': "m \<noteq> 0"
                using pb by simp
              have jn: "j < n"
                using j m0' by (simp add: unat_eq_zero[symmetric])
              have roomj: "length obs + length (os @ take j xs) < unat (dst_cap_'' t)"
                using room jn nx cj by simp
              have um: "unat (m - 1) = n - Suc j"
              proof -
                have "unat (m - 1) = unat m - 1"
                  using m0' by (simp add: unat_minus_one)
                then show ?thesis
                  using j by simp
              qed
              show ?thesis
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF NEEDBITS_full[OF sj[unfolded dec_statel_r, THEN conjunct1]
                    sj[unfolded dec_statel_r, THEN conjunct2]]], simp)
                apply clarsimp
                subgoal premises pn for t3 b3 k3
                proof -
                  from pn have s5: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs) b3 k3 w t3"
                    and k8: "8 \<le> k3" and c3: "dst_cap_'' t3 = dst_cap_'' s" and d3: "doe t3 = doe s"
                    using cj dj by (simp_all add: dec_statel_r)
                  have pos: "?p + 32 + 8 * j + 8 \<le> 8 * length cs"
                    using inb jn by simp
                  have byte: "UCAST(addr_bitsize \<rightarrow> 8) b3 = xs ! j"
                  proof -
                    have "UCAST(addr_bitsize \<rightarrow> 8) b3 = of_nat (bits_nat (take 8 (drop (?p + 32 + 8 * j) ?bs)))"
                      using read_byte[OF s5[unfolded dec_statel_r, THEN conjunct1] k8 pos] by simp
                    then show ?thesis
                      using xs jn by simp
                  qed
                  have room3: "length obs + length (os @ take j xs) < unat (dst_cap_'' t3)"
                    using roomj c3 cj by simp
                  show ?thesis
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF put_slide_full[OF s5 room3]])
                    apply clarsimp
                    subgoal premises pw for w4 t4
                    proof -
                      from pw have s6: "dec_statel cs obs (?p + 32 + 8 * j) (os @ take j xs @ [UCAST(addr_bitsize \<rightarrow> 8) b3]) b3 k3 w4 t4"
                        and c4: "dst_cap_'' t4 = dst_cap_'' s" and d4: "doe t4 = doe s"
                        using c3 d3 by simp_all
                      have "dec_statel cs obs (?p + 32 + 8 * j + unat (8 :: 32 word)) (os @ take j xs @ [UCAST(addr_bitsize \<rightarrow> 8) b3])
                              (b3 >> unat (8 :: 32 word)) (k3 - 8) w4 t4"
                        using DUMPBITS_statel[OF s6 k8] .
                      then have s7: "dec_statel cs obs (?p + 32 + 8 * Suc j) (os @ take (Suc j) xs) (b3 >> 8) (k3 - 8) w4 t4"
                        using byte jn nx by (simp add: take_Suc_conv_app_nth add.assoc)
                      have "unat (m - 1) < unat m"
                        using um j jn by simp
                      then show ?thesis
                        unfolding I_def using s7 c4 d4 um jn by (auto intro!: exI[of _ "Suc j"])
                    qed
                    done
                qed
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

