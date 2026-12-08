theory Unzip_Member
  imports Unzip_Total_Header
begin

section \<open>One member\<close>

text \<open>The member after its header at \<open>h\<close>: the DEFLATE stream and the trailer.\<close>

text \<open>The trailer at \<open>q\<close> for the data \<open>out\<close>.\<close>

definition trailer_ok :: "byte list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> bool" where
  "trailer_ok cs q out \<longleftrightarrow> q + 8 \<le> length cs \<and> take 4 (drop q cs) = le32 (crc32 out) \<and>
     take 4 (drop (q + 4) cs) = le32 (word_of_nat (length out))"

definition member_body :: "byte list \<Rightarrow> nat \<Rightarrow> (byte list \<times> nat) option" where
  "member_body cs h = do {
     (ts, i) \<leftarrow> inflate_blocks (bytes_bits cs) (8 * h);
     out \<leftarrow> lz_decode ts [];
     if trailer_ok cs ((i + 7) div 8) out then Some (out, (i + 7) div 8 + 8) else None
   }"

lemma gunzip_at_body: "gunzip_at cs p = Option.bind (gz_header cs p) (member_body cs)"
  unfolding gunzip_at_def member_body_def trailer_ok_def by (cases "gz_header cs p") simp_all

subsection \<open>The output is at most 258 bytes per input bit\<close>

subsection \<open>The output is at most 258 bytes per input bit\<close>

definition tlen :: "token \<Rightarrow> nat" where
  "tlen t = (case t of Lit _ \<Rightarrow> 1 | Copy l _ \<Rightarrow> l)"

lemma lz_copy_length: "length (lz_copy l d out) = length out + l"
  by (induction l d out rule: lz_copy.induct) simp_all

lemma lz_decode_length: "lz_decode ts out = Some out' \<Longrightarrow> length out' = length out + sum_list (map tlen ts)"
  by (induction ts out rule: lz_decode.induct) (auto simp: tlen_def lz_copy_length split: if_splits)

lemma get_bits_less: "get_bits bs i n = Some (v, j) \<Longrightarrow> v < 2 ^ n"
  unfolding get_bits_def using bits_nat_less'[of "take n (drop i bs)"] by (auto split: if_splits)

lemma len_cap: "k < 29 \<Longrightarrow> len_base ! k + 2 ^ (len_extra ! k) \<le> 259"
  by (simp add: len_base_def len_extra_def less_Suc_eq numeral_eq_Suc) (elim disjE; simp)

lemma decode_sym_adv: "decode_sym ls bs i = Some (s, j) \<Longrightarrow> i < j"
  by (auto elim: decode_symE)

lemma inflate_codes_tlen:
  "inflate_codes lt dt bs j = Some (ts, i') \<Longrightarrow> sum_list (map tlen ts) \<le> 258 * (i' - j)"
proof (induction "i' - j" arbitrary: j ts rule: less_induct)
  case less
  from less.prems show ?case
  proof (cases rule: inflate_codes_SomeE)
    case (lit sy j1 ts3)
    have a: "j < j1" "j1 \<le> i'"
      using decode_sym_adv[OF lit(1)] inflate_codes_pos[OF lit(3)] by simp_all
    have "sum_list (map tlen ts3) \<le> 258 * (i' - j1)"
      using less.hyps[of j1 ts3] a lit(3) by simp
    then show ?thesis
      using a lit(4) by (simp add: tlen_def diff_mult_distrib2)
  next
    case (eob j1)
    then show ?thesis
      by simp
  next
    case (copy sy j1 e j2 d j3 e' j4 ts3)
    have k: "sy - 257 < 29"
      using copy(2,3) by simp
    have e: "e < 2 ^ (len_extra ! (sy - 257))"
      by (rule get_bits_less[OF copy(4)])
    have l258: "len_base ! (sy - 257) + e \<le> 258"
      using len_cap[OF k] e by simp
    have a: "j < j1" "j1 \<le> j2" "j2 \<le> j3" "j3 \<le> j4" "j4 \<le> i'"
      using decode_sym_adv[OF copy(1)] get_bits_pos[OF copy(4)] decode_sym_pos[OF copy(5)]
        get_bits_pos[OF copy(7)] inflate_codes_pos[OF copy(8)] by simp_all
    have "sum_list (map tlen ts3) \<le> 258 * (i' - j4)"
      using less.hyps[of j4 ts3] a copy(8) by simp
    then show ?thesis
      using a copy(9) l258 by (simp add: tlen_def diff_mult_distrib2)
  qed
qed

lemma blk_dec_tlen:
  assumes "blk_dec ty bs i = Some (ts, i')"
  shows "sum_list (map tlen ts) \<le> 258 * (i' - i)"
proof -
  consider (s) "ty = 0" "inflate_stored bs i = Some (ts, i')"
    | (f) "ty = 1" "inflate_codes fixed_lit_lens fixed_dist_lens bs i = Some (ts, i')"
    | (d) "ty = 2" "inflate_dynamic bs i = Some (ts, i')"
    using assms by (auto simp: blk_dec_def split: if_splits)
  then show ?thesis
  proof cases
    case s
    obtain n xs where q: "ts = map Lit xs" "i' = (i + 7) div 8 * 8 + 32 + 8 * n"
      "get_bytes bs ((i + 7) div 8 * 8 + 32) n = Some (xs, (i + 7) div 8 * 8 + 32 + 8 * n)"
      using inflate_stored_SomeE[OF s(2)] by metis
    have lx: "length xs = n"
      using q(3) by (auto simp: get_bytes_def split: if_splits)
    have "i \<le> (i + 7) div 8 * 8"
      by presburger
    then show ?thesis
      using q lx by (simp add: tlen_def comp_def sum_list_triv)
  next
    case f
    then show ?thesis
      using inflate_codes_tlen by blast
  next
    case d
    show ?thesis
      using d(2)
    proof (cases rule: inflate_dynamic_SomeE)
      case (1 hl i1 hd i2 hc i3 cl i4 lens i5)
      have "i \<le> i5"
        using inflate_dynamic_pos get_bits_pos[OF 1(1)] get_bits_pos[OF 1(2)] get_bits_pos[OF 1(3)]
          get_bits_list_nth[OF 1(6)] read_lens_pos[OF 1(8)] by simp
      moreover have "sum_list (map tlen ts) \<le> 258 * (i' - i5)"
        using inflate_codes_tlen 1(11) by blast
      ultimately show ?thesis
        by (meson diff_le_mono2 le_trans mult_le_mono2)
    qed
  qed
qed

lemma inflate_blocks_tlen:
  "inflate_blocks bs i = Some (ts, iE) \<Longrightarrow> sum_list (map tlen ts) \<le> 258 * (iE - i)"
proof (induction "iE - i" arbitrary: i ts rule: less_induct)
  case less
  obtain fin i1 ty i2 ts1 i3 where g: "get_bits bs i 1 = Some (fin, i1)" "get_bits bs i1 2 = Some (ty, i2)"
    "blk_dec ty bs i2 = Some (ts1, i3)"
    and r: "(fin = 1 \<and> ts = ts1 \<and> iE = i3) \<or> (fin \<noteq> 1 \<and> (\<exists>ts2. inflate_blocks bs i3 = Some (ts2, iE) \<and> ts = ts1 @ ts2))"
    using inflate_blocks_SomeE[OF less.prems] by metis
  have a: "i < i2" "i2 \<le> i3"
    using get_bits_pos[OF g(1)] get_bits_pos[OF g(2)] blk_dec_pos[OF g(3)] by simp_all
  have b1: "sum_list (map tlen ts1) \<le> 258 * (i3 - i2)"
    by (rule blk_dec_tlen[OF g(3)])
  show ?case
    using r
  proof
    assume "fin = 1 \<and> ts = ts1 \<and> iE = i3"
    then show ?thesis
      using b1 a by (simp add: diff_mult_distrib2)
  next
    assume "fin \<noteq> 1 \<and> (\<exists>ts2. inflate_blocks bs i3 = Some (ts2, iE) \<and> ts = ts1 @ ts2)"
    then obtain ts2 where ib: "inflate_blocks bs i3 = Some (ts2, iE)" and t: "ts = ts1 @ ts2"
      by blast
    have i3E: "i3 \<le> iE"
      using inflate_blocks_pos[OF ib] by simp
    have "sum_list (map tlen ts2) \<le> 258 * (iE - i3)"
      using less.hyps[of i3 ts2] ib a i3E by simp
    then show ?thesis
      using b1 t a i3E by (simp add: diff_mult_distrib2)
  qed
qed

lemma member_body_SomeE:
  assumes "member_body cs h = Some (out, e)"
  obtains ts iE where "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)" "lz_decode ts [] = Some out"
    "(iE + 7) div 8 + 8 \<le> length cs" "take 4 (drop ((iE + 7) div 8) cs) = le32 (crc32 out)"
    "take 4 (drop ((iE + 7) div 8 + 4) cs) = le32 (word_of_nat (length out))" "e = (iE + 7) div 8 + 8"
proof -
  obtain p where ib: "inflate_blocks (bytes_bits cs) (8 * h) = Some p"
    using assms by (cases "inflate_blocks (bytes_bits cs) (8 * h)") (simp_all add: member_body_def)
  obtain ts iE where p: "p = (ts, iE)"
    by (cases p)
  obtain o' where lz: "lz_decode ts [] = Some o'"
    using assms ib p by (cases "lz_decode ts []") (simp_all add: member_body_def)
  have c: "trailer_ok cs ((iE + 7) div 8) o' \<and> o' = out \<and> (iE + 7) div 8 + 8 = e"
    using assms ib p lz by (simp add: member_body_def split: if_splits)
  then have "trailer_ok cs ((iE + 7) div 8) out" "e = (iE + 7) div 8 + 8" "o' = out"
    by auto
  then show thesis
    using that[of ts iE] ib p lz unfolding trailer_ok_def by simp
qed

lemma member_body_length:
  assumes "member_body cs h = Some (out, e)"
  shows "length out \<le> 258 * (8 * e - 8 * h)" "h < e" "e \<le> length cs"
proof -
  obtain ts iE where ibk: "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)"
    and lz: "lz_decode ts [] = Some out" and tl: "(iE + 7) div 8 + 8 \<le> length cs" and ee: "e = (iE + 7) div 8 + 8"
    by (rule member_body_SomeE[OF assms])
  have iEe: "iE \<le> 8 * e"
    using ee by presburger
  have "length out = sum_list (map tlen ts)"
    using lz_decode_length[OF lz] by simp
  also have "\<dots> \<le> 258 * (iE - 8 * h)"
    by (rule inflate_blocks_tlen[OF ibk])
  also have "\<dots> \<le> 258 * (8 * e - 8 * h)"
    using iEe by (intro mult_le_mono2 diff_le_mono)
  finally show "length out \<le> 258 * (8 * e - 8 * h)" .
  have "8 * h \<le> iE"
    using inflate_blocks_pos[OF ibk] by simp
  then show "h < e"
    using ee by linarith
  show "e \<le> length cs"
    using tl ee by simp
qed

subsection \<open>The state between members\<close>

context gzip_all_global_addresses
begin

text \<open>
  \<open>ust cs obs s\<close>: the decompressor between two members of the input \<open>cs\<close>, with the output
  \<open>obs\<close> so far.
\<close>

definition ust :: "byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ust cs obs s \<longleftrightarrow> mem_ok s \<and> pool_valid s \<and> ctabs_ok s \<and> hdr_ok cs s \<and>
     (\<forall>j<13. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (hdr_'' s +\<^sub>p int j)) \<and>
     length obs \<le> unat (dst_cap_'' s) \<and> unat (gz_dst_len_'' s) = length obs \<and>
     (\<forall>j<length obs. heap_w8 s (dst_'' s +\<^sub>p int j) = obs ! j) \<and>
     gz_dst_overflow_'' s = 0 \<and> sint (bytes_out_'' s) = int (length obs)"

lemma mem_ok_gfr:
  assumes g: "gfr s t"
  shows "mem_ok t = mem_ok s"
  using gfr_sel[OF g] by (simp add: mem_ok_def valid_buf_def)

lemma hdr_ok_gfr:
  assumes g: "gfr s t"
  shows "hdr_ok cs t = hdr_ok cs s"
  using gfr_sel[OF g] by (simp add: hdr_ok_def)

lemma hd_frame_gfr: "hd_frame s t \<Longrightarrow> gfr s t"
proof -
  assume "hd_frame s t"
  then have "(dec_erase t)\<lparr>crc_'' := 0\<rparr> = (dec_erase s)\<lparr>crc_'' := 0\<rparr>"
    by (simp add: hd_frame_def)
  then have "out_erase ((dec_erase t)\<lparr>crc_'' := 0\<rparr>) = out_erase ((dec_erase s)\<lparr>crc_'' := 0\<rparr>)"
    by simp
  then have "doe t = doe s"
    by (simp add: doe_def out_erase_def dec_erase_def)
  then show "gfr s t"
    by (simp add: gfr_def ble_def)
qed

lemma dec_frame_gfr: "dec_frame s t \<Longrightarrow> gfr s t"
  by (rule gfr_dec) (simp add: dec_frame_def)

text \<open>Reading input and the header buffer keeps the state between members.\<close>

lemma ust_hd_frame:
  assumes u: "ust cs obs s" and f: "hd_frame s t"
  shows "ust cs obs t"
proof -
  have g: "gfr s t"
    by (rule hd_frame_gfr[OF f])
  have e: "(dec_erase t)\<lparr>crc_'' := 0\<rparr> = (dec_erase s)\<lparr>crc_'' := 0\<rparr>"
    and h: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<and> \<not> in_buf (hdr_'' s) 13 p \<longrightarrow> heap_w8 t p = heap_w8 s p"
    using f by (simp_all add: hd_frame_def)
  have sel: "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
    "bytes_out_'' t = bytes_out_'' s"
    using arg_cong[OF e, of gz_dst_len_''] arg_cong[OF e, of gz_dst_overflow_''] arg_cong[OF e, of bytes_out_'']
    by (simp_all add: dec_erase_def)
  have m: "mem_ok s" and hd: "hdr_ok cs s" and dh: "\<forall>j<13. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (hdr_'' s +\<^sub>p int j)"
    and cap: "length obs \<le> unat (dst_cap_'' s)" and dv: "\<forall>j<length obs. heap_w8 s (dst_'' s +\<^sub>p int j) = obs ! j"
    using u by (simp_all add: ust_def)
  have din: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
    using m by (simp add: mem_ok_def)
  have hv: "heap_w8 t (dst_'' s +\<^sub>p int j) = obs ! j" if "j < length obs" for j
  proof -
    have "j < unat (dst_cap_'' s)"
      using that cap by simp
    then have "\<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)" "\<not> in_buf (hdr_'' s) 13 (dst_'' s +\<^sub>p int j)"
      using din not_in_buf_swap[OF dh] by simp_all
    then show ?thesis
      using h dv that by simp
  qed
  show ?thesis
    using u hv sel mem_ok_gfr[OF g] hdr_ok_gfr[OF g] gfr_pool[OF g] gfr_ctabs[OF g] gfr_sel[OF g]
    unfolding ust_def by simp
qed

lemma ust_dec_frame:
  assumes u: "ust cs obs s" and f: "dec_frame s t"
  shows "ust cs obs t"
proof -
  have "hd_frame s t"
    using f by (auto simp: hd_frame_def dec_frame_def)
  then show ?thesis
    by (rule ust_hd_frame[OF u])
qed

text \<open>The state after the DEFLATE stream of a member with the output \<open>out\<close>.\<close>

lemma ust_after:
  assumes u: "ust cs obs s" and m: "mem_ok t" and g: "gfr s t"
    and l: "unat (gz_dst_len_'' t) = length obs + length out"
    and d: "\<forall>j<length obs + length out. heap_w8 t (dst_'' s +\<^sub>p int j) = (obs @ out) ! j"
    and o: "gz_dst_overflow_'' t = 0" and b: "sint (bytes_out_'' t) = int (length obs + length out)"
    and r: "length obs + length out \<le> unat (dst_cap_'' s)"
  shows "ust cs (obs @ out) t"
  using u m l d o b r mem_ok_gfr[OF g] hdr_ok_gfr[OF g] gfr_pool[OF g] gfr_ctabs[OF g] gfr_sel[OF g]
  unfolding ust_def by simp

subsection \<open>\<open>unzip_member\<close> on a valid member\<close>

theorem unzip_member'_correct:
  fixes s :: lifted_globals
  assumes rd: "rd_ok cs h s" and us: "ust cs obs s"
    and mb: "member_body cs h = Some (out, e)" and room: "length obs + length out \<le> unat (dst_cap_'' s)"
  shows "unzip_member' \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> rd_ok cs e t \<and> ust cs (obs @ out) t \<and> gfr s t\<rbrace>"
proof -
  obtain ts iE where ibk: "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)"
    and lz: "lz_decode ts [] = Some out" and tl: "(iE + 7) div 8 + 8 \<le> length cs"
    and tc: "take 4 (drop ((iE + 7) div 8) cs) = le32 (crc32 out)"
    and tn: "take 4 (drop ((iE + 7) div 8 + 4) cs) = le32 (word_of_nat (length out))"
    and ee: "e = (iE + 7) div 8 + 8"
    by (rule member_body_SomeE[OF mb])
  have h8: "8 * h \<le> iE"
    using inflate_blocks_pos[OF ibk] by simp
  have m: "mem_ok s" and pv: "pool_valid s" and ct: "ctabs_ok s" and hd: "hdr_ok cs s"
    and lob: "length obs \<le> unat (dst_cap_'' s)" and dl: "unat (gz_dst_len_'' s) = length obs"
    and dv: "\<forall>j<length obs. heap_w8 s (dst_'' s +\<^sub>p int j) = obs ! j" and ov: "gz_dst_overflow_'' s = 0"
    and bo: "sint (bytes_out_'' s) = int (length obs)"
    using us by (simp_all add: ust_def)
  have cap62: "unat (dst_cap_'' s) \<le> 2 ^ 62"
    using m by (simp add: mem_ok_def)
  define T where "T = s\<lparr>crc_'' := 0\<rparr>"
  have sokT: "src_ok cs T" and ibT: "inb_ok cs h T"
    using rd by (simp_all add: rd_ok_def T_def)
  have init: "dec_state cs obs (8 * h) [] (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    unfolding dec_state_def
  proof (intro conjI)
    show "dec_ok cs (8 * h) (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      using sokT ibT by (simp add: dec_ok_def la_def buf_ok_def pbits_def)
    show "out_ok obs [] (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      using dl dv ov bo lob by (simp add: out_ok_def out_raw_def out_hist_def T_def crc_of_Nil)
    show "mem_ok (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      using m by (simp add: mem_ok_def valid_buf_def T_def)
  qed
  have pvT: "pool_valid T"
    using pv by (simp add: pool_valid_def T_def)
  have ctT: "ctabs_ok T"
    using ct by (simp add: ctabs_ok_def tab16_def T_def)
  have roomT: "length obs + length out \<le> unat (dst_cap_'' T)"
    using room by (simp add: T_def)
  have qlT: "(iE + 7) div 8 + 3 \<le> length cs"
    using tl by simp
  show ?thesis
    unfolding unzip_member'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF updcrc_null])
    apply clarsimp
    apply (fold T_def)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF gzip_inflate'_correct[OF init pvT ibk lz roomT ctT qlT]])
    apply clarsimp
    apply (rule runs_to_condition)
    subgoal premises w for buf0 ta
    proof -
      have "src_eof_'' ta = 0"
        using w tl by (intro rd_ok_eof0[of cs "(iE + 7) div 8"]) (simp_all add: T_def)
      then show ?thesis using w by simp
    qed
    apply runs_to_vcg
    subgoal using bo room cap62 by (simp add: T_def LONG_MAX_def)
    subgoal using bo room cap62 by (simp add: T_def LONG_MAX_def)
    subgoal premises w for buf0 ta
    proof -
      define q where "q = (iE + 7) div 8"
      have rdq: "rd_ok cs q ta" and mta: "mem_ok ta" and dta: "dst_'' ta = dst_'' s" and cta: "dst_cap_'' ta = dst_cap_'' s"
        and lta: "unat (gz_dst_len_'' ta) = length obs + length out" and ova: "gz_dst_overflow_'' ta = 0"
        and hta: "\<forall>j<length obs + length out. heap_w8 ta (dst_'' s +\<^sub>p int j) = (obs @ out) ! j"
        and bta: "sint (bytes_out_'' ta) = int (length obs + length out)" and cra: "crc_of (crc_'' ta) out"
        and gta: "gfr s ta"
        using w by (simp_all add: q_def T_def)
      have uta: "ust cs (obs @ out) ta"
        by (rule ust_after[OF us mta gta lta hta ova bta room])
      have q8: "q + 8 \<le> length cs"
        using tl by (simp add: q_def)
      have crc: "crc_'' ta = ulg_of_u32 (crc32 out)"
        using crc_of_crc32[OF cra] .
      have lenv: "sint (bytes_out_'' ta) - sint (bytes_out_'' s) = int (length out)"
        using bta bo by simp
      show ?thesis
        apply (rule runs_to_weaken[OF trailer_loop[OF rdq q8]])
        apply clarsimp
        subgoal premises z for tb buf
        proof -
          have b: "\<forall>j<8. buf.[j] = cs ! (q + j)" and fz: "dec_frame ta tb" and rdb: "rd_ok cs (q + 8) tb"
            using z by simp_all
          have e0b: "src_eof_'' tb = 0"
            using rdb q8 by (intro rd_ok_eof0[of cs "q + 8"]) simp_all
          note tcq = trailer_check[OF b q8 tc[folded q_def] tn[folded q_def]]
          have utb: "ust cs (obs @ out) tb"
            by (rule ust_dec_frame[OF uta fz])
          have gtb: "gfr s tb"
            by (rule gfr_trans[OF gta dec_frame_gfr[OF fz]])
          have rde: "rd_ok cs e tb"
            using rdb by (simp add: ee q_def)
          have bs: "buf.[0] = cs ! q" "buf.[Suc 0] = cs ! Suc q" "buf.[2] = cs ! Suc (Suc q)"
              "buf.[3] = cs ! (q + 3)" "buf.[4] = cs ! (q + 4)" "buf.[5] = cs ! (q + 5)"
              "buf.[6] = cs ! (q + 6)" "buf.[7] = cs ! (q + 7)"
            using b by (simp_all add: numeral_eq_Suc)
          have tcs: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! q) || (UCAST(8 \<rightarrow> 32 signed) (cs ! Suc q) << 8)) ||
              (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! Suc (Suc q)) || (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 3)) << 8)) << 16) =
              ulg_of_u32 (crc32 out)"
              "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 4)) || (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 5)) << 8)) ||
              (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 6)) || (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 7)) << 8)) << 16))
              (sint (bytes_out_'' ta) - sint (bytes_out_'' s))"
            using tcq len_eq_of_nat[of "length out"] lenv unfolding bs by simp_all
          have u: "unat (cs ! (q + 3)) < 8388608" "unat (cs ! Suc q) < 8388608"
              "unat (cs ! (q + 7)) < 8388608" "unat (cs ! (q + 5)) < 8388608"
            using unat_lt2p[of "cs ! (q + 3)"] unat_lt2p[of "cs ! Suc q"] unat_lt2p[of "cs ! (q + 7)"]
              unat_lt2p[of "cs ! (q + 5)"] by simp_all
          show ?thesis
            apply runs_to_vcg
            using tcs u crc e0b apply (simp_all add: getcrc'_def)
            apply (rule runs_to_condition)
            subgoal using e0b by simp
            apply runs_to_vcg
            using rde utb gtb by simp_all
        qed
        done
    qed
    done
qed

subsection \<open>\<open>unzip_member\<close> on any input\<close>

theorem unzip_member'_total:
  fixes s :: lifted_globals
  assumes rd: "rd_ok cs h s" and e0: "src_eof_'' s = 0" and us: "ust cs obs s"
    and bud: "length obs + 258 * (8 * length cs + 2 ^ 20 - 8 * h) \<le> unat (dst_cap_'' s)"
  shows "unzip_member' \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<longrightarrow> member_body cs h \<noteq> None\<rbrace>"
proof -
  have m: "mem_ok s" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and lob: "length obs \<le> unat (dst_cap_'' s)" and dl: "unat (gz_dst_len_'' s) = length obs"
    and dv: "\<forall>j<length obs. heap_w8 s (dst_'' s +\<^sub>p int j) = obs ! j" and ov: "gz_dst_overflow_'' s = 0"
    and bo: "sint (bytes_out_'' s) = int (length obs)"
    using us by (simp_all add: ust_def)
  have cap62: "unat (dst_cap_'' s) \<le> 2 ^ 62"
    using m by (simp add: mem_ok_def)
  define T where "T = s\<lparr>crc_'' := 0\<rparr>"
  have sokT: "src_ok cs T" and ibT: "inb_ok cs h T"
    using rd by (simp_all add: rd_ok_def T_def)
  have init: "dec_state cs obs (8 * h) [] (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    unfolding dec_state_def
  proof (intro conjI)
    show "dec_ok cs (8 * h) (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      using sokT ibT by (simp add: dec_ok_def la_def buf_ok_def pbits_def)
    show "out_ok obs [] (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      using dl dv ov bo lob by (simp add: out_ok_def out_raw_def out_hist_def T_def crc_of_Nil)
    show "mem_ok (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      using m by (simp add: mem_ok_def valid_buf_def T_def)
  qed
  have pvT: "pool_valid T"
    using pv by (simp add: pool_valid_def T_def)
  have ctT: "ctabs_ok T"
    using ct by (simp add: ctabs_ok_def tab16_def T_def)
  have e0T: "src_eof_'' T = 0"
    using e0 by (simp add: T_def)
  have RL: "8 * length cs + 2 ^ 20 \<le> 8 * length cs + 2 ^ 20"
    by simp
  have budT: "length obs + 258 * (8 * length cs + 2 ^ 20 - 8 * h) \<le> unat (dst_cap_'' T)"
    using bud by (simp add: T_def)
  show ?thesis
    unfolding unzip_member'_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF updcrc_null])
    apply clarsimp
    apply (fold T_def)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF gzip_inflate_total[OF init e0T pvT ctT RL budT]])
    subgoal premises w for buf0 ri ta
    proof -
      from res_unit_ex[of ri] obtain rs where rr: "ri = Result rs" ..
      show ?thesis
        unfolding rr
        apply (simp only: case_exception_or_result_Result)
        subgoal
        proof (cases "src_eof_'' ta \<noteq> 0 \<or> rs \<noteq> 0")
          case True
          show ?thesis
            apply (rule runs_to_condition)
            subgoal by runs_to_vcg
            apply (rule runs_to_condition)
            subgoal by runs_to_vcg
            using True by simp
        next
          case False
          have eA: "src_eof_'' ta = 0" and rs0: "rs = 0"
            using False by simp_all
          obtain ts iE out where ibk: "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)"
            and lz: "lz_decode ts [] = Some out"
            and bu: "length obs + length out + 258 * (8 * length cs + 2 ^ 20 - iE) \<le> unat (dst_cap_'' T)"
            and rdq: "rd_ok cs ((iE + 7) div 8) ta"
            and bta: "sint (bytes_out_'' ta) = int (length obs + length out)" and cra: "crc_of (crc_'' ta) out"
            using w rr eA rs0 by auto
          define q where "q = (iE + 7) div 8"
          have rdq': "rd_ok cs q ta"
            using rdq by (simp add: q_def)
          have roomo: "length obs + length out \<le> unat (dst_cap_'' s)"
            using bu by (simp add: T_def)
          have crc: "crc_'' ta = ulg_of_u32 (crc32 out)"
            using crc_of_crc32[OF cra] .
          have lenv: "sint (bytes_out_'' ta) - sint (bytes_out_'' s) = int (length out)"
            using bta bo by simp
          show ?thesis
            apply (rule runs_to_condition)
            subgoal using eA by simp
            apply (rule runs_to_condition)
            subgoal using rs0 by simp
            apply runs_to_vcg
            subgoal using bo roomo cap62 bta by (simp add: LONG_MAX_def)
            subgoal using bo roomo cap62 bta by (simp add: LONG_MAX_def)
            apply (rule runs_to_weaken[OF trailer_loopT[OF rdq']])
            apply clarsimp
            subgoal premises z for tb buf
            proof -
              have pb: "\<forall>j<8. buf.[j] = pbyte8 cs (q + j)" and rdb: "rd_ok cs (q + 8) tb"
                using z by simp_all
              show ?thesis
              proof (cases "src_eof_'' tb = 0")
                case False
                show ?thesis
                  apply (intro conjI impI)
                   apply (rule runs_to_condition)
                    apply runs_to_vcg
                   using False apply simp
                  apply (rule runs_to_condition)
                   apply runs_to_vcg
                  using False by simp
              next
                case True
                have ql: "q + 8 \<le> length cs"
                  using rdb True by (simp add: rd_ok_def inb_ok_def eof_ok_def not_less)
                have b: "\<forall>j<8. buf.[j] = cs ! (q + j)"
                  using pb ql by (simp add: pbyte8_def)
                have bk: "buf.[0] = pbyte8 cs q" "buf.[Suc 0] = pbyte8 cs (Suc q)" "buf.[2] = pbyte8 cs (Suc (Suc q))"
                  "buf.[3] = pbyte8 cs (q + 3)" "buf.[4] = pbyte8 cs (q + 4)" "buf.[5] = pbyte8 cs (q + 5)"
                  "buf.[6] = pbyte8 cs (q + 6)" "buf.[7] = pbyte8 cs (q + 7)"
                  using pb[rule_format, of 0] pb[rule_format, of 1] pb[rule_format, of 2] pb[rule_format, of 3]
                    pb[rule_format, of 4] pb[rule_format, of 5] pb[rule_format, of 6] pb[rule_format, of 7]
                  by simp_all
                note TC = trailer_conv[OF b ql, unfolded bk]
                have u: "unat (pbyte8 cs k) < 8388608" for k
                  using unat_lt2p[of "pbyte8 cs k"] by simp
                have fin: "member_body cs h \<noteq> None"
                  if c1: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs q) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc q)) << 8)) ||
                      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc (Suc q))) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 3)) << 8)) << 16) =
                      ulg_of_u32 (crc32 out)"
                    and c2: "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 4)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 5)) << 8)) ||
                      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 6)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 7)) << 8)) << 16))
                      (int (length out))"
                proof -
                  have tc: "take 4 (drop q cs) = le32 (crc32 out)" "take 4 (drop (q + 4) cs) = le32 (word_of_nat (length out))"
                    using TC[OF c1 c2] by simp_all
                  have "member_body cs h = Some (out, q + 8)"
                    unfolding member_body_def using ibk lz tc ql by (simp add: q_def trailer_ok_def)
                  then show ?thesis
                    by simp
                qed
                show ?thesis
                  apply (intro conjI impI)
                   apply (rule runs_to_condition)
                    apply runs_to_vcg
                   using True apply simp
                   apply runs_to_vcg
                       apply (simp_all add: u)
                  apply (rule runs_to_condition)
                   apply runs_to_vcg
                  using True apply simp
                  apply runs_to_vcg
                      apply (simp_all add: u)?
                  subgoal premises g
                  proof -
                    have c1: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs q) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc q)) << 8)) ||
                        (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc (Suc q))) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 3)) << 8)) << 16) =
                        ulg_of_u32 (crc32 out)"
                      using g crc by (simp add: getcrc'_def)
                    have c2: "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 4)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 5)) << 8)) ||
                        (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 6)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 7)) << 8)) << 16))
                        (int (length out))"
                    proof -
                      have "bytes_out_'' ta - bytes_out_'' s = of_int (sint (bytes_out_'' ta) - sint (bytes_out_'' s))"
                        by (simp only: of_int_diff of_int_sint)
                      also have "\<dots> = of_nat (length out)"
                        using lenv by simp
                      finally show ?thesis
                        using g lenv by simp
                    qed
                    show ?thesis
                      using fin[OF c1 c2] by auto
                  qed
                  done
              qed
            qed
            done
        qed
        done
    qed
    done
qed

text \<open>Both together: \<open>unzip_member\<close> succeeds exactly on a valid member.\<close>

corollary unzip_member'_iff:
  fixes s :: lifted_globals
  assumes rd: "rd_ok cs h s" and e0: "src_eof_'' s = 0" and us: "ust cs obs s"
    and bud: "member_body cs h = None \<Longrightarrow> length obs + 258 * (8 * length cs + 2 ^ 20 - 8 * h) \<le> unat (dst_cap_'' s)"
    and room: "\<And>out e. member_body cs h = Some (out, e) \<Longrightarrow> length obs + length out \<le> unat (dst_cap_'' s)"
  shows "unzip_member' \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<longleftrightarrow> member_body cs h \<noteq> None) \<and>
    (\<forall>out e. member_body cs h = Some (out, e) \<longrightarrow> rd_ok cs e t \<and> ust cs (obs @ out) t \<and> gfr s t)\<rbrace>"
proof (cases "member_body cs h")
  case None
  show ?thesis
    by (rule runs_to_weaken[OF unzip_member'_total[OF rd e0 us bud[OF None]]]) (use None in simp)
next
  case (Some x)
  obtain out e where x: "x = (out, e)"
    by (cases x)
  show ?thesis
    by (rule runs_to_weaken[OF unzip_member'_correct[OF rd us Some[unfolded x] room[OF Some[unfolded x]]]])
      (use Some x in simp)
qed

end

end
