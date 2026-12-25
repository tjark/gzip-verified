theory Zip_Deflate_Fast
  imports Zip_Deflate_Fast_Body
begin

method_setup timed2 = \<open>Scan.lift Parse.nat -- Method.text_closure >> (fn (n, text) => fn ctxt => fn facts => fn cst =>
  Timeout.apply (seconds (Real.fromInt n)) (fn () => Seq.of_list (Seq.list_of (Seq.take 1 (Method.evaluate_runtime text ctxt facts cst)))) ())\<close>

lemma lz_decode_snoc:
  "lz_decode ts os = Some x \<Longrightarrow> lz_decode (ts @ [tk]) os = lz_decode [tk] x"
proof (induction ts os rule: lz_decode.induct)
  case (1 out)
  then show ?case by simp
next
  case (2 b ts out)
  then show ?case by simp
next
  case (3 l d ts out)
  then show ?case by (simp split: if_splits)
qed

context zip_pre
begin

lemma ins_ok_S_mono: "ins_ok s I S E \<Longrightarrow> S \<le> S' \<Longrightarrow> ins_ok s I S' E"
  unfolding ins_ok_def by auto

section \<open>Frame of \<open>ct_tally\<close>\<close>

lemma lz_erase_rs:
  assumes "lz_erase t = lz_erase s"
  shows "rsync_'' t = rsync_'' s"
proof -
  have "rsync_'' (lz_erase t) = rsync_'' (lz_erase s)" using assms by (rule arg_cong)
  then show ?thesis by (simp add: lz_erase_def lzx_erase_def fr_erase_def)
qed

lemma tl_erase_rs:
  assumes "tl_erase t = tl_erase s"
  shows "rsync_'' t = rsync_'' s"
proof -
  have "rsync_'' (tl_erase t) = rsync_'' (tl_erase s)" using assms by (rule arg_cong)
  then show ?thesis by (simp add: tl_erase_def)
qed

lemma tl_frame:
  fixes t t1 :: lifted_globals
  assumes te: "tl_erase t1 = tl_erase t" and m: "mem_inv inp t"
    and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 t1 p = heap_w8 t p"
    and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 t1 p = heap_w16 t p"
    and bs1: "blk_st t1"
  shows "mem_inv inp t1" "\<forall>i < 65536. wb t1 i = wb t i" "\<forall>i < 65536. pv t1 i = pv t i"
    "strstart_'' t1 = strstart_'' t" "lookahead_'' t1 = lookahead_'' t" "eofile_'' t1 = eofile_'' t"
    "src_pos_'' t1 = src_pos_'' t" "block_start_'' t1 = block_start_'' t" "ins_h_'' t1 = ins_h_'' t"
    "match_start_'' t1 = match_start_'' t" "prev_length_'' t1 = prev_length_'' t"
    "compressed_len_'' t1 = compressed_len_'' t" "window_'' t1 = window_'' t" "prev_'' t1 = prev_'' t"
    "bw_ok B t \<Longrightarrow> bw_ok B t1"
proof -
  let ?f = "\<lambda>y. (window_'' y, prev_'' y, src_'' y, src_len_'' y, inbuf_'' y, d_buf_'' y, outbuf_'' y, dst_'' y,
     dst_cap_'' y, outcnt_'' y, gz_dst_len_'' y, gz_dst_overflow_'' y, bi_buf_'' y, bi_valid_'' y, compressed_len_'' y,
     strstart_'' y, lookahead_'' y, eofile_'' y, src_pos_'' y, block_start_'' y, ins_h_'' y, match_start_'' y,
     prev_length_'' y)"
  have "?f (tl_erase t1) = ?f (tl_erase t)"
    using te by simp
  then have q: "?f t1 = ?f t"
    by (simp add: tl_erase_def)
  then show "strstart_'' t1 = strstart_'' t" "lookahead_'' t1 = lookahead_'' t" "eofile_'' t1 = eofile_'' t"
    "src_pos_'' t1 = src_pos_'' t" "block_start_'' t1 = block_start_'' t" "ins_h_'' t1 = ins_h_'' t"
    "match_start_'' t1 = match_start_'' t" "prev_length_'' t1 = prev_length_'' t"
    "compressed_len_'' t1 = compressed_len_'' t" "window_'' t1 = window_'' t" "prev_'' t1 = prev_'' t"
    by simp_all
  have qq: "window_'' t1 = window_'' t" "prev_'' t1 = prev_'' t" "src_'' t1 = src_'' t" "src_len_'' t1 = src_len_'' t"
    "inbuf_'' t1 = inbuf_'' t" "d_buf_'' t1 = d_buf_'' t" "outbuf_'' t1 = outbuf_'' t" "dst_'' t1 = dst_'' t"
    "dst_cap_'' t1 = dst_cap_'' t" "outcnt_'' t1 = outcnt_'' t" "gz_dst_len_'' t1 = gz_dst_len_'' t"
    "gz_dst_overflow_'' t1 = gz_dst_overflow_'' t" "bi_buf_'' t1 = bi_buf_'' t" "bi_valid_'' t1 = bi_valid_'' t"
    using q by simp_all
  have v: "(\<lambda>p. IS_VALID(8 word) (tl_erase t1) p) = (\<lambda>p. IS_VALID(8 word) (tl_erase t) p)"
    "(\<lambda>p. IS_VALID(16 word) (tl_erase t1) p) = (\<lambda>p. IS_VALID(16 word) (tl_erase t) p)"
    using te by simp_all
  then have vv: "\<And>p. IS_VALID(8 word) t1 p = IS_VALID(8 word) t p" "\<And>p. IS_VALID(16 word) t1 p = IS_VALID(16 word) t p"
    by (simp_all add: tl_erase_def fun_eq_iff)
  have mi: "\<forall>j < 65536. \<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j)"
    "\<forall>k < length inp. \<not> in_buf (inbuf_'' t) 32768 (src_'' t +\<^sub>p int k)"
    "\<forall>j < 65536. \<forall>k < 32768. prev_'' t +\<^sub>p int j \<noteq> d_buf_'' t +\<^sub>p int k"
    "bytes_at t (src_'' t) inp" "buf_mem t"
    using m unfolding mem_inv_def by blast+
  have nib: "\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k" if "\<not> in_buf (inbuf_'' t) 32768 p" for p
    using that unfolding in_buf_def by blast
  show "\<forall>i < 65536. wb t1 i = wb t i"
  proof (intro allI impI)
    fix i :: nat
    assume "i < 65536"
    then have "\<forall>k < 32768. window_'' t +\<^sub>p int i \<noteq> inbuf_'' t +\<^sub>p int k"
      using nib mi(1) by blast
    then show "wb t1 i = wb t i"
      unfolding wb_def qq using h8 by blast
  qed
  show "\<forall>i < 65536. pv t1 i = pv t i"
  proof (intro allI impI)
    fix i :: nat
    assume "i < 65536"
    then have "\<forall>k < 32768. prev_'' t +\<^sub>p int i \<noteq> d_buf_'' t +\<^sub>p int k"
      using mi(3) by blast
    then show "pv t1 i = pv t i"
      unfolding pv_def qq using h16 by simp
  qed
  have bm: "buf_mem t"
    using mi(5) .
  have h_out: "\<forall>j < 32768. heap_w8 t1 (outbuf_'' t +\<^sub>p int j) = heap_w8 t (outbuf_'' t +\<^sub>p int j)"
  proof (intro allI impI)
    fix j :: nat
    assume j: "j < 32768"
    have "\<forall>k < 32768. outbuf_'' t +\<^sub>p int j \<noteq> inbuf_'' t +\<^sub>p int k"
      using bm j unfolding buf_mem_def in_buf_def by metis
    then show "heap_w8 t1 (outbuf_'' t +\<^sub>p int j) = heap_w8 t (outbuf_'' t +\<^sub>p int j)"
      using h8 by blast
  qed
  have h_dst: "\<forall>j < unat (dst_cap_'' t). heap_w8 t1 (dst_'' t +\<^sub>p int j) = heap_w8 t (dst_'' t +\<^sub>p int j)"
  proof (intro allI impI)
    fix j :: nat
    assume j: "j < unat (dst_cap_'' t)"
    have "\<forall>k < 32768. dst_'' t +\<^sub>p int j \<noteq> inbuf_'' t +\<^sub>p int k"
      using bm j unfolding buf_mem_def in_buf_def by metis
    then show "heap_w8 t1 (dst_'' t +\<^sub>p int j) = heap_w8 t (dst_'' t +\<^sub>p int j)"
      using h8 by blast
  qed
  show "bw_ok B t \<Longrightarrow> bw_ok B t1"
    using bw_ok_local[OF _ qq(7-14) h_out h_dst] by simp
  show "mem_inv inp t1"
  proof -
    have "\<forall>k < length inp. heap_w8 t1 (src_'' t +\<^sub>p int k) = heap_w8 t (src_'' t +\<^sub>p int k)"
      using nib mi(2) h8 by blast
    then have "bytes_at t1 (src_'' t1) inp"
      using mi(4) vv(1) qq(3) unfolding bytes_at_def by simp
    moreover have "omem_ok t1 = omem_ok t"
      unfolding omem_ok_def valid_buf_def qq vv ..
    moreover have "buf_mem t1"
      using bs1 unfolding blk_st_def by blast
    ultimately show ?thesis
      using m unfolding mem_inv_def qq vv by simp
  qed
qed

section \<open>Token steps\<close>

lemma sint_dist:
  fixes a b :: "32 word"
  assumes le: "unat b \<le> unat a" and lt: "unat a < 2 ^ 31"
  shows "sint (UCAST(32 \<rightarrow> 32 signed) a - UCAST(32 \<rightarrow> 32 signed) b) = int (unat a - unat b)"
proof -
  define A where "A = UCAST(32 \<rightarrow> 32 signed) a"
  define B where "B = UCAST(32 \<rightarrow> 32 signed) b"
  have ua: "unat A = unat a" and ub: "unat B = unat b"
    unfolding A_def B_def by (simp_all add: unat_ucast_up_simp is_up_def)
  have BA: "B \<le> A"
    using le by (simp add: word_le_nat_alt ua ub)
  have u: "unat (A - B) = unat a - unat b"
    using unat_sub[OF BA] ua ub by simp
  have "A - B < 2 ^ 31"
    using u lt by (simp add: word_less_nat_alt)
  then have "\<not> msb (A - B)"
    by (intro not_msb_from_less) simp
  then have "sint (A - B) = uint (A - B)"
    by (rule sint_eq_uint)
  also have "\<dots> = int (unat (A - B))"
    by (rule uint_nat)
  finally have "sint (A - B) = int (unat a - unat b)"
    unfolding u .
  then show ?thesis
    unfolding A_def B_def .
qed

lemma dec_lit:
  assumes "p < length xs"
  shows "lz_decode [Lit (xs ! p)] (take p xs) = Some (take (p + 1) xs)"
  using assms by (simp add: take_Suc_conv_app_nth)

lemma dec_copy:
  assumes "0 < d" "d \<le> p" "p + n \<le> length xs" "\<And>k. k < n \<Longrightarrow> xs ! (p + k) = xs ! (p - d + k)"
  shows "lz_decode [Copy n d] (take p xs) = Some (take (p + n) xs)"
proof -
  have "length (take p xs) = p"
    using assms(3) by simp
  then show ?thesis
    using lz_copy_take[OF assms] assms(1,2) by simp
qed

lemma tok_inv_step:
  fixes t t1 :: lifted_globals
  assumes tk: "tok_inv inp off bl t" and bs: "blk_st t1" and ct: "cur_toks t1 = cur_toks t @ [tk0]"
    and b: "block_start_'' t1 = block_start_'' t" and S1: "unat (strstart_'' t1) = unat (strstart_'' t) + n"
    and n: "1 \<le> n" "n \<le> 258"
    and dec: "lz_decode [tk0] (take (off + unat (strstart_'' t)) inp) = Some (take (off + unat (strstart_'' t) + n) inp)"
    and rs: "rsync_'' t1 = rsync_'' t"
  shows "tok_inv inp off bl t1"
proof -
  have a: "sint (block_start_'' t) \<le> int (unat (strstart_'' t))" "0 \<le> int off + sint (block_start_'' t)"
    "int (length (cur_toks t)) \<le> int (unat (strstart_'' t)) - sint (block_start_'' t)"
    "int (unat (strstart_'' t)) - sint (block_start_'' t) \<le> 258 * int (length (cur_toks t))"
    "lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' t))) inp)"
    "lz_decode (cur_toks t) (take (nat (int off + sint (block_start_'' t))) inp) = Some (take (off + unat (strstart_'' t)) inp)"
    "\<forall>b \<in> set bl. blk_ok b" "nblk_ok (rsync_'' t) (length inp) bl (nat (int off + sint (block_start_'' t)))"
    using tk unfolding tok_inv_def by blast+
  have d2: "lz_decode (cur_toks t1) (take (nat (int off + sint (block_start_'' t))) inp) =
      Some (take (off + unat (strstart_'' t) + n) inp)"
    unfolding ct using lz_decode_snoc[OF a(6)] dec by simp
  show ?thesis
    unfolding tok_inv_def b S1 rs
    using bs a d2 n by (simp add: ct add.assoc)
qed

lemma heap_upd_lz [simp]:
  fixes y :: lifted_globals
  shows "heap_w8 (strstart_''_update f y) = heap_w8 y" "heap_w16 (strstart_''_update f y) = heap_w16 y"
    "heap_w8 (lookahead_''_update f y) = heap_w8 y" "heap_w16 (lookahead_''_update f y) = heap_w16 y"
    "heap_w8 (ins_h_''_update f y) = heap_w8 y" "heap_w16 (ins_h_''_update f y) = heap_w16 y"
    "heap_w8 (match_start_''_update f y) = heap_w8 y" "heap_w16 (match_start_''_update f y) = heap_w16 y"
    "heap_w8 (block_start_''_update g y) = heap_w8 y" "heap_w16 (block_start_''_update g y) = heap_w16 y"
  by simp_all

lemma lz_erase_upd [simp]:
  fixes y :: lifted_globals
  shows
  "lz_erase (strstart_''_update f y) = lz_erase y" "lz_erase (lookahead_''_update f y) = lz_erase y"
  "lz_erase (ins_h_''_update f y) = lz_erase y" "lz_erase (match_start_''_update f y) = lz_erase y"
  "lz_erase (block_start_''_update g y) = lz_erase y"
  by (simp_all add: lz_erase_def lzx_erase_def fr_erase_def in_win_def in_prev_def cong: if_cong)

lemma wb_upd [simp]:
  fixes y :: lifted_globals
  shows
  "wb (strstart_''_update f y) = wb y" "wb (lookahead_''_update f y) = wb y"
  "wb (ins_h_''_update f y) = wb y" "wb (match_start_''_update f y) = wb y"
  "wb (block_start_''_update g y) = wb y"
  by (simp_all add: wb_def fun_eq_iff)

lemma pv_upd [simp]:
  fixes y :: lifted_globals
  shows
  "pv (strstart_''_update f y) = pv y" "pv (lookahead_''_update f y) = pv y"
  "pv (ins_h_''_update f y) = pv y" "pv (match_start_''_update f y) = pv y"
  "pv (block_start_''_update g y) = pv y"
  by (simp_all add: pv_def fun_eq_iff)

lemma hsh_wb: "wb t = wb s \<Longrightarrow> hsh t = hsh s"
  unfolding hsh_def[abs_def] by simp

definition ins_res :: "lifted_globals \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ins_res u J E t \<longleftrightarrow> lz_erase t = lz_erase u \<and> wb t = wb u \<and>
     unat (strstart_'' t) = unat (strstart_'' u) + 1 \<and> lookahead_'' t = lookahead_'' u \<and>
     eofile_'' t = eofile_'' u \<and> block_start_'' t = block_start_'' u \<and> src_pos_'' t = src_pos_'' u \<and>
     match_start_'' t = match_start_'' u \<and> ins_h_'' t = hsh t (unat (strstart_'' t)) \<and>
     ins_ok t (insert (unat (strstart_'' t)) J) (unat (strstart_'' t) + 1) E \<and>
     rsync_chunk_end_'' t = rsync_chunk_end_'' u"

lemma ins_step:
  fixes u :: lifted_globals
  defines "S \<equiv> unat (strstart_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and S3: "S + 3 < 65536" and ihs: "ins_h_'' u = hsh u S" and ok: "ins_ok u J (S + 1) E" and S4: "S + 4 \<le> E"
  shows "(do { modify (strstart_''_update (\<lambda>a. a + 1)); df_ins }) \<bullet> u \<lbrace>\<lambda>r t. (\<exists>hh. r = Result hh) \<and> ins_res u J E t\<rbrace>"
proof -
  define u1 where "u1 = strstart_''_update (\<lambda>a. a + 1) u"
  have S1: "unat (strstart_'' u1) = S + 1"
    unfolding u1_def S_def using S3 by (simp add: unat_inc S_def)
  have v8': "\<forall>j < 65536. IS_VALID(8 word) u1 (window_'' u1 +\<^sub>p int j)"
    and v16': "\<forall>j < 65536. IS_VALID(16 word) u1 (prev_'' u1 +\<^sub>p int j)"
    using v8 v16 unfolding u1_def by simp_all
  have S2: "unat (strstart_'' u1) + 2 < 65536"
    using S1 S3 by simp
  have ih1: "ins_h_'' u1 = upd_h (upd_h (upd_h 0 (wb u1 S)) (wb u1 (unat (strstart_'' u1)))) (wb u1 (unat (strstart_'' u1) + 1))"
    unfolding S1 using ihs unfolding u1_def by (simp add: hsh_def hash3_def add.assoc)
  have ok1: "ins_ok u1 J (S + 1) E"
    using ok unfolding u1_def ins_ok_def hsh_def[abs_def] by simp
  show ?thesis
    apply runs_to_vcg
    apply (fold u1_def)
    apply (rule runs_to_weaken[OF df_ins_correct[OF v8' v16' S2 ih1]])
    subgoal premises p for r t
    proof -
      obtain hh where r: "r = Result hh" and ip: "ins_post u1 hh t"
        using p by blast
      define H where "H = hsh u1 (S + 1)"
      have q: "ins_h_'' t = H" "\<forall>i < 65536. pv t i = (if i = 32768 + unat H then S + 1 else if i = (S + 1) mod 32768
            then pv u1 (32768 + unat H) else pv u1 i)"
        "lz_erase t = lz_erase u1" "wb t = wb u1" "strstart_'' t = strstart_'' u1" "lookahead_'' t = lookahead_'' u1"
        "eofile_'' t = eofile_'' u1" "block_start_'' t = block_start_'' u1" "src_pos_'' t = src_pos_'' u1"
        "match_start_'' t = match_start_'' u1"
        using ip unfolding ins_post_def Let_def S1 H_def by blast+
      have ok2: "ins_ok t (insert (S + 1) J) (S + 1 + 1) E"
        by (rule ins_ok_insert[OF ok1 _ _ _ H_def q(2)]) (use S3 S4 q(4) in simp_all)
      have hh: "hsh t = hsh u1"
        by (rule hsh_wb[OF q(4)])
      have ce: "rsync_chunk_end_'' t = rsync_chunk_end_'' u1"
        using ip unfolding ins_post_def Let_def by blast
      show ?thesis
        unfolding ins_res_def r using q ok2 hh S1 ce unfolding u1_def H_def by (simp add: S_def)
    qed
    done
qed

lemma ins_ok_upd [simp]:
  fixes y :: lifted_globals
  shows "ins_ok (strstart_''_update f y) = ins_ok y" "ins_ok (lookahead_''_update f y) = ins_ok y"
    "ins_ok (ins_h_''_update f y) = ins_ok y" "ins_ok (match_start_''_update f y) = ins_ok y"
    "ins_ok (block_start_''_update g y) = ins_ok y"
  by (simp_all add: ins_ok_def[abs_def] hsh_def[abs_def])

lemma ins_step_bind:
  fixes u :: lifted_globals and K :: "32 word \<Rightarrow> ('a, lifted_globals) res_monad"
  defines "S \<equiv> unat (strstart_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and S3: "S + 3 < 65536" and ihs: "ins_h_'' u = hsh u S" and ok: "ins_ok u J (S + 1) E" and S4: "S + 4 \<le> E"
    and K: "\<And>hh t. ins_res u J E t \<Longrightarrow> K hh \<bullet> t \<lbrace>Q\<rbrace>"
  shows "(do { modify (strstart_''_update (\<lambda>a. a + 1)); hh \<leftarrow> df_ins; K hh }) \<bullet> u \<lbrace>Q\<rbrace>"
proof -
  have e: "(do { modify (strstart_''_update (\<lambda>a. a + 1)); hh \<leftarrow> df_ins; K hh }) =
      (do { modify (strstart_''_update (\<lambda>a. a + 1)); df_ins }) \<bind> K"
    by (simp add: bind_assoc)
  show ?thesis
    unfolding e
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ins_step[OF v8 v16 S3[unfolded S_def] ihs[unfolded S_def] ok[unfolded S_def] S4[unfolded S_def]]])
    using K by auto
qed

lemma lz_valid:
  fixes t u :: lifted_globals
  assumes "lz_erase t = lz_erase u"
    "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)" "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
  shows "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)" "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
  using assms lz_erase_sel[OF assms(1)] by simp_all

lemma ins_loop:
  fixes u :: lifted_globals and c0 :: "32 word"
  defines "S0 \<equiv> unat (strstart_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and ihs: "ins_h_'' u = hsh u S0" and ok: "ins_ok u J (S0 + 1) E"
    and b1: "S0 + unat c0 + 2 < 65536" and b2: "S0 + unat c0 + 3 \<le> E"
  shows "(whileLoop (\<lambda>ml s. ml \<noteq> 0) (\<lambda>ml. do { modify (strstart_''_update (\<lambda>a. a + 1)); hh \<leftarrow> df_ins; return (ml - 1) }) c0
      :: (32 word, lifted_globals) res_monad) \<bullet> u
    \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>J'. ins_ok t J' (unat (strstart_'' t) + 1) E) \<and> lz_erase t = lz_erase u \<and> wb t = wb u \<and>
      unat (strstart_'' t) = S0 + unat c0 \<and> lookahead_'' t = lookahead_'' u \<and> eofile_'' t = eofile_'' u \<and>
      block_start_'' t = block_start_'' u \<and> src_pos_'' t = src_pos_'' u \<and> match_start_'' t = match_start_'' u \<and>
      ins_h_'' t = hsh t (unat (strstart_'' t))\<rbrace>"
proof -
  define LI where "LI = (\<lambda>(c :: 32 word) (t :: lifted_globals). unat c \<le> unat c0 \<and> unat (strstart_'' t) + unat c = S0 + unat c0 \<and>
     (\<exists>J'. ins_ok t J' (unat (strstart_'' t) + 1) E) \<and> lz_erase t = lz_erase u \<and> wb t = wb u \<and>
     lookahead_'' t = lookahead_'' u \<and> eofile_'' t = eofile_'' u \<and>
     block_start_'' t = block_start_'' u \<and> src_pos_'' t = src_pos_'' u \<and> match_start_'' t = match_start_'' u \<and>
     ins_h_'' t = hsh t (unat (strstart_'' t)))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = LI and R = "measure (\<lambda>(c :: 32 word, t :: lifted_globals). unat c)"])
    subgoal by simp
    subgoal unfolding LI_def using ok ihs unfolding S0_def by auto
    subgoal premises p for c t
    proof -
      have c0: "c = 0"
        using p by simp
      have a: "unat (strstart_'' t) = S0 + unat c0"
        using p(2) unfolding LI_def c0 by simp
      have b: "\<exists>J'. ins_ok t J' (unat (strstart_'' t) + 1) E"
        using p(2) unfolding LI_def by blast
      have c: "lz_erase t = lz_erase u" "wb t = wb u" "lookahead_'' t = lookahead_'' u" "eofile_'' t = eofile_'' u"
        "block_start_'' t = block_start_'' u" "src_pos_'' t = src_pos_'' u" "match_start_'' t = match_start_'' u"
        "ins_h_'' t = hsh t (unat (strstart_'' t))"
        using p(2) unfolding LI_def by blast+
      show ?thesis
        using a b c unfolding c0 by simp
    qed
    subgoal premises p for c t
    proof -
      have cn: "c \<noteq> 0" and li: "LI c t"
        using p by simp_all
      obtain J' where okt: "ins_ok t J' (unat (strstart_'' t) + 1) E"
        using li unfolding LI_def by blast
      have le: "unat c \<le> unat c0" and st: "unat (strstart_'' t) + unat c = S0 + unat c0" and lzt: "lz_erase t = lz_erase u"
        and wbt: "wb t = wb u" and ft: "lookahead_'' t = lookahead_'' u" "eofile_'' t = eofile_'' u"
          "block_start_'' t = block_start_'' u" "src_pos_'' t = src_pos_'' u" "match_start_'' t = match_start_'' u"
        and iht: "ins_h_'' t = hsh t (unat (strstart_'' t))"
        using li unfolding LI_def by blast+
      have c1: "1 \<le> unat c"
        using cn by (simp add: unat_eq_zero[symmetric] Suc_le_eq)
      note vt = lz_valid[OF lzt v8 v16]
      have uc: "unat (c - 1) = unat c - 1"
        using c1 by (simp add: unat_sub word_le_nat_alt)
      show ?thesis
        apply (rule ins_step_bind[OF vt _ iht okt])
        subgoal using st c1 b1 by simp
        subgoal using st c1 b2 by simp
        subgoal premises q for hh t'
        proof -
          have r: "lz_erase t' = lz_erase t" "wb t' = wb t" "unat (strstart_'' t') = unat (strstart_'' t) + 1"
            "lookahead_'' t' = lookahead_'' t" "eofile_'' t' = eofile_'' t" "block_start_'' t' = block_start_'' t"
            "src_pos_'' t' = src_pos_'' t" "match_start_'' t' = match_start_'' t"
            "ins_h_'' t' = hsh t' (unat (strstart_'' t'))"
            "ins_ok t' (insert (unat (strstart_'' t')) J') (unat (strstart_'' t') + 1) E"
            using q unfolding ins_res_def by blast+
          have "LI (c - 1) t'"
            unfolding LI_def using r le st c1 uc lzt wbt ft by auto
          moreover have "unat (c - 1) < unat c"
            using uc c1 by simp
          ultimately show ?thesis
            by simp
        qed
        done
    qed
    done
qed

lemma emit_fin:
  fixes t t1 t' :: lifted_globals
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    and te: "tl_erase t1 = tl_erase t"
    and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 t1 p = heap_w8 t p"
    and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 t1 p = heap_w16 t p"
    and bs1: "blk_st t1" and ct: "cur_toks t1 = cur_toks t @ [tk0]"
    and lz: "lz_erase t' = lz_erase t1" and wbt: "\<forall>i < 65536. wb t' i = wb t1 i"
    and f1: "unat (strstart_'' t') = unat (strstart_'' t) + n"
    and f2: "unat (lookahead_'' t') = unat (lookahead_'' t) - n"
    and f3: "eofile_'' t' = eofile_'' t" and f4: "src_pos_'' t' = src_pos_'' t"
    and f5: "block_start_'' t' = block_start_'' t"
    and n: "1 \<le> n" "n \<le> 258" "n \<le> unat (lookahead_'' t)"
    and dec: "lz_decode [tk0] (take (off + unat (strstart_'' t)) inp) = Some (take (off + unat (strstart_'' t) + n) inp)"
    and okt: "ins_ok t' J (unat (strstart_'' t) + n) (epad t)"
  shows "dfi0 inp off bl J t'" "last_lit_'' t' = last_lit_'' t1" "prev_length_'' t' = prev_length_'' t" "epad t' = epad t"
    "cur_toks t' = cur_toks t @ [tk0]"
proof -
  note TF = tl_frame[OF te m h8 h16 bs1]
  note LF = lz_frame[OF lz TF(1)]
  note LS = lz_erase_sel[OF lz]
  have bst: "blk_st t'"
    using LF(2) bs1 .
  have ctt: "cur_toks t' = cur_toks t @ [tk0]"
    using LF(3)[OF bs1] ct by simp
  then show "cur_toks t' = cur_toks t @ [tk0]" .
  show "last_lit_'' t' = last_lit_'' t1"
    using LS by simp
  show "prev_length_'' t' = prev_length_'' t"
    using LF(6) TF(11) by simp
  show ep: "epad t' = epad t"
    unfolding epad_def using f1 f2 f3 n by simp
  have wi: "win_inv inp off t'"
  proof -
    have a: "unat (strstart_'' t) + unat (lookahead_'' t) \<le> 65536"
      "unat (src_pos_'' t) = off + unat (strstart_'' t) + unat (lookahead_'' t)" "unat (src_pos_'' t) \<le> length inp"
      "\<forall>i < unat (strstart_'' t) + unat (lookahead_'' t). wb t i = inp ! (off + i)"
      "eofile_'' t = 0 \<or> (eofile_'' t = 1 \<and> unat (src_pos_'' t) = length inp \<and>
         unat (strstart_'' t) + unat (lookahead_'' t) + 2 \<le> 65536)"
      using w unfolding win_inv_def by blast+
    have sl: "unat (strstart_'' t') + unat (lookahead_'' t') = unat (strstart_'' t) + unat (lookahead_'' t)"
      using f1 f2 n by simp
    have "\<forall>i < unat (strstart_'' t') + unat (lookahead_'' t'). wb t' i = inp ! (off + i)"
      using a(1,4) wbt TF(2) unfolding sl by simp
    moreover have "rd_ok inp t'"
    proof -
      have "crc_'' t1 = crc_'' t" "bytes_in_'' t1 = bytes_in_'' t"
        using arg_cong[OF te, of crc_''] arg_cong[OF te, of bytes_in_''] by (simp_all add: tl_erase_def)
      then have "rd_ok inp t' = rd_ok inp t"
        using lz_erase_crc[OF lz] by (intro rd_ok_cong[OF f4]) simp_all
      then show ?thesis
        using w unfolding win_inv_def by simp
    qed
    ultimately show ?thesis
      unfolding win_inv_def sl f3 f4 using a sl by simp
  qed
  have ti: "tok_inv inp off bl t'"
    by (rule tok_inv_step[OF tk bst ctt f5 f1 n(1,2) dec]) (use lz_erase_rs[OF lz] tl_erase_rs[OF te] in simp)
  have oi: "out_inv bl t'"
  proof -
    have "bw_ok (nfb 0 bl) t" "0 \<le> sint (compressed_len_'' t)" "sint (compressed_len_'' t) \<le> 14 * int (toks_len (concat (map blk_toks bl))) + 128 * int (length bl)"
      using o unfolding out_inv_def by blast+
    then show ?thesis
      unfolding out_inv_def using LF(4)[OF TF(15)] LF(5) TF(12) by simp
  qed
  have ok2: "ins_ok t' J (unat (strstart_'' t')) (epad t')"
    using okt unfolding ep f1 .
  show "dfi0 inp off bl J t'"
    unfolding dfi0_def using LF(1) wi ok2 ti oi by blast
qed

section \<open>The rsync variables\<close>

text \<open>\<open>rsync_roll\<close> changes only \<open>rsync_sum\<close> and \<open>rsync_chunk_end\<close>, which the invariants ignore.\<close>

lemma df_rs_roll_correct:
  fixes s :: lifted_globals and n :: "32 word"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and b: "unat (strstart_'' s) + unat n \<le> 65536"
  shows "df_rs_roll n \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rr_upd (unat (strstart_'' s)) (unat (strstart_'' s) + unat n) s t \<and>
    (rsync_'' s = 0 \<longrightarrow> t = s)\<rbrace>"
  unfolding df_rs_roll_def
  apply runs_to_vcg
   apply (rule runs_to_weaken[OF rsync_roll'_correct[OF v8 b]])
   apply simp
  by (simp add: rr_upd_refl)

definition rs_eq :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rs_eq s t \<longleftrightarrow> (\<exists>sm ce. t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. ce) s))"

lemma rr_rs: "rr_upd lo hi s t \<Longrightarrow> rs_eq s t"
  unfolding rr_upd_def rs_eq_def by blast

lemma rs_eq_fun:
  assumes r: "rs_eq s t"
    and f: "\<And>y sm c. f (rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) y)) =
      rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) (f y))"
  shows "rs_eq (f s) (f t)"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    using r unfolding rs_eq_def by blast
  show ?thesis
    unfolding rs_eq_def t f by blast
qed

lemma rs_eq_ce: "rs_eq s (rsync_chunk_end_''_update (\<lambda>_. c) s)"
proof -
  have "rsync_chunk_end_''_update (\<lambda>_. c) s = rsync_sum_''_update (\<lambda>_. rsync_sum_'' s) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    by (cases s) simp
  then show ?thesis unfolding rs_eq_def by blast
qed

lemma rs_eq_refl: "rs_eq s s"
  unfolding rs_eq_def by (rule exI[of _ "rsync_sum_'' s"], rule exI[of _ "rsync_chunk_end_'' s"]) (rule rs_upd_id[symmetric])

lemma rs_frame:
  assumes r: "rs_eq s t"
  shows "lz_erase t = lz_erase s" "wb t = wb s" "pv t = pv s" "hsh t = hsh s" "ins_ok t = ins_ok s"
    "strstart_'' t = strstart_'' s" "lookahead_'' t = lookahead_'' s" "eofile_'' t = eofile_'' s"
    "block_start_'' t = block_start_'' s" "src_pos_'' t = src_pos_'' s" "match_start_'' t = match_start_'' s"
    "ins_h_'' t = ins_h_'' s" "last_lit_'' t = last_lit_'' s" "prev_length_'' t = prev_length_'' s"
    "max_lazy_match_'' t = max_lazy_match_'' s" "rsync_'' t = rsync_'' s" "dstc t = dstc s" "epad t = epad s"
    "window_'' t = window_'' s" "prev_'' t = prev_'' s" "heap_w8 t = heap_w8 s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "crc_'' t = crc_'' s" "bytes_in_'' t = bytes_in_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
proof -
  obtain sm ce where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. ce) s)"
    using r unfolding rs_eq_def by blast
  show "strstart_'' t = strstart_'' s" "lookahead_'' t = lookahead_'' s" "eofile_'' t = eofile_'' s"
    "block_start_'' t = block_start_'' s" "src_pos_'' t = src_pos_'' s" "match_start_'' t = match_start_'' s"
    "ins_h_'' t = ins_h_'' s" "last_lit_'' t = last_lit_'' s" "prev_length_'' t = prev_length_'' s"
    "max_lazy_match_'' t = max_lazy_match_'' s" "rsync_'' t = rsync_'' s" "dstc t = dstc s"
    "window_'' t = window_'' s" "prev_'' t = prev_'' s" "heap_w8 t = heap_w8 s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "crc_'' t = crc_'' s" "bytes_in_'' t = bytes_in_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    unfolding t by simp_all
  show w: "wb t = wb s" and p: "pv t = pv s"
    unfolding t by (simp_all add: wb_def pv_def fun_eq_iff)
  show h: "hsh t = hsh s"
    unfolding hsh_def w ..
  show "ins_ok t = ins_ok s"
    unfolding ins_ok_def h p ..
  show "epad t = epad s"
    unfolding t by (simp add: epad_def)
  show "lz_erase t = lz_erase s"
    unfolding t by (timed2 60 \<open>simp add: lz_erase_def lzx_erase_def fr_erase_def in_win_def in_prev_def cong: if_cong\<close>)
qed

lemma dfi0_rs:
  assumes r: "rs_eq s t" and d: "dfi0p p inp off bl I s"
  shows "dfi0p p inp off bl I t"
proof -
  note F = rs_frame[OF r]
  have m: "mem_inv inp s" and w: "win_inv inp off s" and ok: "ins_ok s I (unat (strstart_'' s)) (epad s)"
    and tk: "tok_invp p inp off bl s" and o: "out_inv bl s"
    using d unfolding dfi0p_def by blast+
  note LF = lz_frame[OF F(1) m]
  have bs: "blk_st s"
    using tk unfolding tok_invp_def by blast
  have "win_inv inp off t"
    using w unfolding win_inv_def rd_ok_def F .
  moreover have "tok_invp p inp off bl t"
    using tk LF(2,3)[OF bs] nblk_ok_cong[OF F(16)] unfolding tok_invp_def F by simp
  moreover have "out_inv bl t"
    using o LF(4,5) unfolding out_inv_def by simp
  ultimately show ?thesis
    unfolding dfi0p_def using LF(1) ok F by simp
qed

lemma rs_parts:
  assumes r: "rs_eq s t" and m: "mem_inv inp s"
  shows "mem_inv inp t" "win_inv inp off s \<Longrightarrow> win_inv inp off t" "tok_invp p inp off bl s \<Longrightarrow> tok_invp p inp off bl t"
    "out_inv bl s \<Longrightarrow> out_inv bl t"
proof -
  note F = rs_frame[OF r]
  note LF = lz_frame[OF F(1) m]
  show "mem_inv inp t" by (rule LF(1))
  show "win_inv inp off s \<Longrightarrow> win_inv inp off t"
    unfolding win_inv_def rd_ok_def F by assumption
  show "tok_invp p inp off bl s \<Longrightarrow> tok_invp p inp off bl t"
  proof -
    assume tk: "tok_invp p inp off bl s"
    have bs: "blk_st s" using tk unfolding tok_invp_def by blast
    show ?thesis using tk LF(2,3)[OF bs] nblk_ok_cong[OF F(16)] unfolding tok_invp_def F by simp
  qed
  show "out_inv bl s \<Longrightarrow> out_inv bl t"
    using LF(4,5) unfolding out_inv_def by simp
qed

lemma ih_rs: "rs_eq s t \<Longrightarrow> ih t = ih s"
  using rs_frame[of s t] unfolding ih_def by simp

lemmas rr_upd_frame = rs_frame[OF rr_rs]

section \<open>\<open>df_emit\<close>\<close>

definition em_pre :: "byte list \<Rightarrow> nat \<Rightarrow> blk list \<Rightarrow> nat set \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "em_pre inp off bl J ml t \<longleftrightarrow> mem_inv inp t \<and> win_inv inp off t \<and> ins_ok t J (unat (strstart_'' t) + 1) (epad t) \<and>
     tok_inv inp off bl t \<and> out_inv bl t \<and> ins_h_'' t = hsh t (unat (strstart_'' t)) \<and> 1 \<le> unat (lookahead_'' t) \<and>
     (262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> unat (last_lit_'' t) < 32767 \<and> prev_length_'' t = 2 \<and>
     (3 \<le> unat ml \<longrightarrow> unat ml \<le> unat (lookahead_'' t) \<and> unat ml \<le> 258 \<and>
       0 < unat (match_start_'' t) \<and> unat (match_start_'' t) < unat (strstart_'' t) \<and>
       unat (strstart_'' t) - unat (match_start_'' t) \<le> 32506 \<and>
       (\<forall>k < unat ml. wb t (unat (match_start_'' t) + k) = wb t (unat (strstart_'' t) + k)))"

definition em_post :: "byte list \<Rightarrow> nat \<Rightarrow> blk list \<Rightarrow> lifted_globals \<Rightarrow> int \<times> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "em_post inp off bl t v t' \<longleftrightarrow> unat (snd v) < 3 \<and> (fst v = 0 \<or> fst v = 1) \<and>
     (unat (last_lit_'' t') = 32767 \<longrightarrow> fst v = 1) \<and> (fst v = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' t')) \<and>
     (\<exists>J'. dfi0 inp off bl J' t') \<and> ih t' \<and> (2 \<le> unat (lookahead_'' t') \<or> eofile_'' t' \<noteq> 0) \<and>
     prev_length_'' t' = 2 \<and> src_pos_'' t' = src_pos_'' t \<and> eofile_'' t' = eofile_'' t \<and>
     unat (strstart_'' t') + unat (lookahead_'' t') = unat (strstart_'' t) + unat (lookahead_'' t) \<and>
     unat (lookahead_'' t') < unat (lookahead_'' t) \<and> block_start_'' t' = block_start_'' t \<and> dstc t' = dstc t"


lemma em_post_rs:
  assumes r: "rs_eq u u'" and e: "em_post inp off bl t v u"
  shows "em_post inp off bl t v u'"
proof -
  note F = rs_frame[OF r]
  obtain J' where d: "dfi0 inp off bl J' u"
    using e unfolding em_post_def by blast
  show ?thesis
    using e dfi0_rs[OF r d] ih_rs[OF r] unfolding em_post_def F by blast
qed

definition em_short :: "32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "em_short match_length = do { modify (strstart_''_update (\<lambda>a::32 word. a + 1)); hash_head::32 word \<leftarrow> df_ins; match_length::32 word \<leftarrow> whileLoop (\<lambda>(match_length::32 word) s::lifted_globals. match_length \<noteq> 0) (\<lambda>match_length::32 word. do { modify (strstart_''_update (\<lambda>a::32 word. a + 1)); hash_head::32 word \<leftarrow> df_ins; return (match_length - 1) }) ((0xFFFFFFFE::32 word) + match_length); modify (strstart_''_update (\<lambda>a::32 word. a + 1)); return match_length }"

definition em_long :: "32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "em_long match_length = do { modify (strstart_''_update (\<lambda>a::32 word. a + match_length)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s))); modify (\<lambda>s::lifted_globals. s\<lparr>ins_h_'' := UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)))\<rparr>); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + 1))); modify (\<lambda>s::lifted_globals. ins_h_''_update (\<lambda>a::32 word. ((a << (5::nat)) xor UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1)))) && (0x7FFF::32 word)) s); return 0 }"

definition em_br :: "32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "em_br match_length = condition (\<lambda>s::lifted_globals. match_length \<le> max_lazy_match_'' s) (em_short match_length) (em_long match_length)"

lemma df_emit_split: "df_emit match_length = condition (\<lambda>s::lifted_globals. (3::32 word) \<le> match_length) (do { guard (\<lambda>s::lifted_globals. 0 \<le> (2147483645::int) + sint match_length); guard (\<lambda>s::lifted_globals. sint match_length \<le> (2147483650::int)); dist::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' s))); flush::int \<leftarrow> ct_tally' dist (sint match_length - (3::int)); modify (lookahead_''_update (\<lambda>a::32 word. a - match_length)); df_rs_roll match_length; match_length::32 word \<leftarrow> em_br match_length; return (flush, match_length) }) (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s))); lc::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)))); flush::int \<leftarrow> ct_tally' 0 lc; df_rs_roll 1; modify (lookahead_''_update (\<lambda>a::32 word. a - 1)); modify (strstart_''_update (\<lambda>a::32 word. a + 1)); return (flush, match_length) })"
  unfolding df_emit_def em_short_def em_long_def em_br_def by (rule refl)

lemma ml_m2: "(0xFFFFFFFE :: 32 word) + ml = ml - 2"
  by simp

definition sh_post :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "sh_post u n E u' \<longleftrightarrow> (\<exists>J'. ins_ok u' J' (unat (strstart_'' u) + n) E) \<and> lz_erase u' = lz_erase u \<and> wb u' = wb u \<and>
     unat (strstart_'' u') = unat (strstart_'' u) + n \<and> lookahead_'' u' = lookahead_'' u \<and> eofile_'' u' = eofile_'' u \<and>
     block_start_'' u' = block_start_'' u \<and> src_pos_'' u' = src_pos_'' u \<and> match_start_'' u' = match_start_'' u \<and>
     (\<exists>h. ins_h_'' u' = upd_h (upd_h h (wb u (unat (strstart_'' u) + n))) (wb u (unat (strstart_'' u) + n + 1)))"

lemma em_short_correct:
  fixes u :: lifted_globals and ml :: "32 word"
  defines "S \<equiv> unat (strstart_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and ihs: "ins_h_'' u = hsh u S" and ok: "ins_ok u J (S + 1) E"
    and m3: "3 \<le> unat ml" and b1: "S + unat ml + 1 < 65536" and b2: "S + unat ml + 2 \<le> E"
  shows "em_short ml \<bullet> u \<lbrace>\<lambda>r u'. r = Result 0 \<and> sh_post u (unat ml) E u'\<rbrace>"
  unfolding em_short_def
  apply (rule ins_step_bind[OF v8 v16 _ ihs[unfolded S_def] ok[unfolded S_def]])
  subgoal using m3 b1 unfolding S_def by (timed2 20 \<open>simp\<close>)
  subgoal using m3 b2 unfolding S_def by (timed2 20 \<open>simp\<close>)
  subgoal premises q for hh t1
  proof -
    have qq: "ins_res u J E t1"
      using q by (timed2 20 \<open>simp\<close>)
    have r: "lz_erase t1 = lz_erase u" "wb t1 = wb u" "unat (strstart_'' t1) = unat (strstart_'' u) + 1"
      "lookahead_'' t1 = lookahead_'' u" "eofile_'' t1 = eofile_'' u" "block_start_'' t1 = block_start_'' u"
      "src_pos_'' t1 = src_pos_'' u" "match_start_'' t1 = match_start_'' u"
      "ins_h_'' t1 = hsh t1 (unat (strstart_'' t1))"
      "ins_ok t1 (insert (unat (strstart_'' t1)) J) (unat (strstart_'' t1) + 1) E"
      using qq unfolding ins_res_def by (timed2 20 \<open>blast+\<close>)
    note vt = lz_valid[OF r(1) v8 v16]
    have uc: "unat ((0xFFFFFFFE :: 32 word) + ml) = unat ml - 2"
      unfolding ml_m2 using m3 by (timed2 20 \<open>simp add: unat_sub word_le_nat_alt\<close>)
    have c1: "unat (strstart_'' t1) + unat ((0xFFFFFFFE :: 32 word) + ml) + 2 < 65536"
      using uc r(3) b1 m3 unfolding S_def by (timed2 20 \<open>simp\<close>)
    have c2: "unat (strstart_'' t1) + unat ((0xFFFFFFFE :: 32 word) + ml) + 3 \<le> E"
      using uc r(3) b2 m3 unfolding S_def by (timed2 20 \<open>simp\<close>)
    show ?thesis
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF ins_loop[OF vt r(9) r(10) c1 c2]])
      subgoal premises p for ra t2
      proof -
        have ra: "ra = Result 0" and okk: "\<exists>J'. ins_ok t2 J' (unat (strstart_'' t2) + 1) E"
          and s: "lz_erase t2 = lz_erase t1" "wb t2 = wb t1"
            "unat (strstart_'' t2) = unat (strstart_'' t1) + unat ((0xFFFFFFFE :: 32 word) + ml)"
            "lookahead_'' t2 = lookahead_'' t1" "eofile_'' t2 = eofile_'' t1" "block_start_'' t2 = block_start_'' t1"
            "src_pos_'' t2 = src_pos_'' t1" "match_start_'' t2 = match_start_'' t1"
            "ins_h_'' t2 = hsh t2 (unat (strstart_'' t2))"
          using p by (timed2 20 \<open>blast+\<close>)
        have s2: "unat (strstart_'' t2) = S + unat ml - 1"
          using s(3) r(3) uc m3 unfolding S_def by (timed2 20 \<open>simp\<close>)
        have s2': "unat (strstart_'' t2) + 1 = S + unat ml"
          using s2 m3 by (timed2 20 \<open>simp\<close>)
        have s3: "unat (strstart_'' t2 + 1) = S + unat ml"
          using s2' b1 by (timed2 20 \<open>simp add: unat_inc\<close>)
        have ih: "\<exists>h. ins_h_'' t2 = upd_h (upd_h h (wb u (S + unat ml))) (wb u (S + unat ml + 1))"
        proof -
          have "ins_h_'' t2 = hash3 (wb u (unat (strstart_'' t2))) (wb u (unat (strstart_'' t2) + 1)) (wb u (unat (strstart_'' t2) + 2))"
            using s(9) s(2) r(2) unfolding hsh_def by (timed2 20 \<open>simp\<close>)
          moreover have "unat (strstart_'' t2) + 2 = S + unat ml + 1"
            using s2' by (timed2 20 \<open>simp\<close>)
          ultimately have "ins_h_'' t2 = upd_h (upd_h (upd_h 0 (wb u (unat (strstart_'' t2)))) (wb u (S + unat ml))) (wb u (S + unat ml + 1))"
            unfolding hash3_def s2' by (timed2 20 \<open>simp\<close>)
          then show ?thesis
            by (rule exI)
        qed
        obtain J' where okj: "ins_ok t2 J' (S + unat ml) E"
          using okk s2' by (timed2 20 \<open>auto\<close>)
        have pst: "sh_post u (unat ml) E (strstart_''_update (\<lambda>a. a + 1) t2)"
          unfolding sh_post_def S_def[symmetric]
          apply (intro conjI)
          subgoal using okj by (timed2 20 \<open>auto\<close>)
          subgoal using s(1) r(1) by (timed2 20 \<open>simp\<close>)
          subgoal using s(2) r(2) by (timed2 20 \<open>simp\<close>)
          subgoal using s3 by (timed2 20 \<open>simp\<close>)
          subgoal using s(4) r(4) by (timed2 20 \<open>simp\<close>)
          subgoal using s(5) r(5) by (timed2 20 \<open>simp\<close>)
          subgoal using s(6) r(6) by (timed2 20 \<open>simp\<close>)
          subgoal using s(7) r(7) by (timed2 20 \<open>simp\<close>)
          subgoal using s(8) r(8) by (timed2 20 \<open>simp\<close>)
          subgoal using ih by (timed2 20 \<open>simp\<close>)
          done
        show ?thesis
          unfolding ra apply (timed2 20 \<open>simp\<close>) apply runs_to_vcg
          using pst by (timed2 20 \<open>simp\<close>)
      qed
      done
  qed
  done

lemma em_long_correct:
  fixes u :: lifted_globals and ml :: "32 word"
  defines "S \<equiv> unat (strstart_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and ok: "ins_ok u J (S + 1) E" and m1: "1 \<le> unat ml" and b1: "S + unat ml + 1 < 65536"
  shows "em_long ml \<bullet> u \<lbrace>\<lambda>r u'. r = Result 0 \<and> sh_post u (unat ml) E u'\<rbrace>"
proof -
  have us: "uint (strstart_'' u + ml) = int (S + unat ml)"
    unfolding S_def by (rule uint_add_small) (use b1 in \<open>simp add: S_def\<close>)
  have un: "unat (strstart_'' u + ml) = S + unat ml"
    using us by (metis nat_int nat_uint_eq)
  have us1: "uint (strstart_'' u + ml + 1) = int (S + unat ml + 1)"
  proof -
    have "unat (strstart_'' u + ml) + unat (1 :: 32 word) < 2 ^ 32"
      using un b1 by simp
    then have "uint (strstart_'' u + ml + 1) = int (unat (strstart_'' u + ml) + unat (1 :: 32 word))"
      by (rule uint_add_small)
    then show ?thesis
      using un by simp
  qed
  have va: "IS_VALID(8 word) u (window_'' u +\<^sub>p int (S + unat ml))" "IS_VALID(8 word) u (window_'' u +\<^sub>p int (S + unat ml + 1))"
    by (rule v8[rule_format], use b1 in simp)+
  have hw: "heap_w8 u (window_'' u +\<^sub>p int (S + unat ml)) = wb u (S + unat ml)"
    "heap_w8 u (window_'' u +\<^sub>p int (S + unat ml + 1)) = wb u (S + unat ml + 1)"
    unfolding wb_def by simp_all
  have okk: "ins_ok u J (S + unat ml) E"
    by (rule ins_ok_S_mono[OF ok]) (use m1 in simp)
  have hv: "((UCAST(8 \<rightarrow> 32) (wb u (S + unat ml)) << 5) xor UCAST(8 \<rightarrow> 32) (wb u (S + unat ml + 1))) && 0x7FFF =
      upd_h (upd_h 0 (wb u (S + unat ml))) (wb u (S + unat ml + 1))"
    unfolding upd_h_ucast by (simp add: upd_h_def)
  show ?thesis
    unfolding em_long_def
    apply runs_to_vcg
    subgoal using va(1) us by (timed2 20 \<open>simp\<close>)
    subgoal using va(2) us1 by (timed2 20 \<open>simp\<close>)
    subgoal
      unfolding sh_post_def S_def[symmetric]
      apply (intro conjI)
      subgoal using okk by (timed2 20 \<open>auto\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal using un by (timed2 20 \<open>simp\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal by (timed2 20 \<open>simp\<close>)
      subgoal using us us1 hw hv by (timed2 20 \<open>simp\<close>) blast
      done
    done
qed

lemma em_br_correct:
  fixes u :: lifted_globals and ml :: "32 word"
  defines "S \<equiv> unat (strstart_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and ihs: "ins_h_'' u = hsh u S" and ok: "ins_ok u J (S + 1) E"
    and m3: "3 \<le> unat ml" and b1: "S + unat ml + 1 < 65536" and b2: "S + unat ml + 2 \<le> E"
  shows "em_br ml \<bullet> u \<lbrace>\<lambda>r u'. r = Result 0 \<and> sh_post u (unat ml) E u'\<rbrace>"
  unfolding em_br_def
  apply runs_to_vcg
  subgoal by (rule em_short_correct[OF v8 v16 ihs[unfolded S_def] ok[unfolded S_def] m3 b1[unfolded S_def] b2[unfolded S_def]])
  subgoal by (rule em_long_correct[OF v8 ok[unfolded S_def] _ b1[unfolded S_def]]) (use m3 in simp)
  done

declare [[goals_limit = 60]]

theorem df_emit_correct:
  fixes t :: lifted_globals and ml :: "32 word"
  assumes pre: "em_pre inp off bl J ml t"
  shows "df_emit ml \<bullet> t \<lbrace>\<lambda>r t'. \<exists>v. r = Result v \<and> em_post inp off bl t v t'\<rbrace>"
proof -
  define S where "S = unat (strstart_'' t)"
  define L where "L = unat (lookahead_'' t)"
  define E where "E = epad t"
  have m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t J (S + 1) E" and tk: "tok_inv inp off bl t"
    and o: "out_inv bl t" and ihs: "ins_h_'' t = hsh t S" and L1: "1 \<le> L" and Lc: "262 \<le> L \<or> eofile_'' t \<noteq> 0"
    and ll: "unat (last_lit_'' t) < 32767" and pl: "prev_length_'' t = 2"
    and mo: "3 \<le> unat ml \<longrightarrow> unat ml \<le> L \<and> unat ml \<le> 258 \<and>
       0 < unat (match_start_'' t) \<and> unat (match_start_'' t) < S \<and> S - unat (match_start_'' t) \<le> 32506 \<and>
       (\<forall>k < unat ml. wb t (unat (match_start_'' t) + k) = wb t (S + k))"
    using pre unfolding em_pre_def S_def L_def E_def by blast+
  have bs: "blk_st t"
    using tk unfolding tok_inv_def by blast
  have v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
    using m unfolding mem_inv_def by blast+
  have wi: "S + L \<le> 65536" "unat (src_pos_'' t) = off + S + L" "unat (src_pos_'' t) \<le> length inp"
    "\<forall>i < S + L. wb t i = inp ! (off + i)"
    "eofile_'' t = 0 \<or> (eofile_'' t = 1 \<and> unat (src_pos_'' t) = length inp \<and> S + L + 2 \<le> 65536)"
    using w unfolding win_inv_def S_def L_def by blast+
  have Ed: "E = S + L + (if eofile_'' t \<noteq> 0 then 2 else 0)"
    unfolding E_def epad_def S_def L_def ..
  have E65: "E \<le> 65536"
    using Ed wi(1,5) by auto
  have Lb: "eofile_'' t = 0 \<Longrightarrow> 262 \<le> L"
    using Lc by simp
  show ?thesis
    unfolding df_emit_split
    apply runs_to_vcg
    subgoal premises c
    proof -
      have a: "unat ml \<le> 258" using mo c by (simp add: word_le_nat_alt)
      have b: "sint ml = int (unat ml)" by (rule sint_small32) (use a in simp)
      show ?thesis unfolding b using a by linarith
    qed
    subgoal premises c
    proof -
      have a: "unat ml \<le> 258" using mo c by (simp add: word_le_nat_alt)
      have b: "sint ml = int (unat ml)" by (rule sint_small32) (use a in simp)
      show ?thesis unfolding b using a by linarith
    qed
    subgoal premises c
    proof -
      have m3: "3 \<le> unat ml" using c by (simp add: word_le_nat_alt)
      define M where "M = unat (match_start_'' t)"
      have mL: "unat ml \<le> L" and m258: "unat ml \<le> 258" and M0: "0 < M" and MS: "M < S" and Md: "S - M \<le> 32506"
        and eq: "\<forall>k < unat ml. wb t (M + k) = wb t (S + k)"
        using mo m3 unfolding M_def by blast+
      have S31: "S < 2 ^ 31" using wi(1) by simp
      have dq: "sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' t)) = int (S - M)"
        unfolding S_def M_def by (rule sint_dist) (use MS S31 in \<open>simp_all add: S_def M_def\<close>)
      have lq: "sint ml - 3 = int (unat ml) - 3"
        using m258 by (simp add: sint_small32)
      have lc0: "0 \<le> sint ml - 3" and lc1: "sint ml - 3 < 256"
        unfolding lq using m3 m258 by linarith+
      have dd: "sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' t)) = 0 \<or>
          (1 \<le> sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' t)) \<and>
           sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' t)) \<le> 32768)"
        unfolding dq using MS Md by simp
      have tk0: "tok_of (sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' t))) (sint ml - 3)
          = Copy (unat ml) (S - M)"
      proof -
        have a: "nat (int (unat ml) - 3) + 3 = unat ml" using m3 by linarith
        have b: "int (S - M) \<noteq> 0" "nat (int (S - M)) = S - M" using MS by simp_all
        show ?thesis unfolding dq lq tok_of_def using a b by simp
      qed
      have b1: "S + unat ml + 1 < 65536" and b2: "S + unat ml + 2 \<le> E"
        using mL m258 Lb wi(1,5) Ed by (cases "eofile_'' t = 0"; simp)+
      show ?thesis
        apply (rule runs_to_weaken[OF ct_tally'_correct[OF bs ll lc0 lc1 dd]])
        subgoal premises q for r ta
        proof -
          obtain fl :: int where r: "r = Result fl"
            and flp: "(fl = 0 \<or> fl = 1) \<and> (unat (last_lit_'' ta) = 32767 \<longrightarrow> fl = 1) \<and> (fl = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' ta))"
          proof -
            have "r = Result 0 \<or> r = Result 1"
              using q by simp
            then show thesis
            proof
              assume "r = Result 0"
              then show thesis
                using that[of 0] q by simp
            next
              assume "r = Result 1"
              then show thesis
                using that[of 1] q by simp
            qed
          qed
          have bs1: "blk_st ta"
            and ct: "cur_toks ta = cur_toks t @ [Copy (unat ml) (S - M)]"
            and te: "tl_erase ta = tl_erase t"
            and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p"
            and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p"
            using q tk0 by (timed2 30 \<open>simp_all\<close>)
          note TF = tl_frame[OF te m h8 h16 bs1]
          define u where "u = lookahead_''_update (\<lambda>a. a - ml) ta"
          have mi1: "mem_inv inp ta" using TF(1) .
          have v8u: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
            and v16u: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
            using mi1 unfolding u_def mem_inv_def by simp_all
          have Su: "unat (strstart_'' u) = S" unfolding u_def S_def using TF(4) by simp
          have wbu: "\<forall>i < 65536. wb u i = wb t i" unfolding u_def using TF(2) by simp
          have hshu: "hsh u S = hsh t S"
            unfolding hsh_def using wbu b1 m3 by simp
          have ihu: "ins_h_'' u = hsh u (unat (strstart_'' u))"
            unfolding Su hshu unfolding u_def using TF(9) ihs by simp
          have oku: "ins_ok u J (unat (strstart_'' u) + 1) E"
          proof -
            have "ins_ok ta J (S + 1) E"
              by (rule ins_ok_window[OF ok]) (use TF(2,3) E65 in auto)
            then show ?thesis using Su unfolding u_def by simp
          qed
          have b1u: "unat (strstart_'' u) + unat ml + 1 < 65536" and b2u: "unat (strstart_'' u) + unat ml + 2 \<le> E"
            using b1 b2 Su by simp_all
          have bru: "unat (strstart_'' u) + unat ml \<le> 65536"
            using b1u by simp
          show ?thesis
            unfolding r
            apply simp
            apply runs_to_vcg
            apply (fold u_def)
            apply (rule runs_to_weaken[OF df_rs_roll_correct[OF v8u bru]])
            subgoal premises p0 for r0 u0
            proof -
            have r0: "r0 = Result ()" and rr: "rr_upd (unat (strstart_'' u)) (unat (strstart_'' u) + unat ml) u u0"
              using p0 by simp_all
            note G = rr_upd_frame[OF rr]
            have v8u0: "\<forall>j < 65536. IS_VALID(8 word) u0 (window_'' u0 +\<^sub>p int j)"
              unfolding G using v8u .
            have v16u0: "\<forall>j < 65536. IS_VALID(16 word) u0 (prev_'' u0 +\<^sub>p int j)"
              unfolding G using v16u .
            have ihu0: "ins_h_'' u0 = hsh u0 (unat (strstart_'' u0))"
              unfolding G using ihu .
            have oku0: "ins_ok u0 J (unat (strstart_'' u0) + 1) E"
              unfolding G using oku .
            have b1u0: "unat (strstart_'' u0) + unat ml + 1 < 65536" and b2u0: "unat (strstart_'' u0) + unat ml + 2 \<le> E"
              unfolding G using b1u b2u by simp_all
            show ?thesis
            unfolding r0
            apply simp
            apply (rule runs_to_bind)
            apply (rule runs_to_weaken[OF em_br_correct[OF v8u0 v16u0 ihu0 oku0 m3 b1u0 b2u0]])
            subgoal premises p for r2 u'
            proof -
              have r2: "r2 = Result 0" and sp: "sh_post u0 (unat ml) E u'" using p by simp_all
              obtain J' where okj: "ins_ok u' J' (S + unat ml) E"
                and lzu: "lz_erase u' = lz_erase u" and wbu': "wb u' = wb u"
                and su': "unat (strstart_'' u') = S + unat ml" and lu': "lookahead_'' u' = lookahead_'' u"
                and eu': "eofile_'' u' = eofile_'' u" and bu': "block_start_'' u' = block_start_'' u"
                and pu': "src_pos_'' u' = src_pos_'' u"
                and ihh: "\<exists>h. ins_h_'' u' = upd_h (upd_h h (wb u (S + unat ml))) (wb u (S + unat ml + 1))"
                using sp unfolding sh_post_def G Su by blast
              have lzt: "lz_erase u' = lz_erase ta" using lzu unfolding u_def by simp
              have wbt: "\<forall>i < 65536. wb u' i = wb ta i" using wbu' unfolding u_def by simp
              have f2: "unat (lookahead_'' u') = unat (lookahead_'' t) - unat ml"
                using lu' TF(5) mL unfolding u_def L_def by (simp add: unat_sub word_le_nat_alt)
              have f3: "eofile_'' u' = eofile_'' t" and f4: "src_pos_'' u' = src_pos_'' t"
                and f5: "block_start_'' u' = block_start_'' t"
                using eu' pu' bu' TF(6,7,8) unfolding u_def by simp_all
              have f1: "unat (strstart_'' u') = unat (strstart_'' t) + unat ml" using su' unfolding S_def .
              have dec: "lz_decode [Copy (unat ml) (S - M)] (take (off + unat (strstart_'' t)) inp) =
                  Some (take (off + unat (strstart_'' t) + unat ml) inp)"
                unfolding S_def[symmetric]
              proof (rule dec_copy)
                show "0 < S - M" "S - M \<le> off + S" using MS by simp_all
                show "off + S + unat ml \<le> length inp" using wi(2,3) mL by simp
                fix k assume k: "k < unat ml"
                have "inp ! (off + (S + k)) = wb t (S + k)" using wi(4) k mL by simp
                moreover have "inp ! (off + (M + k)) = wb t (M + k)" using wi(4) k mL MS by simp
                moreover have "off + S - (S - M) + k = off + (M + k)" using MS by simp
                ultimately show "inp ! (off + S + k) = inp ! (off + S - (S - M) + k)"
                  using eq k by (simp add: add.assoc)
              qed
              have okt: "ins_ok u' J' (unat (strstart_'' t) + unat ml) (epad t)"
                using okj unfolding S_def E_def .
              note EF = emit_fin[OF m w tk o te h8 h16 bs1 ct lzt wbt f1 f2 f3 f4 f5 _ m258 _ dec okt]
              have d0: "dfi0 inp off bl J' u'" and ll': "last_lit_'' u' = last_lit_'' ta"
                and pl': "prev_length_'' u' = prev_length_'' t"
                using EF m3 mL unfolding L_def by simp_all
              have ihu': "ih u'"
                unfolding ih_def su' using ihh wbu' by simp
              have l2: "2 \<le> unat (lookahead_'' u') \<or> eofile_'' u' \<noteq> 0"
                using f2 f3 Lb m258 unfolding L_def by (cases "eofile_'' t = 0") simp_all
              have ds: "dstc u' = dstc t"
                using lz_erase_sel(8,9)[OF lzt] tl_sel(9,10)[OF te] by simp
              have epq: "em_post inp off bl t (fl, 0) u'"
                unfolding em_post_def
                using d0 ll' pl' pl ihu' l2 f1 f2 f3 f4 f5 mL m3 L1 ds flp unfolding L_def by auto
              show ?thesis
                unfolding r2 by (simp; runs_to_vcg; use epq in simp)
            qed
            done
            qed
            done
        qed
        done
    qed
    subgoal unfolding uint_nat by (rule v8[rule_format]) (use wi(1) L1 in \<open>simp add: S_def L_def\<close>)
    subgoal premises c
    proof -
      have m2: "unat ml < 3" using c by (simp add: word_le_nat_alt)
      have SL: "S < S + L" using L1 by simp
      have lcq: "uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t))) = uint (wb t S)"
        unfolding S_def by (simp only: hw_wb)
      have lc0: "0 \<le> uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t)))" by simp
      have lc1: "uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t))) < 256"
        using uint_lt2p[of "heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t))"] by simp
      have d0: "(0::int) = 0 \<or> (1 \<le> (0::int) \<and> (0::int) \<le> 32768)" by simp
      have tk0: "tok_of 0 (uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t)))) = Lit (wb t S)"
        unfolding lcq tok_of_def by simp
      show ?thesis
        apply (rule runs_to_weaken[OF ct_tally'_correct[OF bs ll lc0 lc1 d0]])
        subgoal premises q for r ta
        proof -
          obtain fl :: int where r: "r = Result fl"
            and flp: "(fl = 0 \<or> fl = 1) \<and> (unat (last_lit_'' ta) = 32767 \<longrightarrow> fl = 1) \<and> (fl = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' ta))"
          proof -
            have "r = Result 0 \<or> r = Result 1"
              using q by simp
            then show thesis
            proof
              assume "r = Result 0"
              then show thesis
                using that[of 0] q by simp
            next
              assume "r = Result 1"
              then show thesis
                using that[of 1] q by simp
            qed
          qed
          have bs1: "blk_st ta"
            and ct: "cur_toks ta = cur_toks t @ [Lit (wb t S)]"
            and te: "tl_erase ta = tl_erase t"
            and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p"
            and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p"
            using q tk0 by (timed2 30 \<open>simp_all\<close>)
          note TF = tl_frame[OF te m h8 h16 bs1]
          define u' where "u' = strstart_''_update (\<lambda>a. a + 1) (lookahead_''_update (\<lambda>a. a - 1) ta)"
          have lzt: "lz_erase u' = lz_erase ta" and wbt: "\<forall>i < 65536. wb u' i = wb ta i"
            unfolding u'_def by simp_all
          have f1: "unat (strstart_'' u') = unat (strstart_'' t) + 1"
            unfolding u'_def using TF(4) wi(1) L1 unfolding S_def L_def by (simp add: unat_inc)
          have f2: "unat (lookahead_'' u') = unat (lookahead_'' t) - 1"
            unfolding u'_def using TF(5) L1 unfolding L_def by (simp add: unat_sub word_le_nat_alt)
          have f3: "eofile_'' u' = eofile_'' t" and f4: "src_pos_'' u' = src_pos_'' t"
            and f5: "block_start_'' u' = block_start_'' t"
            using TF(6,7,8) unfolding u'_def by simp_all
          have dec: "lz_decode [Lit (wb t S)] (take (off + unat (strstart_'' t)) inp) =
              Some (take (off + unat (strstart_'' t) + 1) inp)"
          proof -
            have "inp ! (off + S) = wb t S" using wi(4) SL by simp
            moreover have "off + S < length inp" using wi(2,3) L1 by simp
            ultimately show ?thesis unfolding S_def[symmetric] using dec_lit[of "off + S" inp] by simp
          qed
          have okt: "ins_ok u' J (unat (strstart_'' t) + 1) (epad t)"
          proof -
            have "ins_ok ta J (S + 1) E"
              by (rule ins_ok_window[OF ok]) (use TF(2,3) E65 in auto)
            then show ?thesis unfolding u'_def S_def E_def by simp
          qed
          note EF = emit_fin[OF m w tk o te h8 h16 bs1 ct lzt wbt f1 f2 f3 f4 f5 _ _ _ dec okt]
          have d0: "dfi0 inp off bl J u'" and ll': "last_lit_'' u' = last_lit_'' ta"
            and pl': "prev_length_'' u' = prev_length_'' t" and ep: "epad u' = epad t"
            using EF L1 unfolding L_def by simp_all
          have ihu': "ih u'"
          proof -
            have "ins_h_'' u' = hsh t S" unfolding u'_def using TF(9) ihs by simp
            moreover have "unat (strstart_'' u') + 2 \<le> epad u' \<Longrightarrow>
                hsh t S = upd_h (upd_h (upd_h 0 (wb t S)) (wb u' (unat (strstart_'' u')))) (wb u' (unat (strstart_'' u') + 1))"
            proof -
              assume a: "unat (strstart_'' u') + 2 \<le> epad u'"
              then have "S + 3 \<le> E" using f1 ep unfolding S_def E_def by simp
              then have "wb u' (S + 1) = wb t (S + 1)" "wb u' (S + 2) = wb t (S + 2)"
                using wbt TF(2) E65 by simp_all
              then show ?thesis
                using f1 unfolding hsh_def hash3_def S_def by (simp add: add.assoc)
            qed
            ultimately show ?thesis unfolding ih_def by (metis (no_types))
          qed
          have l2: "2 \<le> unat (lookahead_'' u') \<or> eofile_'' u' \<noteq> 0"
            using f2 f3 Lb unfolding L_def by (cases "eofile_'' t = 0") simp_all
          have epu: "em_post inp off bl t (fl, ml) u'"
            unfolding em_post_def
            using d0 ll' pl' pl ihu' l2 f1 f2 f3 f4 f5 m2 L1 tl_sel(9,10)[OF te] flp unfolding L_def u'_def by auto
          have v8a: "\<forall>j < 65536. IS_VALID(8 word) ta (window_'' ta +\<^sub>p int j)"
            using TF(1) unfolding mem_inv_def by blast
          have bra: "unat (strstart_'' ta) + unat (1::32 word) \<le> 65536"
            using TF(4) wi(1) L1 unfolding S_def L_def by simp
          show ?thesis
            unfolding r
            apply simp
            apply (rule runs_to_bind)
            apply (rule runs_to_weaken[OF df_rs_roll_correct[OF v8a bra]])
            subgoal premises p0 for r0 t0
            proof -
              have r0: "r0 = Result ()" and rr: "rr_upd (unat (strstart_'' ta)) (unat (strstart_'' ta) + unat (1::32 word)) ta t0"
                using p0 by simp_all
              have rr': "rr_upd (unat (strstart_'' ta)) (unat (strstart_'' ta) + unat (1::32 word)) u'
                  (strstart_''_update (\<lambda>a. a + 1) (lookahead_''_update (\<lambda>a. a - 1) t0))"
                unfolding u'_def by (rule rr_upd_fun[OF rr]) simp_all
              show ?thesis
                unfolding r0
                apply simp
                apply runs_to_vcg
                using em_post_rs[OF rr_rs[OF rr'] epu] by simp
            qed
            done
        qed
        done
    qed
    done
qed


section \<open>Flushing a block\<close>

lemma lz_decode_append:
  "lz_decode (ts1 @ ts2) os = (case lz_decode ts1 os of None \<Rightarrow> None | Some os' \<Rightarrow> lz_decode ts2 os')"
  by (induction ts1 os rule: lz_decode.induct) auto

lemma lz_decode_lits: "lz_decode (map Lit xs) os = Some (os @ xs)"
  by (induction xs arbitrary: os) auto

lemma nfb_snoc: "nfb i (bs @ [b]) = nfb i bs @ blk_bits (i + length (nfb i bs)) 0 b"
  by (induction bs arbitrary: i) (simp_all add: add.assoc)

lemma blocks_bits_snoc: "blocks_bits i (bs @ [b]) = nfb i bs @ blk_bits (i + length (nfb i bs)) 1 b"
proof (induction bs arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons c bs)
  then show ?case
    by (cases bs) (simp_all add: add.assoc)
qed

lemma length_cur_toks: "length (cur_toks s) = unat (last_lit_'' s)"
  unfolding cur_toks_def buf_toks_def by simp

lemma unat_scast_nonneg:
  fixes x :: "32 signed word"
  assumes "0 \<le> sint x"
  shows "unat (SCAST(32 signed \<rightarrow> 32) x) = nat (sint x)"
proof -
  have nm: "\<not> msb x"
    using assms by (simp add: word_msb_sint)
  have "unat (SCAST(32 signed \<rightarrow> 32) x) = unat (UCAST(32 signed \<rightarrow> 32) x)"
    by (simp only: scast_eq_ucast[OF nm])
  also have "\<dots> = unat x"
    by (simp add: unat_ucast_up_simp is_up_def)
  also have "\<dots> = nat (uint x)"
    by (rule unat_eq_nat_uint)
  also have "\<dots> = nat (sint x)"
    by (simp only: sint_eq_uint[OF nm])
  finally show ?thesis .
qed

lemma unat_scast_nonneg_l:
  fixes b :: "addr_bitsize signed word"
  assumes "0 \<le> sint b"
  shows "unat (SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) b) = nat (sint b)"
proof -
  have lt: "sint b < 2 ^ (LENGTH(addr_bitsize) - 1)"
    using sint_lt[of b] by simp
  have "SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) b = (word_of_int (sint b) :: ulg)"
    by (rule scast_eq)
  then show ?thesis
    using assms lt unat_of_int_small[where 'a = addr_bitsize and x = "sint b"] by simp
qed

lemma long_val_u32_small:
  fixes x :: "32 word" assumes "unat x < 2 ^ 31"
  shows "long_val_u32 x = int (unat x)"
  if_architecture_by (ARM, ARM_HYP) (rule sint_small32[OF assms])

lemma long_val_u32_small:
  fixes x :: "32 word" assumes "unat x < 2 ^ 31"
  shows "long_val_u32 x = int (unat x)"
  if_architecture_by (ARM64, RISCV64, X64) (rule uint_nat)

definition fb_buf :: "lifted_globals \<Rightarrow> int" where
  "fb_buf s = (if 0 \<le>s block_start_'' s then sint (block_start_'' s) else sint (- 1 :: addr_bitsize signed word))"

lemma fb_args:
  fixes t :: lifted_globals
  defines "S \<equiv> unat (strstart_'' t)" and "sl \<equiv> ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)"
  assumes d: "dfi0 inp off bl J t" and Sb: "S < 65536"
  shows "fb_pre t" "bw_ok (nfb 0 bl) t" "omem_ok t" "0 \<le> sint (compressed_len_'' t)" "sint (compressed_len_'' t) \<le> 2 ^ 63 - 2 ^ 50"
    "- long_max - 1 \<le> long_val_u32 (strstart_'' t) - sint (block_start_'' t)" "long_val_u32 (strstart_'' t) - sint (block_start_'' t) \<le> long_max"
    "fb_buf t \<noteq> - 1 \<Longrightarrow> 0 \<le> fb_buf t \<and> win_ok t (nat (fb_buf t)) (unat sl) \<and> nat (fb_buf t) + unat sl < 2 ^ 32 \<and> unat sl < 65536"
    "fb_buf t \<noteq> - 1 \<Longrightarrow> take (nat (int off + sint (block_start_'' t))) inp @ wbytes t (nat (fb_buf t)) (unat sl) = take (off + S) inp"
proof -
  have m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    using d unfolding dfi0_def by blast+
  have bs: "blk_st t" and t1: "sint (block_start_'' t) \<le> int S" and t2: "0 \<le> int off + sint (block_start_'' t)"
    and t4: "int S - sint (block_start_'' t) \<le> 258 * int (length (cur_toks t))"
    and t8: "nblk_ok (rsync_'' t) (length inp) bl (nat (int off + sint (block_start_'' t)))"
    using tk unfolding tok_inv_def S_def by blast+
  show "fb_pre t" by (timed2 30 \<open>rule blk_st_fb_pre[OF bs]\<close>)
  show "bw_ok (nfb 0 bl) t" "0 \<le> sint (compressed_len_'' t)"
    using o unfolding out_inv_def by blast+
  show "omem_ok t" using m unfolding mem_inv_def by (timed2 30 \<open>blast\<close>)
  have wi: "unat (src_pos_'' t) = off + S + unat (lookahead_'' t)" "unat (src_pos_'' t) \<le> length inp"
    "\<forall>i < S + unat (lookahead_'' t). wb t i = inp ! (off + i)"
    using w unfolding win_inv_def S_def by blast+
  have li: "unat (src_len_'' t) = length inp"
    using m unfolding mem_inv_def by (timed2 30 \<open>blast\<close>)
  have il: "length inp < 2 ^ 59"
    using m unfolding mem_inv_def by (timed2 30 \<open>blast\<close>)
  have dz: "lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' t))) inp)"
    using tk unfolding tok_inv_def by blast
  have tn: "toks_len (concat (map blk_toks bl)) \<le> length inp"
    using lz_decode_len[OF dz] by simp
  have Pn: "nat (int off + sint (block_start_'' t)) \<le> length inp"
    using t1 t2 wi(1,2) by (timed2 30 \<open>linarith\<close>)
  have "sint (compressed_len_'' t) \<le> 9222246136947933184"
  proof (cases "rsync_'' t = 0")
    case True
    have "4096 * length bl < 2 ^ 59"
      using t8 True Pn il unfolding nblk_ok_def by (timed2 30 \<open>simp\<close>)
    then have lb: "int (length bl) \<le> 140737488355328"
      by (timed2 30 \<open>simp\<close>)
    have tl: "int (toks_len (concat (map blk_toks bl))) < 576460752303423488"
      using tn il by simp
    show ?thesis
      using o tl lb unfolding out_inv_def by (timed2 30 \<open>linarith\<close>)
  next
    case False
    have lb: "length bl \<le> 2 * length inp" and il4: "length inp < 2 ^ 54"
      using t8 False Pn unfolding nblk_ok_def by (timed2 30 \<open>simp_all\<close>)
    then have lb': "int (length bl) \<le> 36028797018963968" and tl: "int (toks_len (concat (map blk_toks bl))) < 18014398509481984"
      using tn by simp_all
    show ?thesis
      using o tl lb' unfolding out_inv_def by (timed2 30 \<open>linarith\<close>)
  qed
  then show "sint (compressed_len_'' t) \<le> 2 ^ 63 - 2 ^ 50"
    by simp
  have ss: "long_val_u32 (strstart_'' t) = int S"
    unfolding S_def by (rule long_val_u32_small) (use Sb in \<open>simp add: S_def\<close>)
  have lc: "length (cur_toks t) \<le> 32767"
    by (timed2 30 \<open>rule blk_st_last_lit[OF bs]\<close>)
  show "- long_max - 1 \<le> long_val_u32 (strstart_'' t) - sint (block_start_'' t)" "long_val_u32 (strstart_'' t) - sint (block_start_'' t) \<le> long_max"
    unfolding ss using t1 t4 lc by (timed2 30 \<open>simp_all add: INT_MAX_def LONG_MAX_def\<close>)
  assume ne: "fb_buf t \<noteq> - 1"
  then have b0: "0 \<le> sint (block_start_'' t)" and fb: "fb_buf t = sint (block_start_'' t)"
    unfolding fb_buf_def by (timed2 30 \<open>simp_all add: word_sle_eq split: if_splits\<close>)
  define B where "B = nat (sint (block_start_'' t))"
  have Bi: "sint (block_start_'' t) = int B" using b0 unfolding B_def by (timed2 30 \<open>simp\<close>)
  have BS: "B \<le> S" using t1 Bi by (timed2 30 \<open>simp\<close>)
  have us: "unat (SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)) = B"
    unfolding B_def by (timed2 30 \<open>rule unat_scast_nonneg_l[OF b0]\<close>)
  have usl: "unat sl = S - B"
    unfolding sl_def S_def using us BS unfolding S_def by (timed2 30 \<open>simp add: unat_sub word_le_nat_alt\<close>)
  have v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
    and dj: "\<forall>j < 65536. \<not> in_buf (outbuf_'' t) 32768 (window_'' t +\<^sub>p int j) \<and>
        \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int j) \<and>
        \<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j)"
    using m unfolding mem_inv_def by blast+
  have wo: "win_ok t B (S - B)"
    unfolding win_ok_def
  proof (intro allI impI)
    fix j assume j: "j < S - B"
    then have "B + j < 65536" using Sb by (timed2 30 \<open>simp\<close>)
    then show "IS_VALID(8 word) t (window_'' t +\<^sub>p int (B + j)) \<and>
        \<not> in_buf (outbuf_'' t) 32768 (window_'' t +\<^sub>p int (B + j)) \<and>
        \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int (B + j))"
      using v8 dj by (timed2 30 \<open>blast\<close>)
  qed
  show "0 \<le> fb_buf t \<and> win_ok t (nat (fb_buf t)) (unat sl) \<and> nat (fb_buf t) + unat sl < 2 ^ 32 \<and> unat sl < 65536"
    unfolding fb usl using b0 wo BS Sb unfolding B_def[symmetric] by (timed2 30 \<open>simp\<close>)
  have wbs: "wbytes t B (S - B) = take (S - B) (drop (off + B) inp)"
  proof (rule nth_equalityI)
    show "length (wbytes t B (S - B)) = length (take (S - B) (drop (off + B) inp))"
      unfolding wbytes_def using wi(1,2) BS by (timed2 30 \<open>simp\<close>)
    fix j assume "j < length (wbytes t B (S - B))"
    then have j: "j < S - B" unfolding wbytes_def by (timed2 30 \<open>simp\<close>)
    have "wb t (B + j) = inp ! (off + (B + j))" using wi(3) j by (timed2 30 \<open>simp\<close>)
    moreover have "off + B + j < length inp" using wi(1,2) j by (timed2 30 \<open>simp\<close>)
    ultimately show "wbytes t B (S - B) ! j = take (S - B) (drop (off + B) inp) ! j"
      unfolding wbytes_def wb_def using j by (timed2 30 \<open>simp add: add.assoc\<close>)
  qed
  have "take (off + B) inp @ take (S - B) (drop (off + B) inp) = take (off + S) inp"
  proof -
    have "off + S = (off + B) + (S - B)" using BS by simp
    then show ?thesis by (simp only: take_add)
  qed
  then show "take (nat (int off + sint (block_start_'' t))) inp @ wbytes t (nat (fb_buf t)) (unat sl) = take (off + S) inp"
    unfolding fb usl Bi wbs[symmetric] B_def[symmetric] using Bi by (timed2 30 \<open>simp add: nat_int_add\<close>)
qed

definition tl_flush :: "int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "tl_flush flush = do { guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> long_val_u32 (strstart_'' s) - sint (block_start_'' s)); guard (\<lambda>s::lifted_globals. long_val_u32 (strstart_'' s) - sint (block_start_'' s) \<le> long_max); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < flush); guard (\<lambda>s::lifted_globals. flush \<le> INT_MAX + 1); buf::int \<leftarrow> gets (\<lambda>s::lifted_globals. if 0 \<le>s block_start_'' s then sint (block_start_'' s) else sint (- 1 :: addr_bitsize signed word)); stored_len::ulg \<leftarrow> gets (\<lambda>s::lifted_globals. ulg_of_u32 (strstart_'' s) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' s)); r::int \<leftarrow> flush_block' buf stored_len (flush - 1) 0; modify (\<lambda>s::lifted_globals. s\<lparr>block_start_'' := UCAST(32 \<rightarrow> addr_bitsize signed) (strstart_'' s)\<rparr>) }"

lemma df_tail_split: "df_tail flush match_length = do { unless (flush = 0) (tl_flush flush); whileLoop (\<lambda>(_::unit) s::lifted_globals. lookahead_'' s < (0x106::32 word) \<and> eofile_'' s = 0) (\<lambda>_. fill_window') (); return (flush, match_length) }"
  unfolding df_tail_def tl_flush_def by (rule refl)

lemma sint_ucast_small:
  fixes x :: "32 word"
  assumes "unat x < 2 ^ 31"
  shows "sint (UCAST(32 \<rightarrow> 32 signed) x) = int (unat x)"
proof -
  have u: "unat (UCAST(32 \<rightarrow> 32 signed) x) = unat x"
    by (simp add: unat_ucast_up_simp is_up_def)
  have "UCAST(32 \<rightarrow> 32 signed) x < 2 ^ 31"
    using assms u by (simp add: word_less_nat_alt)
  then have nm: "\<not> msb (UCAST(32 \<rightarrow> 32 signed) x)"
    by (intro not_msb_from_less) simp
  have "sint (UCAST(32 \<rightarrow> 32 signed) x) = uint (UCAST(32 \<rightarrow> 32 signed) x)"
    by (rule sint_eq_uint[OF nm])
  also have "\<dots> = int (unat (UCAST(32 \<rightarrow> 32 signed) x))"
    by (rule uint_nat)
  finally show ?thesis
    unfolding u .
qed

lemma sint_ucast_64:
  fixes x :: "32 word"
  shows "sint (UCAST(32 \<rightarrow> 64 signed) x) = int (unat x)"
proof -
  have "sint (UCAST(32 \<rightarrow> 64 signed) x) = uint x"
    by (rule sint_ucast_eq_uint) (simp add: is_down)
  then show ?thesis
    by (simp only: uint_nat)
qed

lemma sint_ucast_l:
  fixes x :: "32 word" assumes "unat x < 2 ^ 31"
  shows "sint (UCAST(32 \<rightarrow> addr_bitsize signed) x) = int (unat x)"
  if_architecture_by (ARM, ARM_HYP) (rule sint_ucast_small[OF assms])

lemma sint_ucast_l:
  fixes x :: "32 word" assumes "unat x < 2 ^ 31"
  shows "sint (UCAST(32 \<rightarrow> addr_bitsize signed) x) = int (unat x)"
  if_architecture_by (ARM64, RISCV64, X64) (rule sint_ucast_64)

lemma bw_ok_bs [simp]:
  fixes y :: lifted_globals
  shows "bw_ok B (block_start_''_update g y) = bw_ok B y"
proof
  assume "bw_ok B (block_start_''_update g y)"
  from bw_ok_local[OF this] show "bw_ok B y" by simp
next
  assume "bw_ok B y"
  from bw_ok_local[OF this] show "bw_ok B (block_start_''_update g y)" by simp
qed

lemma dframe_rs: "dframe t t1 \<Longrightarrow> rsync_'' t1 = rsync_'' t \<and> rsync_chunk_end_'' t1 = rsync_chunk_end_'' t"
  unfolding dframe_def by (auto simp: lz_sel_def)

lemma dframe_crc: "dframe t t1 \<Longrightarrow> crc_'' t1 = crc_'' t \<and> bytes_in_'' t1 = bytes_in_'' t"
  unfolding dframe_def by (auto simp: lz_sel_def)

lemma dframe_sel:
  fixes t t1 :: lifted_globals
  assumes "dframe t t1"
  shows "window_'' t1 = window_'' t" "prev_'' t1 = prev_'' t" "inbuf_'' t1 = inbuf_'' t" "d_buf_'' t1 = d_buf_'' t"
    "outbuf_'' t1 = outbuf_'' t" "dst_'' t1 = dst_'' t" "dst_cap_'' t1 = dst_cap_'' t"
    "src_'' t1 = src_'' t" "src_len_'' t1 = src_len_'' t" "src_pos_'' t1 = src_pos_'' t"
    "strstart_'' t1 = strstart_'' t" "lookahead_'' t1 = lookahead_'' t" "block_start_'' t1 = block_start_'' t"
    "match_start_'' t1 = match_start_'' t" "prev_length_'' t1 = prev_length_'' t" "ins_h_'' t1 = ins_h_'' t"
    "eofile_'' t1 = eofile_'' t" "heap_w16 t1 = heap_w16 t"
    "\<And>p. IS_VALID(8 word) t1 p = IS_VALID(8 word) t p" "\<And>p. IS_VALID(16 word) t1 p = IS_VALID(16 word) t p"
    "\<And>p. \<not> in_buf (outbuf_'' t) 32768 p \<Longrightarrow> \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<Longrightarrow> heap_w8 t1 p = heap_w8 t p"
proof -
  have q: "lz_sel t1 = lz_sel t" and h: "\<forall>p. \<not> in_buf (outbuf_'' t) 32768 p \<and> \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<longrightarrow>
        heap_w8 t1 p = heap_w8 t p"
    using assms unfolding dframe_def by blast+
  then show "window_'' t1 = window_'' t" "prev_'' t1 = prev_'' t" "inbuf_'' t1 = inbuf_'' t" "d_buf_'' t1 = d_buf_'' t"
    "outbuf_'' t1 = outbuf_'' t" "dst_'' t1 = dst_'' t" "dst_cap_'' t1 = dst_cap_'' t"
    "src_'' t1 = src_'' t" "src_len_'' t1 = src_len_'' t" "src_pos_'' t1 = src_pos_'' t"
    "strstart_'' t1 = strstart_'' t" "lookahead_'' t1 = lookahead_'' t" "block_start_'' t1 = block_start_'' t"
    "match_start_'' t1 = match_start_'' t" "prev_length_'' t1 = prev_length_'' t" "ins_h_'' t1 = ins_h_'' t"
    "eofile_'' t1 = eofile_'' t" "heap_w16 t1 = heap_w16 t"
    by (simp_all add: lz_sel_def)
  have "(\<lambda>p. IS_VALID(8 word) t1 p) = (\<lambda>p. IS_VALID(8 word) t p)" "(\<lambda>p. IS_VALID(16 word) t1 p) = (\<lambda>p. IS_VALID(16 word) t p)"
    using q by (simp_all add: lz_sel_def)
  then show "\<And>p. IS_VALID(8 word) t1 p = IS_VALID(8 word) t p" "\<And>p. IS_VALID(16 word) t1 p = IS_VALID(16 word) t p"
    by (simp_all add: fun_eq_iff)
  show "\<And>p. \<not> in_buf (outbuf_'' t) 32768 p \<Longrightarrow> \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) p \<Longrightarrow> heap_w8 t1 p = heap_w8 t p"
    using h by blast
qed

lemma flush_frame:
  fixes t t1 :: lifted_globals
  assumes m: "mem_inv inp t" and fr: "dframe t t1" and om: "omem_ok t1"
  shows "mem_inv inp t1" "\<forall>i < 65536. wb t1 i = wb t i" "\<forall>i. pv t1 i = pv t i"
proof -
  note D = dframe_sel[OF fr]
  have mi: "\<forall>j < 65536. \<not> in_buf (outbuf_'' t) 32768 (window_'' t +\<^sub>p int j) \<and>
        \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (window_'' t +\<^sub>p int j) \<and>
        \<not> in_buf (inbuf_'' t) 32768 (window_'' t +\<^sub>p int j)"
    "\<forall>k < length inp. \<not> in_buf (outbuf_'' t) 32768 (src_'' t +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (src_'' t +\<^sub>p int k) \<and>
        \<not> in_buf (inbuf_'' t) 32768 (src_'' t +\<^sub>p int k)"
    "bytes_at t (src_'' t) inp"
    using m unfolding mem_inv_def by blast+
  show "\<forall>i < 65536. wb t1 i = wb t i"
    unfolding wb_def D(1) using mi(1) D(21) by blast
  show "\<forall>i. pv t1 i = pv t i"
    unfolding pv_def D(2) D(18) by simp
  have "bytes_at t1 (src_'' t1) inp"
    using mi(2,3) D(21) D(8) D(19) unfolding bytes_at_def by simp
  moreover have "buf_mem t1"
    using buf_mem_dframe[OF fr] m unfolding mem_inv_def by simp
  ultimately show "mem_inv inp t1"
    using m om unfolding mem_inv_def D(1-10) D(19,20) by simp
qed

lemma flush_new:
  fixes t t1 :: lifted_globals
  defines "S \<equiv> unat (strstart_'' t)" and "sl \<equiv> ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)"
    and "t2 \<equiv> block_start_''_update (\<lambda>_. UCAST(32 \<rightarrow> addr_bitsize signed) (strstart_'' t1)) t1"
  assumes d: "dfi0 inp off bl J t" and Sb: "S < 65536" and n: "1 \<le> unat (last_lit_'' t)"
    and n4: "rsync_'' t = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' t) \<and> pd = 0"
    and fp: "fb_post t (nfb 0 bl) (fb_buf t) sl pd 0 t1"
  shows "\<exists>bs. dfi0 inp off (bl @ bs) J t2" "unat (last_lit_'' t2) = 0"
    "strstart_'' t2 = strstart_'' t" "lookahead_'' t2 = lookahead_'' t" "eofile_'' t2 = eofile_'' t"
    "src_pos_'' t2 = src_pos_'' t" "ins_h_'' t2 = ins_h_'' t" "prev_length_'' t2 = prev_length_'' t"
    "ih t \<Longrightarrow> ih t2" "dstc t2 = dstc t" "rsync_chunk_end_'' t2 = rsync_chunk_end_'' t"
proof -
  have m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t J S (epad t)" and tk: "tok_inv inp off bl t"
    and o: "out_inv bl t"
    using d unfolding dfi0_def S_def by blast+
  obtain b x where bok: "blk_ok b"
    and bt: "blk_toks b = cur_toks t \<or> (fb_buf t \<noteq> - 1 \<and> b = Stored (wbytes t (nat (fb_buf t)) (unat sl)))"
    and xp: "x \<longrightarrow> pd \<noteq> 0"
    and bw: "bw_ok (fb_bits (nfb 0 bl) 0 b @ (if x then blk_bits (length (fb_bits (nfb 0 bl) 0 b)) 0 (Stored []) else [])) t1"
    and om: "omem_ok t1" and fr: "dframe t t1" and bi: "blk_init t1"
    and tb: "tables_ok t1" "static_ok t1" "descs_ok t1"
    and cl: "0 \<le> sint (compressed_len_'' t1)" "sint (compressed_len_'' t1) \<le> sint (compressed_len_'' t) + 14 * int (toks_len (blk_toks b)) + 128 +
       (if x then 128 else 0)"
    using fp unfolding fb_post_def by blast
  define bs where "bs = b # (if x then [Stored []] else [])"
  have rs1: "rsync_'' t1 = rsync_'' t"
    using dframe_rs[OF fr] by simp
  note D = dframe_sel[OF fr]
  note FF = flush_frame[OF m fr om]
  have et1: "etabs_ok t1"
  proof -
    have "etabs_ok t"
      using tk unfolding tok_inv_def blk_st_def by blast
    moreover have "lz_sel t1 = lz_sel t"
      using fr unfolding dframe_def by blast
    ultimately show ?thesis
      using etabs_lz by blast
  qed
  have bst1: "blk_st t1 \<and> cur_toks t1 = []"
    by (rule blk_st_init[OF bi tb]) (use FF(1) et1 in \<open>simp_all add: mem_inv_def\<close>)
  have bst2: "blk_st t2" "cur_toks t2 = []"
    using blk_st_local[of t1 t2] bst1 unfolding t2_def by simp_all
  show ll: "unat (last_lit_'' t2) = 0"
    using bi unfolding t2_def blk_init_def by simp
  show q: "strstart_'' t2 = strstart_'' t" "lookahead_'' t2 = lookahead_'' t" "eofile_'' t2 = eofile_'' t"
    "src_pos_'' t2 = src_pos_'' t" "ins_h_'' t2 = ins_h_'' t" "prev_length_'' t2 = prev_length_'' t"
    unfolding t2_def using D by simp_all
  show "dstc t2 = dstc t" unfolding t2_def using D(6,7) by simp
  show "rsync_chunk_end_'' t2 = rsync_chunk_end_'' t" unfolding t2_def using dframe_rs[OF fr] by simp
  have wb2: "\<forall>i < 65536. wb t2 i = wb t i"
    unfolding t2_def using FF(2) by simp
  have ep: "epad t2 = epad t"
    unfolding epad_def q ..
  have bs2: "sint (block_start_'' t2) = int S"
  proof -
    have "sint (UCAST(32 \<rightarrow> addr_bitsize signed) (strstart_'' t)) = int S"
      unfolding S_def by (rule sint_ucast_l) (use Sb in \<open>simp add: S_def\<close>)
    then show ?thesis unfolding t2_def using D(11) by simp
  qed
  have mi2: "mem_inv inp t2"
  proof -
    have "mem_inv inp t2 = mem_inv inp t1"
      unfolding t2_def mem_inv_def bytes_at_def omem_ok_def valid_buf_def buf_mem_def by simp
    then show ?thesis using FF(1) by simp
  qed
  have wi: "win_inv inp off t"
    using w .
  have wa: "S + unat (lookahead_'' t) \<le> 65536"
    "unat (src_pos_'' t) = off + S + unat (lookahead_'' t)" "unat (src_pos_'' t) \<le> length inp"
    "\<forall>i < S + unat (lookahead_'' t). wb t i = inp ! (off + i)"
    "eofile_'' t = 0 \<or> (eofile_'' t = 1 \<and> unat (src_pos_'' t) = length inp \<and> S + unat (lookahead_'' t) + 2 \<le> 65536)"
    using w unfolding win_inv_def S_def by blast+
  have rd2: "rd_ok inp t2"
  proof -
    have "crc_'' t2 = crc_'' t" "bytes_in_'' t2 = bytes_in_'' t"
      unfolding t2_def using dframe_crc[OF fr] by simp_all
    then have "rd_ok inp t2 = rd_ok inp t"
      by (rule rd_ok_cong[OF q(4)])
    then show ?thesis
      using w unfolding win_inv_def by simp
  qed
  have wi2: "win_inv inp off t2"
    unfolding win_inv_def q using wa wb2 rd2 unfolding S_def by auto
  have E65: "epad t \<le> 65536"
    using wa(1,5) unfolding epad_def S_def by auto
  have ok2: "ins_ok t2 J (unat (strstart_'' t2)) (epad t2)"
  proof -
    have "ins_ok t2 J S (epad t)"
      by (rule ins_ok_window[OF ok]) (use wb2 E65 in \<open>auto simp: t2_def FF(3)\<close>)
    then show ?thesis unfolding ep q S_def .
  qed
  have tk1: "sint (block_start_'' t) \<le> int S" "0 \<le> int off + sint (block_start_'' t)"
    "int (length (cur_toks t)) \<le> int S - sint (block_start_'' t)"
    "lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' t))) inp)"
    "lz_decode (cur_toks t) (take (nat (int off + sint (block_start_'' t))) inp) = Some (take (off + S) inp)"
    "\<forall>b \<in> set bl. blk_ok b" "nblk_ok (rsync_'' t) (length inp) bl (nat (int off + sint (block_start_'' t)))"
    using tk unfolding tok_inv_def S_def by blast+
  have dec: "lz_decode (blk_toks b) (take (nat (int off + sint (block_start_'' t))) inp) = Some (take (off + S) inp)"
    using bt
  proof
    assume "blk_toks b = cur_toks t" then show ?thesis using tk1(5) by simp
  next
    assume a: "fb_buf t \<noteq> - 1 \<and> b = Stored (wbytes t (nat (fb_buf t)) (unat sl))"
    have "take (nat (int off + sint (block_start_'' t))) inp @ wbytes t (nat (fb_buf t)) (unat sl) = take (off + S) inp"
      using fb_args(9)[OF d Sb[unfolded S_def]] a unfolding S_def sl_def by blast
    then show ?thesis using a by (simp add: lz_decode_lits)
  qed
  have ctb: "concat (map blk_toks bs) = blk_toks b"
    unfolding bs_def by simp
  have dec2: "lz_decode (concat (map blk_toks (bl @ bs))) [] = Some (take (nat (int off + sint (block_start_'' t2))) inp)"
    unfolding bs2 using tk1(4) dec ctb by (simp add: lz_decode_append nat_int_add)
  have lc1: "1 \<le> length (cur_toks t)"
    using n by (simp add: length_cur_toks)
  have len2: "nblk_ok (rsync_'' t2) (length inp) (bl @ bs) (nat (int off + sint (block_start_'' t2)))"
  proof (cases "rsync_'' t = 0")
    case True
    have lc: "4096 \<le> length (cur_toks t)" and p0: "pd = 0"
      using n4 True by (simp_all add: length_cur_toks)
    have "4096 * length (bl @ bs) \<le> nat (int off + sint (block_start_'' t2))"
      unfolding bs2 bs_def using tk1(1,2,3,7) lc xp p0 True by (timed2 60 \<open>simp add: nblk_ok_def\<close>)
    then show ?thesis
      using True rs1 unfolding nblk_ok_def t2_def by simp
  next
    case False
    have iP: "int (nat (int off + sint (block_start_'' t))) = int off + sint (block_start_'' t)"
      using tk1(2) by simp
    have P1: "nat (int off + sint (block_start_'' t)) + 1 \<le> off + S"
      using iP tk1(3) lc1 by linarith
    have "length (bl @ bs) \<le> 2 * nat (int off + sint (block_start_'' t2)) \<and> length inp < 2 ^ 54"
      unfolding bs2 bs_def using tk1(7) P1 False by (timed2 60 \<open>(cases x; auto simp: nblk_ok_def)\<close>)
    then show ?thesis
      using False rs1 unfolding nblk_ok_def t2_def by simp
  qed
  have okb: "\<forall>b \<in> set (bl @ bs). blk_ok b"
    using tk1(6) bok unfolding bs_def by auto
  have tk2: "tok_inv inp off (bl @ bs) t2"
    unfolding tok_inv_def bs2 q(1) S_def[symmetric]
    using bst2 dec2[unfolded bs2] len2[unfolded bs2] okb by (simp add: nat_int_add)
  have o2: "out_inv (bl @ bs) t2"
  proof -
    have "bw_ok (nfb 0 (bl @ bs)) t1"
      using bw unfolding bs_def by (timed2 60 \<open>(cases x; simp add: nfb_snoc[of 0 "bl @ [b]", simplified] nfb_snoc fb_bits_def)\<close>)
    moreover have "sint (compressed_len_'' t) \<le> 14 * int (toks_len (concat (map blk_toks bl))) + 128 * int (length bl)"
      using o unfolding out_inv_def by blast
    ultimately show ?thesis
      unfolding out_inv_def t2_def using cl ctb unfolding bs_def by (timed2 60 \<open>(cases x; simp add: algebra_simps)\<close>)
  qed
  show "\<exists>bs. dfi0 inp off (bl @ bs) J t2"
    unfolding dfi0_def using mi2 wi2 ok2 tk2 o2 by blast
  show "ih t \<Longrightarrow> ih t2"
  proof -
    assume ih: "ih t"
    show "ih t2"
      unfolding ih_def q
    proof
      assume a: "1 \<le> unat (lookahead_'' t) \<and> unat (strstart_'' t) + 2 \<le> epad t2"
      then have "S + 2 \<le> epad t" unfolding ep S_def by simp
      then have "wb t2 S = wb t S" "wb t2 (S + 1) = wb t (S + 1)"
        using wb2 E65 by simp_all
      moreover obtain h where "ins_h_'' t = upd_h (upd_h h (wb t S)) (wb t (S + 1))"
        using ih a unfolding ih_def ep S_def by blast
      ultimately show "\<exists>h. ins_h_'' t = upd_h (upd_h h (wb t2 (unat (strstart_'' t)))) (wb t2 (unat (strstart_'' t) + 1))"
        unfolding S_def by metis
    qed
  qed
qed

lemma tl_flush_correct:
  fixes t :: lifted_globals
  assumes d: "dfi0 inp off bl J t" and Sb: "unat (strstart_'' t) < 65536" and n: "1 \<le> unat (last_lit_'' t)"
    and f: "f = 1 \<or> f = 2" and n4: "rsync_'' t = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' t) \<and> f - 1 = 0"
  shows "tl_flush f \<bullet> t \<lbrace>\<lambda>r t2. r = Result () \<and> (\<exists>bs. dfi0 inp off (bl @ bs) J t2) \<and> unat (last_lit_'' t2) = 0 \<and>
    strstart_'' t2 = strstart_'' t \<and> lookahead_'' t2 = lookahead_'' t \<and> eofile_'' t2 = eofile_'' t \<and>
    src_pos_'' t2 = src_pos_'' t \<and> ins_h_'' t2 = ins_h_'' t \<and> prev_length_'' t2 = prev_length_'' t \<and> (ih t \<longrightarrow> ih t2) \<and>
    dstc t2 = dstc t \<and> rsync_chunk_end_'' t2 = rsync_chunk_end_'' t\<rbrace>"
proof -
  note FA = fb_args[OF d Sb]
  show ?thesis
    unfolding tl_flush_def fb_buf_def[symmetric]
    apply runs_to_vcg
    subgoal using FA(6) .
    subgoal using FA(7) .
    subgoal using f by (auto simp: INT_MAX_def)
    subgoal using f by (auto simp: INT_MAX_def)
    apply (rule runs_to_weaken[OF flush_block'_correct[OF FA(1-3) _ _ FA(4,5) FA(8)]])
    subgoal by simp
    subgoal by simp
    subgoal by assumption
    subgoal premises p for r t1
    proof -
      have fp: "fb_post t (nfb 0 bl) (fb_buf t) (ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)) (f - 1) 0 t1"
        and r: "\<exists>v. r = Result v"
        using p by simp_all
      note FN = flush_new[OF d Sb n n4 fp]
      show ?thesis
        using r apply clarsimp
        apply (insert FN)
        apply runs_to_vcg
        by (timed2 30 \<open>simp_all\<close>) blast
    qed
    done
qed

definition tail_post :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "tail_post inp off t t' \<longleftrightarrow> (\<exists>off' bl' J'. dfi0 inp off' bl' J' t' \<and> off' + unat (strstart_'' t') = off + unat (strstart_'' t)) \<and>
     ih t' \<and> (262 \<le> unat (lookahead_'' t') \<or> eofile_'' t' \<noteq> 0) \<and> unat (last_lit_'' t') < 32767 \<and>
     prev_length_'' t' = prev_length_'' t \<and> dstc t' = dstc t"

lemma df_tail_correct:
  fixes t :: lifted_globals
  assumes d: "dfi0 inp off bl J t" and ihs: "ih t" and l2: "2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0"
    and fl: "(fl = 0 \<or> fl = 1 \<or> fl = 2) \<and> (unat (last_lit_'' t) = 32767 \<longrightarrow> fl \<noteq> 0) \<and>
      (fl = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' t)) \<and> (fl = 2 \<longrightarrow> rsync_'' t \<noteq> 0 \<and> 1 \<le> unat (last_lit_'' t))"
  shows "df_tail fl ml \<bullet> t \<lbrace>\<lambda>r t'. r = Result (fl, ml) \<and> tail_post inp off t t'\<rbrace>"
proof -
  have w: "win_inv inp off t" and tk: "tok_inv inp off bl t"
    using d unfolding dfi0_def by blast+
  have Sb: "unat (strstart_'' t) < 65536"
    using w l2 unfolding win_inv_def by auto
  have lt: "unat (last_lit_'' t) \<le> 32767"
    using tk unfolding tok_inv_def blk_st_def by blast
  show ?thesis
  proof (cases "fl \<noteq> 0")
    case True
    have f: "fl = 1 \<or> fl = 2" using fl True by simp
    have n1: "1 \<le> unat (last_lit_'' t)" using fl f by auto
    have n4: "rsync_'' t = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' t) \<and> fl - 1 = 0" using fl f by auto
    have e: "df_tail fl ml = do { tl_flush fl;
        whileLoop (\<lambda>(_::unit) s::lifted_globals. lookahead_'' s < (0x106::32 word) \<and> eofile_'' s = 0) (\<lambda>_. fill_window') ();
        return (fl, ml) }"
      unfolding df_tail_split using True by simp
    show ?thesis
      unfolding e
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF tl_flush_correct[OF d Sb n1 f n4]])
      subgoal premises p for r t2
      proof -
        obtain bs where d2: "dfi0 inp off (bl @ bs) J t2" and r: "r = Result ()"
          and q: "unat (last_lit_'' t2) = 0" "strstart_'' t2 = strstart_'' t" "lookahead_'' t2 = lookahead_'' t"
            "eofile_'' t2 = eofile_'' t" "prev_length_'' t2 = prev_length_'' t" "ih t2" "dstc t2 = dstc t"
          using p ihs by blast
        have c: "True \<longrightarrow> (2 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0) \<and> ih t2"
          using q l2 by simp
        show ?thesis
          unfolding r
          apply simp
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF fill_loop[OF d2 c]])
          apply clarsimp
          apply runs_to_vcg
          unfolding tail_post_def using q by auto
      qed
      done
  next
    case False
    then have f0: "fl = 0" by simp
    have n0: "unat (last_lit_'' t) \<noteq> 32767" using fl f0 by auto
    have c: "True \<longrightarrow> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> ih t"
      using l2 ihs by simp
    show ?thesis
      unfolding df_tail_split f0
      apply simp
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF fill_loop[OF d c]])
      apply clarsimp
      apply runs_to_vcg
      unfolding tail_post_def using n0 lt by auto
  qed
qed

section \<open>The main loop of \<open>deflate_fast\<close>\<close>

lemma lz_parts:
  fixes t t' :: lifted_globals
  assumes d: "dfi0 inp off bl I t" and lz: "lz_erase t' = lz_erase t" and w: "wb t' = wb t"
    and f: "strstart_'' t' = strstart_'' t" "lookahead_'' t' = lookahead_'' t" "eofile_'' t' = eofile_'' t"
      "src_pos_'' t' = src_pos_'' t" "block_start_'' t' = block_start_'' t"
  shows "mem_inv inp t'" "win_inv inp off t'" "tok_inv inp off bl t'" "out_inv bl t'"
    "last_lit_'' t' = last_lit_'' t" "prev_length_'' t' = prev_length_'' t" "epad t' = epad t"
proof -
  have m: "mem_inv inp t" and wi: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    using d unfolding dfi0_def by blast+
  note LF = lz_frame[OF lz m]
  note LS = lz_erase_sel[OF lz]
  have bs: "blk_st t" using tk unfolding tok_inv_def by blast
  show "mem_inv inp t'" by (rule LF(1))
  have rd: "rd_ok inp t' = rd_ok inp t"
    using lz_erase_crc[OF lz] by (intro rd_ok_cong[OF f(4)]) simp_all
  show "win_inv inp off t'" using wi unfolding win_inv_def f w rd .
  show "tok_inv inp off bl t'" using tk LF(2)[OF bs] LF(3)[OF bs] lz_erase_rs[OF lz] unfolding tok_inv_def f by simp
  show "out_inv bl t'" using o LF(4) LF(5) unfolding out_inv_def by simp
  show "last_lit_'' t' = last_lit_'' t" "prev_length_'' t' = prev_length_'' t" using LS by simp_all
  show "epad t' = epad t" unfolding epad_def f ..
qed

lemma dfi0_pl:
  fixes t :: lifted_globals
  assumes d: "dfi0 inp off bl I t"
  shows "dfi0 inp off bl I (prev_length_''_update g t)" "ih (prev_length_''_update g t) = ih t"
proof -
  define t' where "t' = prev_length_''_update g t"
  have m: "mem_inv inp t" and wi: "win_inv inp off t" and ok: "ins_ok t I (unat (strstart_'' t)) (epad t)"
    and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    using d unfolding dfi0_def by blast+
  have bs: "blk_st t" using tk unfolding tok_inv_def by (timed2 30 \<open>blast\<close>)
  have wb: "wb t' = wb t" and pv: "pv t' = pv t" and ep: "epad t' = epad t"
    unfolding t'_def by (timed2 30 \<open>simp_all add: wb_def pv_def epad_def fun_eq_iff\<close>)
  have m': "mem_inv inp t'"
    using m unfolding t'_def mem_inv_def bytes_at_def omem_ok_def valid_buf_def buf_mem_def by (timed2 30 \<open>simp\<close>)
  have fq: "strstart_'' t' = strstart_'' t" "lookahead_'' t' = lookahead_'' t" "src_pos_'' t' = src_pos_'' t"
    "eofile_'' t' = eofile_'' t"
    unfolding t'_def by (timed2 30 \<open>simp_all\<close>)
  have rd: "rd_ok inp t' = rd_ok inp t"
    unfolding t'_def rd_ok_def by simp
  have w': "win_inv inp off t'"
    using wi unfolding win_inv_def wb fq rd .
  have ok': "ins_ok t' I (unat (strstart_'' t')) (epad t')"
    using ok unfolding ins_ok_def hsh_def[abs_def] ep wb pv unfolding t'_def by (timed2 30 \<open>simp\<close>)
  have bl: "blk_st t'" "cur_toks t' = cur_toks t"
    using blk_st_local[OF bs, of t'] unfolding t'_def by (timed2 30 \<open>simp_all\<close>)
  have tk': "tok_inv inp off bl t'"
    using tk bl unfolding tok_inv_def unfolding t'_def by (timed2 30 \<open>simp\<close>)
  have o': "out_inv bl t'"
    using o bw_ok_local[of _ t t'] unfolding out_inv_def t'_def by (timed2 30 \<open>simp\<close>)
  show "dfi0 inp off bl I (prev_length_''_update g t)"
    using m' w' ok' tk' o' unfolding dfi0_def t'_def by (timed2 30 \<open>blast\<close>)
  show "ih (prev_length_''_update g t) = ih t"
    unfolding ih_def epad_def wb_def by (timed2 30 \<open>simp\<close>)
qed

lemma ins_match_correct:
  fixes t :: lifted_globals and ml :: "32 word"
  defines "S \<equiv> unat (strstart_'' t)"
  assumes d: "dfi0 inp off bl I t" and ihs: "ih t" and L1: "1 \<le> unat (lookahead_'' t)"
    and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0" and pl: "prev_length_'' t = 2" and ml: "unat ml < 3"
    and ll: "unat (last_lit_'' t) < 32767"
  shows "(do { hh \<leftarrow> df_ins; df_match hh ml }) \<bullet> t \<lbrace>\<lambda>r t1. \<exists>ml'. r = Result ml' \<and> em_pre inp off bl (insert S I) ml' t1 \<and>
    src_pos_'' t1 = src_pos_'' t \<and> strstart_'' t1 = strstart_'' t \<and> lookahead_'' t1 = lookahead_'' t \<and>
    eofile_'' t1 = eofile_'' t \<and> block_start_'' t1 = block_start_'' t \<and> dstc t1 = dstc t\<rbrace>"
proof -
  have m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t I S (epad t)"
    using d unfolding dfi0_def S_def by blast+
  have v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
    using m unfolding mem_inv_def by blast+
  have wa: "S + unat (lookahead_'' t) \<le> 65536"
    "eofile_'' t = 0 \<or> (eofile_'' t = 1 \<and> unat (src_pos_'' t) = length inp \<and> S + unat (lookahead_'' t) + 2 \<le> 65536)"
    using w unfolding win_inv_def S_def by blast+
  have Ed: "epad t = S + unat (lookahead_'' t) + (if eofile_'' t \<noteq> 0 then 2 else 0)"
    unfolding epad_def S_def ..
  have S2: "unat (strstart_'' t) + 2 < 65536" and S3: "S + 3 \<le> epad t"
    using wa Lc L1 Ed unfolding S_def by (timed2 30 \<open>auto\<close>)
  obtain h where ih0: "ins_h_'' t = upd_h (upd_h h (wb t (unat (strstart_'' t)))) (wb t (unat (strstart_'' t) + 1))"
    using ihs L1 S3 unfolding ih_def S_def by (timed2 30 \<open>fastforce\<close>)
  have IS: "I \<subseteq> {..<S}" and J1: "\<forall>h < 32768. pv t (32768 + h) \<noteq> 0 \<longrightarrow> pv t (32768 + h) \<in> I \<and> unat (hsh t (pv t (32768 + h))) = h"
    using ok unfolding ins_ok_def by blast+
  show ?thesis
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF df_ins_correct[OF v8 v16 S2 ih0]])
    subgoal premises p for r t1
    proof -
      obtain hh where r: "r = Result hh" and ip: "ins_post t hh t1" using p by (timed2 30 \<open>blast\<close>)
      define H where "H = hsh t S"
      have q: "ins_h_'' t1 = H" "unat hh = pv t (32768 + unat H)"
        "\<forall>i < 65536. pv t1 i = (if i = 32768 + unat H then S else if i = S mod 32768 then pv t (32768 + unat H) else pv t i)"
        "lz_erase t1 = lz_erase t" "wb t1 = wb t" "strstart_'' t1 = strstart_'' t" "lookahead_'' t1 = lookahead_'' t"
        "eofile_'' t1 = eofile_'' t" "block_start_'' t1 = block_start_'' t" "src_pos_'' t1 = src_pos_'' t"
        "match_start_'' t1 = match_start_'' t"
        using ip unfolding ins_post_def Let_def S_def[symmetric] H_def by blast+
      have S16: "S < 65536" using S2 unfolding S_def by (timed2 30 \<open>simp\<close>)
      have ok1: "ins_ok t1 (insert S I) (S + 1) (epad t)"
        by (rule ins_ok_insert[OF ok S3 S16 _ H_def q(3)]) (use q(5) in simp)
      have Hl: "unat H < 32768" unfolding H_def hsh_def by (timed2 30 \<open>rule hash3_lt\<close>)
      have hsh1: "hsh t1 = hsh t" by (timed2 30 \<open>rule hsh_wb[OF q(5)]\<close>)
      have hhf: "hh \<noteq> 0 \<Longrightarrow> unat hh \<in> I \<and> hsh t1 (unat hh) = hsh t1 S"
      proof -
        assume "hh \<noteq> 0"
        then have "unat hh \<noteq> 0" by (timed2 30 \<open>simp add: unat_eq_zero\<close>)
        then have "pv t (32768 + unat H) \<noteq> 0" using q(2) by (timed2 30 \<open>simp\<close>)
        then have a: "pv t (32768 + unat H) \<in> I" "unat (hsh t (pv t (32768 + unat H))) = unat H"
          using J1 Hl by blast+
        have "unat (hsh t (unat hh)) = unat H" using a(2) q(2) by (timed2 30 \<open>simp\<close>)
        then have "hsh t (unat hh) = H" by (rule word_unat_eq_iff[THEN iffD2])
        then show ?thesis using a(1) q(2) hsh1 unfolding H_def by (timed2 30 \<open>simp\<close>)
      qed
      have S1: "unat (strstart_'' t1) = S" using q(6) unfolding S_def by (timed2 30 \<open>simp\<close>)
      have v8': "\<forall>j < 65536. IS_VALID(8 word) t1 (window_'' t1 +\<^sub>p int j)"
        and v16': "\<forall>j < 65536. IS_VALID(16 word) t1 (prev_'' t1 +\<^sub>p int j)"
        using lz_valid[OF q(4) v8 v16] .
      have pl1: "prev_length_'' t1 = 2" using lz_erase_sel[OF q(4)] pl by (timed2 30 \<open>simp\<close>)
      have ok1': "ins_ok t1 (insert (unat (strstart_'' t1)) I) (unat (strstart_'' t1) + 1) (epad t)" using ok1 S1 by (timed2 30 \<open>simp\<close>)
      have IS': "I \<subseteq> {..<unat (strstart_'' t1)}" using IS S1 by (timed2 30 \<open>simp\<close>)
      have hhf': "hh \<noteq> 0 \<Longrightarrow> unat hh \<in> I \<and> hsh t1 (unat hh) = hsh t1 (unat (strstart_'' t1))" using hhf S1 by (timed2 30 \<open>simp\<close>)
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_weaken[OF df_match_correct[OF v8' v16' pl1 ok1' IS' hhf' ml]])
         apply assumption
        subgoal premises p2 for r2 t2
        proof -
          obtain ml' where r2: "r2 = Result ml'" and mo: "match_ok t1 S (unat (lookahead_'' t1)) ml' t2"
            using p2 S1 by (timed2 30 \<open>auto\<close>)
          obtain ms where t2: "t2 = match_start_''_update (\<lambda>_. ms) t1"
            using mo unfolding match_ok_def by (timed2 30 \<open>blast\<close>)
          have lz2: "lz_erase t2 = lz_erase t" and wb2: "wb t2 = wb t"
            and f2: "strstart_'' t2 = strstart_'' t" "lookahead_'' t2 = lookahead_'' t" "eofile_'' t2 = eofile_'' t"
              "src_pos_'' t2 = src_pos_'' t" "block_start_'' t2 = block_start_'' t"
            unfolding t2 using q by (timed2 30 \<open>simp_all\<close>)
          note LP = lz_parts[OF d lz2 wb2 f2]
          have ok2: "ins_ok t2 (insert S I) (unat (strstart_'' t2) + 1) (epad t2)"
            using ok1 f2(1) LP(7) unfolding t2 S_def by (timed2 30 \<open>simp\<close>)
          have ih2: "ins_h_'' t2 = hsh t2 (unat (strstart_'' t2))"
            using q(1) hsh_wb[OF wb2] f2(1) unfolding t2 H_def S_def by (timed2 30 \<open>simp\<close>)
          have mf: "3 \<le> unat ml' \<longrightarrow> unat ml' \<le> unat (lookahead_'' t2) \<and> unat ml' \<le> 258 \<and>
              0 < unat (match_start_'' t2) \<and> unat (match_start_'' t2) < unat (strstart_'' t2) \<and>
              unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
              (\<forall>k < unat ml'. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))"
            using mo f2 wb2 q(5,7) unfolding match_ok_def Let_def S_def by (timed2 30 \<open>simp\<close>)
          have "em_pre inp off bl (insert S I) ml' t2"
            unfolding em_pre_def using LP(1-6) ok2 ih2 L1 Lc f2 ll pl mf by (timed2 30 \<open>simp\<close>)
          moreover have "dstc t2 = dstc t" using lz_erase_sel(8,9)[OF lz2] by simp
          ultimately show ?thesis using r2 f2 by (timed2 30 \<open>simp\<close>)
        qed
        done
    qed
    done
qed

definition lp_inv :: "byte list \<Rightarrow> int \<times> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lp_inv inp v t \<longleftrightarrow> (\<exists>off bl J. dfi0 inp off bl J t) \<and> ih t \<and> (262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and>
     unat (last_lit_'' t) < 32767 \<and> prev_length_'' t = 2 \<and> unat (snd v) < 3 \<and> (fst v = 0 \<or> fst v = 1 \<or> fst v = 2)"

definition apos :: "lifted_globals \<Rightarrow> nat" where
  "apos t = unat (src_pos_'' t) - unat (lookahead_'' t)"

lemma dfi0_apos:
  assumes "dfi0 inp off bl J t"
  shows "apos t = off + unat (strstart_'' t)" "apos t \<le> length inp"
  using assms unfolding dfi0_def win_inv_def apos_def by auto

lemma df_force_correct:
  "df_force fl \<bullet> t \<lbrace>\<lambda>r t'. \<exists>fl'. r = Result fl' \<and> rs_eq t t' \<and> rsync_'' t' = rsync_'' t \<and>
     (fl' = fl \<or> (fl' = 2 \<and> rsync_'' t \<noteq> 0))\<rbrace>"
  unfolding df_force_def
  apply runs_to_vcg
  using rs_eq_ce[of t] rs_eq_refl[of t] by (timed2 60 \<open>simp_all\<close>)

lemma df_force_exact:
  "df_force fl \<bullet> t \<lbrace>\<lambda>r t'. \<exists>fl'. r = Result fl' \<and>
     (if rsync_'' t \<noteq> 0 \<and> rsync_chunk_end_'' t < ulg_of_u32 (strstart_'' t)
      then fl' = 2 \<and> t' = rsync_chunk_end_''_update (\<lambda>_. 0xFFFFFFFF) t else fl' = fl \<and> t' = t)\<rbrace>"
  unfolding df_force_def
  by (timed2 60 \<open>runs_to_vcg; simp\<close>)

lemma body_correct:
  fixes t :: lifted_globals
  assumes li: "lp_inv inp (fl, ml) t" and L0: "lookahead_'' t \<noteq> 0"
  shows "(do { hh \<leftarrow> df_ins; ml2 \<leftarrow> df_match hh ml; (fl2, ml3) \<leftarrow> df_emit ml2; fl3 \<leftarrow> df_force fl2; df_tail fl3 ml3 }) \<bullet> t
    \<lbrace>\<lambda>r t'. \<forall>v'. r = Result v' \<longrightarrow> lp_inv inp v' t' \<and> length inp - apos t' < length inp - apos t \<and> dstc t' = dstc t\<rbrace>"
proof -
  obtain off bl I where d: "dfi0 inp off bl I t" and ihs: "ih t" and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0"
    and ll: "unat (last_lit_'' t) < 32767" and pl: "prev_length_'' t = 2" and ml: "unat ml < 3"
    using li unfolding lp_inv_def by auto
  have L1: "1 \<le> unat (lookahead_'' t)" using L0 by (simp add: Suc_le_eq unat_gt_0)
  have e: "(do { hh \<leftarrow> df_ins; ml2 \<leftarrow> df_match hh ml; (fl2, ml3) \<leftarrow> df_emit ml2; fl3 \<leftarrow> df_force fl2; df_tail fl3 ml3 }) =
      (do { hh \<leftarrow> df_ins; df_match hh ml }) \<bind> (\<lambda>ml2. df_emit ml2 \<bind> (\<lambda>(fl2, ml3). df_force fl2 \<bind> (\<lambda>fl3. df_tail fl3 ml3)))"
    by (simp add: bind_assoc)
  have ap: "apos t = off + unat (strstart_'' t)" using dfi0_apos[OF d] by simp
  show ?thesis
    unfolding e
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF ins_match_correct[OF d ihs L1 Lc pl ml ll]])
    subgoal premises p for r t1
    proof -
      obtain ml' where r: "r = Result ml'" and ep: "em_pre inp off bl (insert (unat (strstart_'' t)) I) ml' t1"
        and q1: "src_pos_'' t1 = src_pos_'' t" "strstart_'' t1 = strstart_'' t" "lookahead_'' t1 = lookahead_'' t"
          "dstc t1 = dstc t"
        using p by blast
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF df_emit_correct[OF ep]])
        subgoal premises p2 for r2 t2
        proof -
          obtain v where r2: "r2 = Result v" and po: "em_post inp off bl t1 v t2"
            using p2 by blast
          obtain fl2 ml3 where v: "v = (fl2, ml3)" by (cases v)
          obtain J' where d2: "dfi0 inp off bl J' t2" and ih2: "ih t2"
            and l2: "2 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0" and pl2: "prev_length_'' t2 = 2"
            and fl2: "(fl2 = 0 \<or> fl2 = 1) \<and> (unat (last_lit_'' t2) = 32767 \<longrightarrow> fl2 = 1) \<and> (fl2 = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' t2))"
            and ml3: "unat ml3 < 3"
            and sp2: "src_pos_'' t2 = src_pos_'' t1"
            and sl2: "unat (strstart_'' t2) + unat (lookahead_'' t2) = unat (strstart_'' t1) + unat (lookahead_'' t1)"
            and lt2: "unat (lookahead_'' t2) < unat (lookahead_'' t1)" and ds2: "dstc t2 = dstc t1"
            using po unfolding em_post_def v by auto
          have ap2: "apos t2 = off + unat (strstart_'' t2)" using dfi0_apos[OF d2] by simp
          have gt: "apos t < apos t2" using ap ap2 sl2 lt2 q1 by simp
          have tk2: "tok_inv inp off bl t2" and tk1: "tok_inv inp off bl t1"
            using d2 ep unfolding dfi0_def em_pre_def by blast+
          have bs12: "block_start_'' t2 = block_start_'' t1"
            using po unfolding em_post_def by blast
          have nl: "1 \<le> unat (last_lit_'' t2)"
          proof -
            have "sint (block_start_'' t1) \<le> int (unat (strstart_'' t1))"
              using tk1 unfolding tok_inv_def by blast
            moreover have "int (unat (strstart_'' t2)) - sint (block_start_'' t2) \<le> 258 * int (length (cur_toks t2))"
              using tk2 unfolding tok_inv_def by blast
            moreover have "unat (strstart_'' t1) < unat (strstart_'' t2)"
              using sl2 lt2 by simp
            ultimately show ?thesis
              using bs12 unfolding bs12 length_cur_toks by linarith
          qed
          show ?thesis
            unfolding r2 v
            apply simp
            apply (rule runs_to_bind)
            apply (rule runs_to_weaken[OF df_force_correct])
            subgoal premises pf for rf t2'
            proof -
              obtain fl3 where rf: "rf = Result fl3" and rs: "rs_eq t2 t2'" and rr: "rsync_'' t2' = rsync_'' t2"
                and f3: "fl3 = fl2 \<or> (fl3 = 2 \<and> rsync_'' t2 \<noteq> 0)"
                using pf by blast
              note G = rs_frame[OF rs]
              have d2': "dfi0 inp off bl J' t2'" using dfi0_rs[OF rs d2] .
              have ih2': "ih t2'" using ih2 ih_rs[OF rs] by simp
              have l2': "2 \<le> unat (lookahead_'' t2') \<or> eofile_'' t2' \<noteq> 0" using l2 unfolding G .
              have fl3: "(fl3 = 0 \<or> fl3 = 1 \<or> fl3 = 2) \<and> (unat (last_lit_'' t2') = 32767 \<longrightarrow> fl3 \<noteq> 0) \<and>
                  (fl3 = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' t2')) \<and> (fl3 = 2 \<longrightarrow> rsync_'' t2' \<noteq> 0 \<and> 1 \<le> unat (last_lit_'' t2'))"
                using fl2 f3 nl unfolding G by auto
              have ap2': "apos t2' = apos t2" unfolding apos_def G ..
              show ?thesis
                unfolding rf
                apply simp
            apply (rule runs_to_weaken[OF df_tail_correct[OF d2' ih2' l2' fl3]])
            subgoal premises p3 for r3 t3
            proof -
              have r3: "r3 = Result (fl3, ml3)" and tp: "tail_post inp off t2' t3" using p3 by simp_all
              obtain off' bl' J'' where d3: "dfi0 inp off' bl' J'' t3"
                and ab: "off' + unat (strstart_'' t3) = off + unat (strstart_'' t2)"
                and rest: "ih t3" "262 \<le> unat (lookahead_'' t3) \<or> eofile_'' t3 \<noteq> 0" "unat (last_lit_'' t3) < 32767"
                  "prev_length_'' t3 = prev_length_'' t2" "dstc t3 = dstc t2"
                using tp unfolding tail_post_def G by blast
              have ap3: "apos t3 = apos t2" "apos t3 \<le> length inp"
                using dfi0_apos[OF d3] ab ap2 by simp_all
              have "lp_inv inp (fl3, ml3) t3"
                unfolding lp_inv_def using d3 rest pl2 ml3 fl3 by auto
              then show ?thesis using r3 ap3 gt rest(5) ds2 q1(4) by simp
            qed
            done
            qed
            done
        qed
        done
    qed
    done
qed

lemma main_loop:
  fixes t :: lifted_globals
  assumes li: "lp_inv inp (0, 0) t"
  shows "(whileLoop (\<lambda>(fl::int, ml::32 word) s::lifted_globals. lookahead_'' s \<noteq> 0)
    (\<lambda>(fl::int, ml::32 word). do {
       hh::32 word \<leftarrow> df_ins;
       ml2::32 word \<leftarrow> df_match hh ml;
       (fl2::int, ml3::32 word) \<leftarrow> df_emit ml2;
       fl3::int \<leftarrow> df_force fl2;
       df_tail fl3 ml3
     }) (0, 0) :: (int \<times> 32 word, lifted_globals) res_monad) \<bullet> t
    \<lbrace>\<lambda>r t'. \<exists>v. r = Result v \<and> lp_inv inp v t' \<and> lookahead_'' t' = 0 \<and> dstc t' = dstc t\<rbrace>"
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>v t'. lp_inv inp v t' \<and> dstc t' = dstc t" and R = "measure (\<lambda>(_ :: int \<times> 32 word, t :: lifted_globals). length inp - apos t)"])
  subgoal by simp
  subgoal using li by simp
  subgoal for v t' by auto
  subgoal premises p for v t'
  proof -
    obtain fl ml where v: "v = (fl, ml)" by (cases v)
    show ?thesis
      unfolding v prod.case
      apply (rule runs_to_weaken[OF body_correct[OF conjunct1[OF p(2)[unfolded v]] p(1)[unfolded v prod.case]]])
      using p(2) by auto
  qed
  done

definition df_res :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "df_res inp t \<longleftrightarrow> (\<exists>bl pad. bl \<noteq> [] \<and> (\<forall>b \<in> set bl. blk_ok b) \<and> lz_decode (concat (map blk_toks bl)) [] = Some inp \<and>
     bw_ok (blocks_bits 0 bl @ pad) t \<and> length (blocks_bits 0 bl @ pad) mod 8 = 0 \<and> length pad < 8 \<and>
     nblk_ok (rsync_'' t) (length inp) (butlast bl) (length inp)) \<and> bi_valid_'' t = 0 \<and> omem_ok t \<and>
     rd_ok inp t \<and> unat (src_pos_'' t) = length inp"

lemma fb_post_eof:
  assumes "fb_post s B buf sl pad 1 t"
  shows "\<exists>b. blk_ok b \<and> (blk_toks b = cur_toks s \<or> (buf \<noteq> - 1 \<and> b = Stored (wbytes s (nat buf) (unat sl)))) \<and>
      bw_ok (fb_bits B 1 b) t"
    "omem_ok t" "dframe s t" "bi_valid_'' t = 0"
proof -
  obtain b x where a: "blk_ok b" "blk_toks b = cur_toks s \<or> (buf \<noteq> - 1 \<and> b = Stored (wbytes s (nat buf) (unat sl)))"
    "x \<longrightarrow> (1::int) = 0 \<and> pad \<noteq> 0"
    "bw_ok (fb_bits B 1 b @ (if x then blk_bits (length (fb_bits B 1 b)) 0 (Stored []) else [])) t"
    using assms unfolding fb_post_def by (elim conjE exE) blast
  have "bw_ok (fb_bits B 1 b) t" using a(3,4) by simp
  then show "\<exists>b. blk_ok b \<and> (blk_toks b = cur_toks s \<or> (buf \<noteq> - 1 \<and> b = Stored (wbytes s (nat buf) (unat sl)))) \<and>
      bw_ok (fb_bits B 1 b) t"
    using a(1,2) by blast
  show "omem_ok t" "dframe s t" "bi_valid_'' t = 0"
    using assms unfolding fb_post_def by simp_all
qed

lemma df_final_correct:
  fixes t :: lifted_globals
  assumes li: "lp_inv inp (fl, ml) t" and L0: "lookahead_'' t = 0"
  shows "df_final fl \<bullet> t \<lbrace>\<lambda>r t'. (\<exists>x. r = Result x) \<and> df_res inp t' \<and> dframe t t'\<rbrace>"
proof -
  obtain off bl I where d: "dfi0 inp off bl I t" and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0"
    and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2"
    using li unfolding lp_inv_def by (timed2 30 \<open>auto\<close>)
  have e: "eofile_'' t \<noteq> 0" using Lc L0 by (timed2 30 \<open>simp\<close>)
  have w: "win_inv inp off t" and tk: "tok_inv inp off bl t"
    using d unfolding dfi0_def by blast+
  have wa: "unat (src_pos_'' t) = off + unat (strstart_'' t)" "unat (src_pos_'' t) = length inp"
    "unat (strstart_'' t) + 2 \<le> 65536"
    using w e L0 unfolding win_inv_def by (timed2 30 \<open>auto\<close>)
  have Sb: "unat (strstart_'' t) < 65536" using wa by (timed2 30 \<open>simp\<close>)
  note FA = fb_args[OF d Sb]
  have tk1: "lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' t))) inp)"
    "lz_decode (cur_toks t) (take (nat (int off + sint (block_start_'' t))) inp) = Some (take (off + unat (strstart_'' t)) inp)"
    "\<forall>b \<in> set bl. blk_ok b"
    using tk unfolding tok_inv_def by blast+
  have all: "take (off + unat (strstart_'' t)) inp = inp" using wa by (timed2 30 \<open>simp\<close>)
  show ?thesis
    unfolding df_final_def fb_buf_def[symmetric]
    apply runs_to_vcg
    subgoal using FA(6) .
    subgoal using FA(7) .
    subgoal using fl by (timed2 30 \<open>auto simp: INT_MAX_def\<close>)
    subgoal using fl by (timed2 30 \<open>auto simp: INT_MAX_def\<close>)
    apply (rule runs_to_weaken[OF flush_block'_correct[OF FA(1-3) _ _ FA(4,5) FA(8)]])
    subgoal by (timed2 30 \<open>simp\<close>)
    subgoal by (timed2 30 \<open>simp\<close>)
    subgoal by (timed2 30 \<open>assumption\<close>)
    subgoal premises p for r t'
    proof -
      have fpp: "fb_post t (nfb 0 bl) (fb_buf t) (ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)) (fl - 1) 1 t'"
        and r: "\<exists>v. r = Result v"
        using p by simp_all
      obtain b where bok: "blk_ok b"
        and bt: "blk_toks b = cur_toks t \<or> (fb_buf t \<noteq> - 1 \<and> b = Stored (wbytes t (nat (fb_buf t)) (unat (ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)))))"
        and bw: "bw_ok (fb_bits (nfb 0 bl) 1 b) t'"
        using fb_post_eof(1)[OF fpp] by blast
      have om: "omem_ok t'" and fr: "dframe t t'" and bv: "bi_valid_'' t' = 0"
        using fb_post_eof(2-4)[OF fpp] by simp_all
      have dec: "lz_decode (blk_toks b) (take (nat (int off + sint (block_start_'' t))) inp) = Some inp"
        using bt
      proof
        assume "blk_toks b = cur_toks t" then show ?thesis using tk1(2) all by (timed2 30 \<open>simp\<close>)
      next
        assume a: "fb_buf t \<noteq> - 1 \<and> b = Stored (wbytes t (nat (fb_buf t)) (unat (ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t))))"
        have "take (nat (int off + sint (block_start_'' t))) inp @ wbytes t (nat (fb_buf t)) (unat (ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t))) = inp"
          using FA(9) a all by (timed2 30 \<open>simp\<close>)
        then show ?thesis using a by (timed2 30 \<open>simp add: lz_decode_lits\<close>)
      qed
      have dec2: "lz_decode (concat (map blk_toks (bl @ [b]))) [] = Some inp"
        using tk1(1) dec by (timed2 30 \<open>simp add: lz_decode_append\<close>)
      define B' where "B' = nfb 0 bl @ blk_bits (length (nfb 0 bl)) 1 b"
      have fbq: "fb_bits (nfb 0 bl) 1 b = blocks_bits 0 (bl @ [b]) @ replicate ((8 - length B' mod 8) mod 8) False"
        unfolding fb_bits_def Let_def blocks_bits_snoc B'_def by (timed2 30 \<open>simp\<close>)
      have bb: "length B' = length (blocks_bits 0 (bl @ [b]))"
        unfolding B'_def blocks_bits_snoc by (timed2 30 \<open>simp\<close>)
      have m8: "length (blocks_bits 0 (bl @ [b]) @ replicate ((8 - length B' mod 8) mod 8) False) mod 8 = 0"
      proof -
        have k: "(n + (8 - n mod 8) mod 8) mod 8 = 0" for n :: nat
        proof -
          have a: "(n + (8 - n mod 8) mod 8) mod 8 = (n mod 8 + (8 - n mod 8) mod 8) mod 8"
            by (simp add: mod_add_left_eq)
          have "n mod 8 < 8" by simp
          then have "(n mod 8 + (8 - n mod 8) mod 8) mod 8 = 0"
            by (cases "n mod 8 = 0") simp_all
          then show ?thesis using a by simp
        qed
        show ?thesis unfolding bb length_append length_replicate by (rule k)
      qed
      have rd': "rd_ok inp t'" and sp': "unat (src_pos_'' t') = length inp"
      proof -
        have "rd_ok inp t"
          using w unfolding win_inv_def by blast
        moreover have "rd_ok inp t' = rd_ok inp t"
          using dframe_crc[OF fr] by (intro rd_ok_cong[OF dframe_sel(10)[OF fr]]) simp_all
        ultimately show "rd_ok inp t'"
          by simp
        show "unat (src_pos_'' t') = length inp"
          using wa(2) dframe_sel(10)[OF fr] by simp
      qed
      have nb: "nblk_ok (rsync_'' t') (length inp) bl (length inp)"
      proof -
        have a: "nblk_ok (rsync_'' t) (length inp) bl (nat (int off + sint (block_start_'' t)))"
          "sint (block_start_'' t) \<le> int (unat (strstart_'' t))"
          using tk unfolding tok_inv_def by blast+
        have "nat (int off + sint (block_start_'' t)) \<le> length inp"
          using a(2) wa(1,2) by linarith
        then show ?thesis
          using a(1) dframe_rs[OF fr] unfolding nblk_ok_def by (auto split: if_splits)
      qed
      have "df_res inp t'"
        unfolding df_res_def using dec2 bok tk1(3) bw[unfolded fbq] m8 bv om rd' sp'
        by (intro conjI exI[of _ "bl @ [b]"] exI[of _ "replicate ((8 - length B' mod 8) mod 8) False"];
            (simp only: butlast_snoc nb)?) auto
      then show ?thesis using r fr by (timed2 30 \<open>auto\<close>)
    qed
    done
qed

theorem deflate_fast'_correct:
  fixes t :: lifted_globals
  assumes d: "dfi0 inp off bl J t" and ihs: "ih t" and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0"
    and ll: "unat (last_lit_'' t) < 32767"
  shows "deflate_fast' \<bullet> t \<lbrace>\<lambda>r t'. (\<exists>x. r = Result x) \<and> df_res inp t' \<and> dstc t' = dstc t\<rbrace>"
proof -
  define t0 where "t0 = prev_length_''_update (\<lambda>_. 2) t"
  have li: "lp_inv inp (0, 0) t0"
    unfolding lp_inv_def t0_def using dfi0_pl[OF d] ihs Lc ll by auto
  show ?thesis
    unfolding deflate_fast'_split
    apply (rule runs_to_bind)
    apply runs_to_vcg
    apply (fold t0_def)
    apply (rule runs_to_weaken[OF main_loop[OF li]])
    subgoal premises p for r t1
    proof -
      obtain fl ml where r: "r = Result (fl, ml)" and l1: "lp_inv inp (fl, ml) t1" and L0: "lookahead_'' t1 = 0"
        and d1: "dstc t1 = dstc t0"
        using p by auto
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_weaken[OF df_final_correct[OF l1 L0]])
        using d1 dframe_sel(6,7) unfolding t0_def by (timed2 30 \<open>fastforce\<close>)
    qed
    done
qed

end

end
