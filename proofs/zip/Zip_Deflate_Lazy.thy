theory Zip_Deflate_Lazy
  imports Zip_Deflate_Fast
begin

section \<open>Lazy matching: \<open>gzip_deflate\<close> for compression levels 4 to 9\<close>

context zip_pre
begin

subsection \<open>Splitting \<open>gzip_deflate\<close>\<close>

definition lz_match :: "32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "lz_match hash_head = condition (\<lambda>s. hash_head \<noteq> 0 \<and> prev_length_'' s < max_lazy_match_'' s \<and>
       strstart_'' s - hash_head \<le> 0x7EFA \<and> ulg_of_u32 (strstart_'' s) \<le> (0xFEFA::ulg))
     (do {
        ret \<leftarrow> longest_match' hash_head;
        match_length \<leftarrow> return (word_of_int ret :: 32 word);
        match_length \<leftarrow> condition (\<lambda>s. lookahead_'' s < match_length) (gets lookahead_'') (return match_length);
        condition (\<lambda>s. match_length = 3 \<and> 0x1000 < strstart_'' s - match_start_'' s) (return 2) (return match_length)
      })
     (return 2)"

definition lz_rs_roll :: "(unit, lifted_globals) res_monad" where
  "lz_rs_roll = condition (\<lambda>s. rsync_'' s \<noteq> 0)
     (do { start \<leftarrow> gets strstart_''; gets (\<lambda>s. prev_length_'' s + 1) \<bind> rsync_roll' start }) skip"

definition lz_force0 :: "int \<Rightarrow> (int, lifted_globals) res_monad" where
  "lz_force0 fl = condition (\<lambda>s. rsync_'' s \<noteq> 0 \<and> rsync_chunk_end_'' s < ulg_of_u32 (strstart_'' s))
     (do {
        modify (rsync_chunk_end_''_update (\<lambda>old. 0xFFFFFFFF));
        guard (\<lambda>s. - long_max - 1 \<le> long_val_u32 (strstart_'' s) - sint (block_start_'' s));
        guard (\<lambda>s. long_val_u32 (strstart_'' s) - sint (block_start_'' s) \<le> long_max);
        buf \<leftarrow> gets (\<lambda>s. if 0 \<le>s block_start_'' s then sint (block_start_'' s) else sint (- 1 :: addr_bitsize signed word));
        stored_len \<leftarrow> gets (\<lambda>s. ulg_of_u32 (strstart_'' s) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' s));
        r \<leftarrow> flush_block' buf stored_len 1 0;
        modify (\<lambda>s. s\<lparr>block_start_'' := UCAST(32 \<rightarrow> addr_bitsize signed) (strstart_'' s)\<rparr>);
        return 2
      })
     (return fl)"

definition lz_emitm :: "32 word \<Rightarrow> (int \<times> int \<times> 32 word, lifted_globals) res_monad" where
  "lz_emitm prev_match = do {
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match);
     guard (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match \<le> INT_MAX);
     dist \<leftarrow> gets (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match);
     lc \<leftarrow> gets (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (prev_length_'' s) - 3));
     flush \<leftarrow> ct_tally' dist lc;
     modify (\<lambda>s. lookahead_''_update (\<lambda>a. a - (prev_length_'' s - 1)) s);
     modify (prev_length_''_update (\<lambda>a. a - 2));
     lz_rs_roll;
     modify (strstart_''_update (\<lambda>a. a + 1));
     hh \<leftarrow> df_ins;
     modify (prev_length_''_update (\<lambda>a. a - 1));
     whileLoop (\<lambda>_ s. prev_length_'' s \<noteq> 0)
       (\<lambda>_. do {
          modify (strstart_''_update (\<lambda>a. a + 1));
          hh \<leftarrow> df_ins;
          modify (prev_length_''_update (\<lambda>a. a - 1))
        }) ();
     modify (strstart_''_update (\<lambda>a. a + 1));
     flush \<leftarrow> df_force flush;
     unless (flush = 0) (tl_flush flush);
     return (flush, 0, 2)
   }"

definition lz_lit :: "int \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> (int \<times> int \<times> 32 word, lifted_globals) res_monad" where
  "lz_lit fl ma ml = do {
     (flush, match_available) \<leftarrow> condition (\<lambda>s. ma \<noteq> 0)
       (do {
          guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s - 1)));
          lc \<leftarrow> gets (\<lambda>s. uint (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s - 1))));
          flush \<leftarrow> ct_tally' 0 lc;
          flush \<leftarrow> df_force flush;
          unless (flush = 0) (tl_flush flush);
          df_rs_roll 1;
          modify (strstart_''_update (\<lambda>a. a + 1));
          modify (lookahead_''_update (\<lambda>a. a - 1));
          return (flush, ma)
        })
       (do {
          flush \<leftarrow> lz_force0 fl;
          df_rs_roll 1;
          modify (strstart_''_update (\<lambda>a. a + 1));
          modify (lookahead_''_update (\<lambda>a. a - 1));
          return (flush, 1)
        });
     return (flush, match_available, ml)
   }"

definition lz_body :: "int \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> (int \<times> int \<times> 32 word, lifted_globals) res_monad" where
  "lz_body fl ma ml = do {
     hh \<leftarrow> df_ins;
     modify (prev_length_''_update (\<lambda>old. ml));
     pm \<leftarrow> gets match_start_'';
     ml2 \<leftarrow> lz_match hh;
     (fl2, ma2, ml3) \<leftarrow> condition (\<lambda>s. 3 \<le> prev_length_'' s \<and> ml2 \<le> prev_length_'' s) (lz_emitm pm) (lz_lit fl ma ml2);
     whileLoop (\<lambda>_ s. lookahead_'' s < 0x106 \<and> eofile_'' s = 0) (\<lambda>_. fill_window') ();
     return (fl2, ma2, ml3)
   }"

definition lz_final :: "int \<Rightarrow> int \<Rightarrow> (int, lifted_globals) res_monad" where
  "lz_final fl ma = do {
     unless (ma = 0) (do {
       guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s - 1)));
       lc \<leftarrow> gets (\<lambda>s. uint (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s - 1))));
       ret \<leftarrow> ct_tally' 0 lc;
       skip
     });
     df_final fl
   }"

definition deflate_lazy :: "(int, lifted_globals) res_monad" where
  "deflate_lazy = do {
     (fl, ma, ml) \<leftarrow> whileLoop (\<lambda>(fl, ma, ml) s. lookahead_'' s \<noteq> 0) (\<lambda>(fl, ma, ml). lz_body fl ma ml) (0, 0, 2);
     lz_final fl ma
   }"

lemma gzip_deflate'_split:
  "gzip_deflate' pl = do { ret \<leftarrow> lm_init' pl; condition (\<lambda>s. pl \<le> 3) deflate_fast' deflate_lazy }"
  unfolding gzip_deflate'_def deflate_lazy_def lz_body_def lz_final_def lz_lit_def lz_emitm_def lz_match_def
    df_ins_def df_final_def tl_flush_def ws_106 lz_rs_roll_def lz_force0_def df_force_def df_rs_roll_def
  by (simp only: bind_assoc return_bind)

subsection \<open>Frame lemmas\<close>

lemma lz_erase_pl: "lz_erase (prev_length_''_update f y) = prev_length_''_update f (lz_erase y)"
  by (simp add: lz_erase_def lzx_erase_def fr_erase_def in_win_def in_prev_def cong: if_cong)

lemma pl_parts:
  fixes t :: lifted_globals and g :: "32 word \<Rightarrow> 32 word"
  defines "t' \<equiv> prev_length_''_update g t"
  shows "mem_inv inp t' = mem_inv inp t" "win_inv inp off t' = win_inv inp off t" "ins_ok t' I S E = ins_ok t I S E"
    "epad t' = epad t" "tok_invp p inp off bl t \<Longrightarrow> tok_invp p inp off bl t'" "out_inv bl t \<Longrightarrow> out_inv bl t'"
    "ih t' = ih t" "wb t' = wb t"
proof -
  show wb: "wb t' = wb t" and ep: "epad t' = epad t"
    unfolding t'_def by (timed2 30 \<open>simp_all add: wb_def epad_def fun_eq_iff\<close>)
  have pv: "pv t' = pv t" unfolding t'_def by (timed2 30 \<open>simp add: pv_def fun_eq_iff\<close>)
  show "mem_inv inp t' = mem_inv inp t"
    unfolding t'_def mem_inv_def bytes_at_def omem_ok_def valid_buf_def buf_mem_def by (timed2 30 \<open>simp\<close>)
  show "win_inv inp off t' = win_inv inp off t"
    unfolding win_inv_def wb unfolding t'_def by (timed2 30 \<open>simp add: rd_ok_def\<close>)
  show "ins_ok t' I S E = ins_ok t I S E"
    unfolding ins_ok_def hsh_def[abs_def] wb pv ..
  show "ih t' = ih t"
    unfolding ih_def epad_def wb_def t'_def by (timed2 30 \<open>simp\<close>)
  assume tk: "tok_invp p inp off bl t"
  have bs: "blk_st t" using tk unfolding tok_invp_def by (timed2 30 \<open>blast\<close>)
  have bl: "blk_st t'" "cur_toks t' = cur_toks t"
    using blk_st_local[OF bs, of t'] unfolding t'_def by (timed2 30 \<open>simp_all\<close>)
  show "tok_invp p inp off bl t'"
    using tk bl unfolding tok_invp_def unfolding t'_def by (timed2 30 \<open>simp\<close>)
next
  assume o: "out_inv bl t"
  show "out_inv bl t'"
    using o bw_ok_local[of _ t t'] unfolding out_inv_def t'_def by (timed2 30 \<open>simp\<close>)
qed

lemma dfi0p_pl:
  fixes t :: lifted_globals
  assumes d: "dfi0p p inp off bl I t"
  shows "dfi0p p inp off bl I (prev_length_''_update g t)"
  using d pl_parts[where g=g and t=t] unfolding dfi0p_def by (timed2 30 \<open>simp\<close>)

text \<open>
  The rsync sequence point: unset after a match (when no literal is pending), and otherwise
  at most the position of the pending literal \<open>strstart - 1\<close>.  So the forced flush of Gzip's
  third branch (no match, no pending literal) never happens.
\<close>

definition lce :: "int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lce ma t \<longleftrightarrow> (ma = 0 \<longrightarrow> rsync_chunk_end_'' t = 0xFFFFFFFF) \<and>
     (rsync_chunk_end_'' t \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_'' t \<noteq> 0 \<and> unat (rsync_chunk_end_'' t) + 1 = unat (strstart_'' t))"

lemma fw_lce:
  fixes s t :: lifted_globals
  assumes fp: "fw_post inp s t" and lc: "lce ma s"
  shows "lce ma t"
proof -
  obtain u where u: "if 65274 \<le> unat (strstart_'' s) then slid s u else u = s"
    and fr: "fr_post inp (0x10000 - lookahead_'' s - strstart_'' s + (if 65274 \<le> unat (strstart_'' s) then 0x8000 else 0)) u t"
    using fp unfolding fw_post_def by blast
  have fe: "fr_erase t = fr_erase u" and ce: "rsync_chunk_end_'' t = rsync_chunk_end_'' u" and rs: "rsync_'' t = rsync_'' u"
    using fr unfolding fr_post_def by blast+
  have st: "strstart_'' t = strstart_'' u"
    using arg_cong[OF fe, of strstart_''] unfolding fr_erase_def by simp
  show ?thesis
  proof (cases "65274 \<le> unat (strstart_'' s)")
    case True
    then have sl: "slid s u" using u by simp
    have su: "strstart_'' u = strstart_'' s - 0x8000" using slid_sel[OF sl] by simp
    have cu: "rsync_chunk_end_'' u = ce_slide (rsync_chunk_end_'' s)" and ru: "rsync_'' u = rsync_'' s"
      using slid_rs[OF sl] by simp_all
    have le: "0x8000 \<le> strstart_'' s" using True by (simp add: word_le_nat_alt)
    have us: "unat (strstart_'' s - 0x8000) = unat (strstart_'' s) - 32768" using unat_sub[OF le] by simp
    show ?thesis
    proof (cases "rsync_chunk_end_'' s = 0xFFFFFFFF")
      case True
      then show ?thesis using lc ce cu unfolding lce_def ce_slide_def by simp
    next
      case False
      have a: "rsync_'' s \<noteq> 0" "unat (rsync_chunk_end_'' s) + 1 = unat (strstart_'' s)"
        using lc False unfolding lce_def by simp_all
      have m0: "ma \<noteq> 0" using lc False unfolding lce_def by auto
      have lc8: "0x8000 \<le> rsync_chunk_end_'' s" using a(2) True by (simp add: word_le_nat_alt)
      have uc: "unat (rsync_chunk_end_'' s - 0x8000) = unat (rsync_chunk_end_'' s) - 32768" using unat_sub[OF lc8] by simp
      have ss: "unat (strstart_'' s) < 2 ^ 32" using unat_lt2p[of "strstart_'' s"] by simp
      have nf: "rsync_chunk_end_'' s - 0x8000 \<noteq> 0xFFFFFFFF"
      proof
        assume e: "rsync_chunk_end_'' s - 0x8000 = 0xFFFFFFFF"
        have "unat (0xFFFFFFFF :: ulg) = 4294967295" by (simp add: unat_minus_one_word)
        then have "unat (rsync_chunk_end_'' s - 0x8000) = 4294967295" unfolding e .
        then show False using uc a(2) ss by simp
      qed
      show ?thesis
        unfolding lce_def using m0 a False ce cu ru rs st su us uc nf True unfolding ce_slide_def by simp
    qed
  next
    case False
    then have "u = s" using u by simp
    then show ?thesis using lc ce rs st unfolding lce_def by simp
  qed
qed

lemma fw_ms:
  fixes s t :: lifted_globals
  assumes "fw_post inp s t"
  shows "strstart_'' t - match_start_'' t = strstart_'' s - match_start_'' s"
proof -
  obtain u where u: "if 65274 \<le> unat (strstart_'' s) then slid s u else u = s"
    and fr: "fr_post inp (0x10000 - lookahead_'' s - strstart_'' s + (if 65274 \<le> unat (strstart_'' s) then 0x8000 else 0)) u t"
    using assms unfolding fw_post_def by blast
  have "fr_erase t = fr_erase u"
    using fr unfolding fr_post_def by blast
  then have "strstart_'' (fr_erase t) = strstart_'' (fr_erase u)" "match_start_'' (fr_erase t) = match_start_'' (fr_erase u)"
    by simp_all
  then have a: "strstart_'' t = strstart_'' u" "match_start_'' t = match_start_'' u"
    unfolding fr_erase_def by simp_all
  show ?thesis
  proof (cases "65274 \<le> unat (strstart_'' s)")
    case True
    then obtain h8 h16 where "u = (block_start_''_update (\<lambda>a. a - 0x8000) (rsync_chunk_end_''_update ce_slide (strstart_''_update (\<lambda>a. a - 0x8000)
      (match_start_''_update (\<lambda>a. a - 0x8000) (s\<lparr>heap_w8 := h8\<rparr>)))))\<lparr>heap_w16 := h16\<rparr>"
      using u unfolding slid_def by auto
    then show ?thesis using a by simp
  next
    case False
    then show ?thesis using u a by simp
  qed
qed

lemma fill_loop2:
  fixes s :: lifted_globals
  assumes d: "dfi0p p inp off bl I s" and c: "c \<longrightarrow> (2 \<le> unat (lookahead_'' s) \<or> eofile_'' s \<noteq> 0) \<and> ih s"
  shows "(whileLoop (\<lambda>(_::unit) s::lifted_globals. lookahead_'' s < (0x106::32 word) \<and> eofile_'' s = 0)
      (\<lambda>_. fill_window') () :: (unit, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> (\<exists>off' I'. dfi0p p inp off' bl I' t \<and> off' + unat (strstart_'' t) = off + unat (strstart_'' s)) \<and>
      (262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and>
      (c \<longrightarrow> ih t \<and> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0)) \<and> unat (strstart_'' t) \<le> unat (strstart_'' s) \<and>
      unat (lookahead_'' s) \<le> unat (lookahead_'' t) \<and> (eofile_'' s \<noteq> 0 \<longrightarrow> t = s) \<and> last_lit_'' t = last_lit_'' s \<and>
      prev_length_'' t = prev_length_'' s \<and> dstc t = dstc s \<and>
      strstart_'' t - match_start_'' t = strstart_'' s - match_start_'' s \<and> (\<forall>ma. lce ma s \<longrightarrow> lce ma t)\<rbrace>"
proof -
  define Qf where "Qf = (\<lambda>(x::unit) (t :: lifted_globals). (\<exists>off' I'. dfi0p p inp off' bl I' t \<and> off' + unat (strstart_'' t) = off + unat (strstart_'' s)) \<and>
     (c \<longrightarrow> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> ih t) \<and> unat (strstart_'' t) \<le> unat (strstart_'' s) \<and>
     unat (lookahead_'' s) \<le> unat (lookahead_'' t) \<and> (eofile_'' s \<noteq> 0 \<longrightarrow> t = s) \<and> last_lit_'' t = last_lit_'' s \<and>
     prev_length_'' t = prev_length_'' s \<and> dstc t = dstc s \<and> strstart_'' t - match_start_'' t = strstart_'' s - match_start_'' s \<and>
     (\<forall>ma. lce ma s \<longrightarrow> lce ma t))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = Qf and R = "measure (\<lambda>(_::unit, t :: lifted_globals). fmeas inp t)"])
    subgoal by simp
    subgoal unfolding Qf_def using d c by blast
    subgoal premises p for x t
    proof -
      have "\<not> (lookahead_'' t < 0x106 \<and> eofile_'' t = 0)"
        using p by simp
      then have "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0"
        by (auto simp: word_less_nat_alt)
      then show ?thesis
        using p unfolding Qf_def by auto
    qed
    subgoal premises p for x t
    proof -
      obtain off' I' where d': "dfi0p p inp off' bl I' t" and cc: "c \<longrightarrow> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> ih t"
        and sm: "unat (strstart_'' t) \<le> unat (strstart_'' s)" and ab: "off' + unat (strstart_'' t) = off + unat (strstart_'' s)"
        and ls: "unat (lookahead_'' s) \<le> unat (lookahead_'' t)" and es: "eofile_'' s \<noteq> 0 \<longrightarrow> t = s"
        and lls: "last_lit_'' t = last_lit_'' s" and pls: "prev_length_'' t = prev_length_'' s" and dls: "dstc t = dstc s"
        and mss: "strstart_'' t - match_start_'' t = strstart_'' s - match_start_'' s"
        and lcs: "\<forall>ma. lce ma s \<longrightarrow> lce ma t"
        using p unfolding Qf_def by blast
      have la: "unat (lookahead_'' t) < 262" and e0: "eofile_'' t = 0"
        using p by (simp_all add: word_less_nat_alt)
      have m: "mem_inv inp t" and w: "win_inv inp off' t" and tk: "tok_invp p inp off' bl t"
        using d' unfolding dfi0p_def by blast+
      have src: "bytes_at t (src_'' t) inp" "unat (src_len_'' t) = length inp" "unat (src_pos_'' t) \<le> length inp"
        and v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
        and v16: "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
        and dj: "\<forall>j < 65536. \<not> in_buf (src_'' t) (length inp) (window_'' t +\<^sub>p int j)"
        and sz: "unat (strstart_'' t) + unat (lookahead_'' t) \<le> 65536"
        and rd: "rd_ok inp t" and il: "length inp < 2 ^ 59"
        using m w unfolding mem_inv_def win_inv_def by simp_all
      have bs: "- 2147450880 \<le> sint (block_start_'' t)" "sint (block_start_'' t) \<le> 2147516415"
        using tok_inv_bs[OF tk] sz by linarith+
      show ?thesis
        apply (rule runs_to_weaken[OF fill_window'_correct[OF src v8 v16 dj sz la bs rd il]])
        subgoal premises q for r t2
        proof -
          have fp: "fw_post inp t t2" and r: "r = Result ()"
            using q by simp_all
          obtain off2 I2 where d2: "dfi0p p inp off2 bl I2 t2" and ab2: "off2 + unat (strstart_'' t2) = off' + unat (strstart_'' t)"
            and fm: "fmeas inp t2 < fmeas inp t"
            and lg: "unat (lookahead_'' t) \<le> unat (lookahead_'' t2)"
            and ihp: "2 \<le> unat (lookahead_'' t) \<longrightarrow> ih t \<longrightarrow> ih t2"
            and sm2: "unat (strstart_'' t2) \<le> unat (strstart_'' t)"
            using dfi0_fill[OF d' la e0 fp] by blast
          have "c \<longrightarrow> (2 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0) \<and> ih t2"
            using cc e0 lg ihp by auto
          moreover have "eofile_'' s = 0"
            using es e0 by auto
          ultimately show ?thesis
            unfolding Qf_def r using d2 fm sm sm2 ab ab2 ls lg lls pls dls mss lcs fw_last_lit[OF fp] fw_ms[OF fp] fw_lce[OF fp] by auto
        qed
        done
    qed
    done
qed

subsection \<open>Matching\<close>

definition lzm_ok :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lzm_ok t S L PL ml t' \<longleftrightarrow> (\<exists>ms. t' = match_start_''_update (\<lambda>_. ms) t) \<and> unat ml \<le> 258 \<and> (unat ml < 2 \<longrightarrow> L < 2) \<and>
     (3 \<le> unat ml \<and> PL < unat ml \<longrightarrow> unat ml \<le> L \<and>
       (let m = unat (match_start_'' t') in 0 < m \<and> m < S \<and> S - m \<le> 32506 \<and>
          (\<forall>k < unat ml. wb t (m + k) = wb t (S + k))))"

lemma lz_match_correct:
  fixes t :: lifted_globals and hh :: "32 word"
  defines "S \<equiv> unat (strstart_'' t)" and "L \<equiv> unat (lookahead_'' t)" and "PL \<equiv> unat (prev_length_'' t)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
    and pl: "2 \<le> PL" "PL \<le> 258" and ok: "ins_ok t (insert S I) (S + 1) E" and IS: "I \<subseteq> {..<S}"
    and hh: "hh \<noteq> 0 \<Longrightarrow> unat hh \<in> I \<and> hsh t (unat hh) = hsh t S"
  shows "lz_match hh \<bullet> t \<lbrace>\<lambda>r t'. \<exists>ml'. r = Result ml' \<and> lzm_ok t S L PL ml' t'\<rbrace>"
proof -
  define P where "P = cand t I S"
  have m0: "lzm_ok t S L PL 2 t"
    unfolding lzm_ok_def by (intro conjI exI[of _ "match_start_'' t"]) simp_all
  show ?thesis
    unfolding lz_match_def
    apply runs_to_vcg
    subgoal premises c
    proof -
      have c1: "hh \<noteq> 0" and c3: "strstart_'' t - hh \<le> 0x7EFA" and c4: "strstart_'' t \<le> 0xFEFA"
        using c by simp_all
      have sS: "S \<le> 65274"
        using c4 unfolding S_def by (simp add: word_le_nat_alt)
      have hI: "unat hh \<in> I" and hH: "hsh t (unat hh) = hsh t S"
        using hh c1 by simp_all
      have hS: "unat hh < S"
        using hI IS by auto
      have dS: "S - unat hh \<le> 32506"
      proof -
        have le: "hh \<le> strstart_'' t"
          using hS unfolding S_def by (simp add: word_le_nat_alt)
        have "unat (strstart_'' t - hh) = S - unat hh"
          using unat_sub[OF le] unfolding S_def .
        then show ?thesis
          using c3 by (simp add: word_le_nat_alt)
      qed
      have P0: "P (unat hh)"
        unfolding P_def cand_def
      proof (intro conjI)
        show "owner (insert S I) (unat hh)"
          by (rule owner_near) (use IS hS dS in auto)
      qed (use hI hS dS hH c1 in \<open>simp_all add: unat_eq_zero[symmetric]\<close>)
      have Pc: "\<And>p. P p \<Longrightarrow> p < unat (strstart_'' t)"
        unfolding P_def cand_def S_def by blast
      have Pn: "P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 t (prev_'' t +\<^sub>p int (p mod 32768)))))"
        if "P p" "lm_limit t < UCAST(16 \<rightarrow> 32) (heap_w16 t (prev_'' t +\<^sub>p int (p mod 32768)))" for p
      proof -
        have e: "unat (UCAST(16 \<rightarrow> 32) (heap_w16 t (prev_'' t +\<^sub>p int (p mod 32768)))) = pv t (p mod 32768)"
          unfolding pv_def by (simp add: unat_ucast_up_simp)
        have "unat (lm_limit t) < pv t (p mod 32768)"
          using that(2) unfolding word_less_nat_alt e .
        then show ?thesis
          unfolding e P_def using cand_next[OF ok IS sS that(1)[unfolded P_def]] S_def by simp
      qed
      have sS': "unat (strstart_'' t) \<le> 65274"
        using sS unfolding S_def .
      have pl2: "2 \<le> unat (prev_length_'' t)" "unat (prev_length_'' t) \<le> 258"
        using pl unfolding PL_def by simp_all
      show ?thesis
        apply (rule runs_to_weaken[OF longest_match'_correct[OF v8 v16 sS' pl2 P0 Pc Pn]])
           apply assumption+
        subgoal premises q for r ta
        proof -
          obtain bl ms where r: "r = Result bl" and b0: "int PL \<le> bl" "bl \<le> 258"
            and ta: "ta = t\<lparr>match_start_'' := ms\<rparr>"
            and M0: "int PL < bl \<longrightarrow> lm_M t P bl ta"
            using q unfolding PL_def by blast
          have b: "2 \<le> bl" "bl \<le> 258"
            using b0 pl by simp_all
          define m where "m = unat (match_start_'' ta)"
          have mf: "0 < m \<and> m < S \<and> S - m \<le> 32506 \<and> (\<forall>k < nat bl. wb t (m + k) = wb t (S + k))"
            if b3: "3 \<le> bl" and bp: "int PL < bl"
          proof -
            have M: "lm_M t P bl ta" using M0 bp by simp
            have c: "cand t I S m" and e: "\<forall>k < nat bl. k \<noteq> 2 \<longrightarrow> wb t (m + k) = wb t (S + k)"
              using M b3 unfolding lm_M_def P_def m_def S_def by simp_all
            have e0: "wb t m = wb t S" and e1: "wb t (m + 1) = wb t (S + 1)"
              using e[rule_format, of 0] e[rule_format, of 1] b3 by simp_all
            have "hsh t m = hsh t S"
              using c unfolding cand_def by blast
            then have "hash3 (wb t S) (wb t (S + 1)) (wb t (m + 2)) = hash3 (wb t S) (wb t (S + 1)) (wb t (S + 2))"
              unfolding hsh_def e0 e1 .
            then have e2: "wb t (m + 2) = wb t (S + 2)"
              by (rule hash3_inj)
            have "\<forall>k < nat bl. wb t (m + k) = wb t (S + k)"
              using e e2 by (metis)
            then show ?thesis
              using c unfolding cand_def by blast
          qed
          have uw: "unat (word_of_int bl :: 32 word) = nat bl"
            using b by (simp add: unat_of_int)
          have mo: "lzm_ok t S L PL ml' ta"
            if ml': "unat ml' \<le> nat bl" "unat ml' \<le> L" "unat ml' < 2 \<longrightarrow> L < 2" for ml'
          proof -
            have "3 \<le> unat ml' \<Longrightarrow> PL < unat ml' \<Longrightarrow> unat ml' \<le> L \<and>
                (let m = unat (match_start_'' ta) in 0 < m \<and> m < S \<and> S - m \<le> 32506 \<and> (\<forall>k < unat ml'. wb t (m + k) = wb t (S + k)))"
            proof -
              assume m3: "3 \<le> unat ml'" and mp: "PL < unat ml'"
              then have "3 \<le> bl" "int PL < bl"
                using ml'(1) by linarith+
              then show ?thesis
                using mf ml' b unfolding m_def Let_def by auto
            qed
            moreover have "unat ml' \<le> 258" using ml'(1) b by linarith
            ultimately show ?thesis
              unfolding lzm_ok_def using ta ml'(3) by blast
          qed
          have m2: "lzm_ok t S L PL 2 ta"
            unfolding lzm_ok_def ta by (intro conjI exI[of _ ms]) simp_all
          have Lt: "lookahead_'' ta = lookahead_'' t" "strstart_'' ta = strstart_'' t"
            unfolding ta by simp_all
          have gL: "lzm_ok t S L PL (lookahead_'' t) ta" if "lookahead_'' t < word_of_int bl"
            using mo[of "lookahead_'' t"] that uw unfolding L_def by (simp add: word_less_nat_alt)
          have gB: "lzm_ok t S L PL (word_of_int bl) ta" if "\<not> lookahead_'' t < word_of_int bl"
          proof -
            have nb: "\<not> nat bl < 2" using b by linarith
            show ?thesis
              by (rule mo) (use that uw nb in \<open>simp_all add: L_def word_less_nat_alt not_less\<close>)
          qed
          show ?thesis
            unfolding r
            apply simp
            apply runs_to_vcg
            using gL gB m2 Lt by auto
        qed
        done
    qed
    subgoal using m0 by simp
    done
qed

subsection \<open>Token steps with a pending literal\<close>

lemma pl_simps [simp]:
  fixes y :: lifted_globals and g :: "32 word \<Rightarrow> 32 word"
  shows "wb (prev_length_''_update g y) = wb y" "pv (prev_length_''_update g y) = pv y"
    "hsh (prev_length_''_update g y) = hsh y" "ins_ok (prev_length_''_update g y) = ins_ok y"
  by (simp_all add: wb_def pv_def hsh_def[abs_def] ins_ok_def[abs_def] fun_eq_iff)

lemma tok_invp_step:
  fixes t t1 :: lifted_globals
  assumes tk: "tok_invp p inp off bl t" and bs: "blk_st t1" and ct: "cur_toks t1 = cur_toks t @ [tk0]"
    and b: "block_start_'' t1 = block_start_'' t" and S1: "unat (strstart_'' t1) = unat (strstart_'' t) + n"
    and pp: "p' \<le> 1" "p' \<le> unat (strstart_'' t1)" and nm: "unat (strstart_'' t) - p + k = unat (strstart_'' t) + n - p'"
    and k: "1 \<le> k" "k \<le> 258"
    and dec: "lz_decode [tk0] (take (off + unat (strstart_'' t) - p) inp) = Some (take (off + unat (strstart_'' t) - p + k) inp)"
    and rs: "rsync_'' t1 = rsync_'' t"
  shows "tok_invp p' inp off bl t1"
proof -
  have a: "p \<le> unat (strstart_'' t)" "sint (block_start_'' t) \<le> int (unat (strstart_'' t)) - int p"
    "0 \<le> int off + sint (block_start_'' t)"
    "int (length (cur_toks t)) \<le> int (unat (strstart_'' t)) - int p - sint (block_start_'' t)"
    "int (unat (strstart_'' t)) - int p - sint (block_start_'' t) \<le> 258 * int (length (cur_toks t))"
    "lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' t))) inp)"
    "lz_decode (cur_toks t) (take (nat (int off + sint (block_start_'' t))) inp) = Some (take (off + unat (strstart_'' t) - p) inp)"
    "\<forall>b \<in> set bl. blk_ok b" "nblk_ok (rsync_'' t) (length inp) bl (nat (int off + sint (block_start_'' t)))"
    using tk unfolding tok_invp_def by blast+
  have e1: "off + unat (strstart_'' t1) - p' = off + unat (strstart_'' t) - p + k"
    using S1 nm a(1) pp by arith
  have e2: "int (unat (strstart_'' t1)) - int p' = int (unat (strstart_'' t)) - int p + int k"
    using S1 nm a(1) pp by arith
  have d2: "lz_decode (cur_toks t1) (take (nat (int off + sint (block_start_'' t))) inp) =
      Some (take (off + unat (strstart_'' t1) - p') inp)"
    unfolding ct e1 using lz_decode_snoc[OF a(7)] dec by simp
  have l: "int (length (cur_toks t1)) = int (length (cur_toks t)) + 1" using ct by simp
  have g1: "sint (block_start_'' t) \<le> int (unat (strstart_'' t1)) - int p'" using a(2) e2 by linarith
  have g2: "int (length (cur_toks t1)) \<le> int (unat (strstart_'' t1)) - int p' - sint (block_start_'' t)"
    using a(4) e2 l k by linarith
  have g3: "int (unat (strstart_'' t1)) - int p' - sint (block_start_'' t) \<le> 258 * int (length (cur_toks t1))"
    using a(5) e2 l k by linarith
  show ?thesis
    unfolding tok_invp_def b rs using bs pp a(3,6,8,9) d2 g1 g2 g3 by blast
qed

lemma emit_finc:
  fixes t t1 t' :: lifted_globals
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_invp p inp off bl t" and o: "out_inv bl t"
    and te: "tl_erase t1 = tl_erase t"
    and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 t1 p = heap_w8 t p"
    and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 t1 p = heap_w16 t p"
    and bs1: "blk_st t1" and ct: "cur_toks t1 = cur_toks t @ [tk0]"
    and lz: "lz_erase t' = lz_erase t1" and wbt: "\<forall>i < 65536. wb t' i = wb t1 i"
    and f1: "unat (strstart_'' t') = unat (strstart_'' t) + n"
    and f2: "unat (lookahead_'' t') = unat (lookahead_'' t) - n"
    and f3: "eofile_'' t' = eofile_'' t" and f4: "src_pos_'' t' = src_pos_'' t"
    and f5: "block_start_'' t' = block_start_'' t"
    and n: "n \<le> unat (lookahead_'' t)"
    and pp: "p' \<le> 1" "p' \<le> unat (strstart_'' t')" and nm: "unat (strstart_'' t) - p + k = unat (strstart_'' t) + n - p'"
    and k: "1 \<le> k" "k \<le> 258"
    and dec: "lz_decode [tk0] (take (off + unat (strstart_'' t) - p) inp) = Some (take (off + unat (strstart_'' t) - p + k) inp)"
  shows "mem_inv inp t'" "win_inv inp off t'" "tok_invp p' inp off bl t'" "out_inv bl t'"
    "last_lit_'' t' = last_lit_'' t1" "epad t' = epad t" "cur_toks t' = cur_toks t @ [tk0]"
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
  show ep: "epad t' = epad t"
    unfolding epad_def using f1 f2 f3 n by simp
  show "mem_inv inp t'" using LF(1) .
  show wi: "win_inv inp off t'"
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
  show ti: "tok_invp p' inp off bl t'"
    by (rule tok_invp_step[OF tk bst ctt f5 f1 pp nm k dec]) (use lz_erase_rs[OF lz] tl_erase_rs[OF te] in simp)
  show oi: "out_inv bl t'"
  proof -
    have "bw_ok (nfb 0 bl) t" "0 \<le> sint (compressed_len_'' t)" "sint (compressed_len_'' t) \<le> 14 * int (toks_len (concat (map blk_toks bl))) + 128 * int (length bl)"
      using o unfolding out_inv_def by blast+
    then show ?thesis
      unfolding out_inv_def using LF(4)[OF TF(15)] LF(5) TF(12) by simp
  qed
qed

lemma emit_finp:
  fixes t t1 t' :: lifted_globals
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_invp p inp off bl t" and o: "out_inv bl t"
    and te: "tl_erase t1 = tl_erase t"
    and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 t1 p = heap_w8 t p"
    and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 t1 p = heap_w16 t p"
    and bs1: "blk_st t1" and ct: "cur_toks t1 = cur_toks t @ [tk0]"
    and lz: "lz_erase t' = lz_erase t1" and wbt: "\<forall>i < 65536. wb t' i = wb t1 i"
    and f1: "unat (strstart_'' t') = unat (strstart_'' t) + n"
    and f2: "unat (lookahead_'' t') = unat (lookahead_'' t) - n"
    and f3: "eofile_'' t' = eofile_'' t" and f4: "src_pos_'' t' = src_pos_'' t"
    and f5: "block_start_'' t' = block_start_'' t"
    and n: "n \<le> unat (lookahead_'' t)"
    and pp: "p' \<le> 1" "p' \<le> unat (strstart_'' t')" and nm: "unat (strstart_'' t) - p + k = unat (strstart_'' t) + n - p'"
    and k: "1 \<le> k" "k \<le> 258"
    and dec: "lz_decode [tk0] (take (off + unat (strstart_'' t) - p) inp) = Some (take (off + unat (strstart_'' t) - p + k) inp)"
    and okt: "ins_ok t' J (unat (strstart_'' t) + n) (epad t)"
  shows "dfi0p p' inp off bl J t'" "last_lit_'' t' = last_lit_'' t1" "epad t' = epad t"
    "cur_toks t' = cur_toks t @ [tk0]"
proof -
  note EC = emit_finc[OF m w tk o te h8 h16 bs1 ct lz wbt f1 f2 f3 f4 f5 n pp nm k dec]
  show "last_lit_'' t' = last_lit_'' t1" "epad t' = epad t" "cur_toks t' = cur_toks t @ [tk0]"
    using EC by simp_all
  have ok2: "ins_ok t' J (unat (strstart_'' t')) (epad t')"
    using okt unfolding EC(6) f1 .
  show "dfi0p p' inp off bl J t'"
    unfolding dfi0p_def using EC(1-4) ok2 by blast
qed

lemma dfi0p_adv:
  fixes t :: lifted_globals
  defines "t' \<equiv> strstart_''_update (\<lambda>a. a + 1) (lookahead_''_update (\<lambda>a. a - 1) t)"
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    and L1: "1 \<le> unat (lookahead_'' t)"
  shows "mem_inv inp t'" "win_inv inp off t'" "tok_invp 1 inp off bl t'" "out_inv bl t'"
    "unat (strstart_'' t') = unat (strstart_'' t) + 1" "unat (lookahead_'' t') = unat (lookahead_'' t) - 1"
    "epad t' = epad t" "wb t' = wb t" "lz_erase t' = lz_erase t"
proof -
  show lz: "lz_erase t' = lz_erase t" unfolding t'_def by simp
  show wbq: "wb t' = wb t" unfolding t'_def by simp
  note LF = lz_frame[OF lz m]
  have wa: "unat (strstart_'' t) + unat (lookahead_'' t) \<le> 65536"
    "unat (src_pos_'' t) = off + unat (strstart_'' t) + unat (lookahead_'' t)" "unat (src_pos_'' t) \<le> length inp"
    "\<forall>i < unat (strstart_'' t) + unat (lookahead_'' t). wb t i = inp ! (off + i)"
    "eofile_'' t = 0 \<or> (eofile_'' t = 1 \<and> unat (src_pos_'' t) = length inp \<and>
       unat (strstart_'' t) + unat (lookahead_'' t) + 2 \<le> 65536)"
    using w unfolding win_inv_def by blast+
  show S1: "unat (strstart_'' t') = unat (strstart_'' t) + 1"
    unfolding t'_def using wa(1) L1 by (simp add: unat_inc)
  show L1': "unat (lookahead_'' t') = unat (lookahead_'' t) - 1"
    unfolding t'_def using L1 by (simp add: unat_sub word_le_nat_alt)
  have f: "eofile_'' t' = eofile_'' t" "src_pos_'' t' = src_pos_'' t" "block_start_'' t' = block_start_'' t"
    unfolding t'_def by simp_all
  have sl: "unat (strstart_'' t') + unat (lookahead_'' t') = unat (strstart_'' t) + unat (lookahead_'' t)"
    using S1 L1' L1 by simp
  show "epad t' = epad t" unfolding epad_def using sl f by simp
  show "mem_inv inp t'" by (rule LF(1))
  have rd: "rd_ok inp t' = rd_ok inp t"
    unfolding t'_def rd_ok_def by simp
  have "rd_ok inp t"
    using w unfolding win_inv_def by blast
  then show "win_inv inp off t'"
    unfolding win_inv_def f wbq rd using wa sl by (simp add: add.assoc)
  have bs: "blk_st t" using tk unfolding tok_inv_def by blast
  have bs': "blk_st t'" "cur_toks t' = cur_toks t" using LF(2,3) bs by simp_all
  have rsq: "rsync_'' t' = rsync_'' t" unfolding t'_def by simp
  show "tok_invp 1 inp off bl t'"
    using tk bs' S1 f(3) rsq unfolding tok_inv_def tok_invp_def by simp
  show "out_inv bl t'"
    using o LF(4) LF(5) unfolding out_inv_def by simp
qed

lemma ins_loop_pl:
  fixes u :: lifted_globals
  defines "S0 \<equiv> unat (strstart_'' u)" and "c0 \<equiv> unat (prev_length_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and ihs: "ins_h_'' u = hsh u S0" and ok: "ins_ok u J (S0 + 1) E"
    and b1: "S0 + c0 + 2 < 65536" and b2: "S0 + c0 + 3 \<le> E"
  shows "(whileLoop (\<lambda>_ s. prev_length_'' s \<noteq> 0)
       (\<lambda>_. do { modify (strstart_''_update (\<lambda>a. a + 1)); hh \<leftarrow> df_ins; modify (prev_length_''_update (\<lambda>a. a - 1)) }) ()
      :: (unit, lifted_globals) res_monad) \<bullet> u
    \<lbrace>\<lambda>r t. r = Result () \<and> (\<exists>J'. ins_ok t J' (unat (strstart_'' t) + 1) E) \<and>
      lz_erase (prev_length_''_update (\<lambda>_. 0) t) = lz_erase (prev_length_''_update (\<lambda>_. 0) u) \<and> wb t = wb u \<and>
      unat (strstart_'' t) = S0 + c0 \<and> lookahead_'' t = lookahead_'' u \<and> eofile_'' t = eofile_'' u \<and>
      block_start_'' t = block_start_'' u \<and> src_pos_'' t = src_pos_'' u \<and> match_start_'' t = match_start_'' u \<and>
      ins_h_'' t = hsh t (unat (strstart_'' t)) \<and> prev_length_'' t = 0 \<and> rsync_chunk_end_'' t = rsync_chunk_end_'' u\<rbrace>"
proof -
  define LI where "LI = (\<lambda>(_ :: unit) (t :: lifted_globals). unat (prev_length_'' t) \<le> c0 \<and> unat (strstart_'' t) + unat (prev_length_'' t) = S0 + c0 \<and>
     (\<exists>J'. ins_ok t J' (unat (strstart_'' t) + 1) E) \<and>
     lz_erase (prev_length_''_update (\<lambda>_. 0) t) = lz_erase (prev_length_''_update (\<lambda>_. 0) u) \<and> wb t = wb u \<and>
     lookahead_'' t = lookahead_'' u \<and> eofile_'' t = eofile_'' u \<and>
     block_start_'' t = block_start_'' u \<and> src_pos_'' t = src_pos_'' u \<and> match_start_'' t = match_start_'' u \<and>
     ins_h_'' t = hsh t (unat (strstart_'' t)) \<and> rsync_chunk_end_'' t = rsync_chunk_end_'' u)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = LI and R = "measure (\<lambda>(_ :: unit, t :: lifted_globals). unat (prev_length_'' t))"])
    subgoal by simp
    subgoal unfolding LI_def using ok ihs unfolding S0_def c0_def by auto
    subgoal premises p for c t
    proof -
      have c0: "prev_length_'' t = 0"
        using p by simp
      have a: "unat (strstart_'' t) = S0 + c0"
        using p(2) c0 unfolding LI_def by simp
      have b: "\<exists>J'. ins_ok t J' (unat (strstart_'' t) + 1) E"
        using p(2) unfolding LI_def by blast
      have c: "lz_erase (prev_length_''_update (\<lambda>_. 0) t) = lz_erase (prev_length_''_update (\<lambda>_. 0) u)"
        "wb t = wb u" "lookahead_'' t = lookahead_'' u" "eofile_'' t = eofile_'' u"
        "block_start_'' t = block_start_'' u" "src_pos_'' t = src_pos_'' u" "match_start_'' t = match_start_'' u"
        "ins_h_'' t = hsh t (unat (strstart_'' t))" "rsync_chunk_end_'' t = rsync_chunk_end_'' u"
        using p(2) unfolding LI_def by blast+
      show ?thesis
        using a b c c0 by simp
    qed
    subgoal premises p for c t
    proof -
      have cn: "prev_length_'' t \<noteq> 0" and li: "LI c t"
        using p by simp_all
      obtain J' where okt: "ins_ok t J' (unat (strstart_'' t) + 1) E"
        using li unfolding LI_def by blast
      have le: "unat (prev_length_'' t) \<le> c0" and st: "unat (strstart_'' t) + unat (prev_length_'' t) = S0 + c0"
        and lzt: "lz_erase (prev_length_''_update (\<lambda>_. 0) t) = lz_erase (prev_length_''_update (\<lambda>_. 0) u)"
        and wbt: "wb t = wb u" and ft: "lookahead_'' t = lookahead_'' u" "eofile_'' t = eofile_'' u"
          "block_start_'' t = block_start_'' u" "src_pos_'' t = src_pos_'' u" "match_start_'' t = match_start_'' u"
        and iht: "ins_h_'' t = hsh t (unat (strstart_'' t))" and cet: "rsync_chunk_end_'' t = rsync_chunk_end_'' u"
        using li unfolding LI_def by blast+
      have c1: "1 \<le> unat (prev_length_'' t)"
        using cn by (simp add: unat_eq_zero[symmetric] Suc_le_eq)
      have v8p: "\<forall>j < 65536. IS_VALID(8 word) (prev_length_''_update (\<lambda>_. 0) u) (window_'' (prev_length_''_update (\<lambda>_. 0) u) +\<^sub>p int j)"
        and v16p: "\<forall>j < 65536. IS_VALID(16 word) (prev_length_''_update (\<lambda>_. 0) u) (prev_'' (prev_length_''_update (\<lambda>_. 0) u) +\<^sub>p int j)"
        using v8 v16 by simp_all
      note vt0 = lz_valid[OF lzt v8p v16p]
      have vt: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
        "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
        using vt0 by simp_all
      have uc: "unat (prev_length_'' t - 1) = unat (prev_length_'' t) - 1"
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
            "rsync_chunk_end_'' t' = rsync_chunk_end_'' t"
            using q unfolding ins_res_def by blast+
          have plt: "prev_length_'' t' = prev_length_'' t"
            using lz_erase_sel[OF r(1)] by simp
          define t'' where "t'' = prev_length_''_update (\<lambda>a. a - 1) t'"
          have lz2: "lz_erase (prev_length_''_update (\<lambda>_. 0) t'') = lz_erase (prev_length_''_update (\<lambda>_. 0) u)"
          proof -
            have "lz_erase (prev_length_''_update (\<lambda>_. 0) t'') = prev_length_''_update (\<lambda>_. 0) (lz_erase t)"
              unfolding t''_def lz_erase_pl r(1)[symmetric] by simp
            also have "\<dots> = lz_erase (prev_length_''_update (\<lambda>_. 0) u)"
              using lzt unfolding lz_erase_pl .
            finally show ?thesis .
          qed
          have "LI () t''"
            unfolding LI_def t''_def using r plt le st c1 uc lz2[unfolded t''_def] wbt ft cet by auto
          moreover have "unat (prev_length_'' t'') < unat (prev_length_'' t)"
            unfolding t''_def using plt uc c1 by simp
          ultimately show ?thesis
            unfolding t''_def by (runs_to_vcg; simp)
        qed
        done
    qed
    done
qed

subsection \<open>The insertion part of a lazy match\<close>

definition lz_ins_loop :: "(unit, lifted_globals) res_monad" where
  "lz_ins_loop = whileLoop (\<lambda>_ s. prev_length_'' s \<noteq> 0)
       (\<lambda>_. do { modify (strstart_''_update (\<lambda>a. a + 1)); hh \<leftarrow> df_ins; modify (prev_length_''_update (\<lambda>a. a - 1)) }) ()"

definition lz_emit_ins :: "(unit, lifted_globals) res_monad" where
  "lz_emit_ins = do {
     modify (strstart_''_update (\<lambda>a. a + 1));
     hh \<leftarrow> df_ins;
     modify (prev_length_''_update (\<lambda>a. a - 1));
     lz_ins_loop;
     modify (strstart_''_update (\<lambda>a. a + 1))
   }"

lemma lz_emitm_split: "lz_emitm prev_match = do {
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match);
     guard (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match \<le> INT_MAX);
     dist \<leftarrow> gets (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match);
     lc \<leftarrow> gets (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (prev_length_'' s) - 3));
     flush \<leftarrow> ct_tally' dist lc;
     modify (\<lambda>s. lookahead_''_update (\<lambda>a. a - (prev_length_'' s - 1)) s);
     modify (prev_length_''_update (\<lambda>a. a - 2));
     lz_rs_roll;
     lz_emit_ins;
     flush \<leftarrow> df_force flush;
     unless (flush = 0) (tl_flush flush);
     return (flush, 0, 2)
   }"
  unfolding lz_emitm_def lz_emit_ins_def lz_ins_loop_def by (simp only: bind_assoc)

lemma pl_triv: "prev_length_''_update (\<lambda>_. prev_length_'' y) y = y"
  by simp

lemma lz_pl0_eq:
  fixes a b :: lifted_globals
  assumes "lz_erase (prev_length_''_update (\<lambda>_. 0) a) = lz_erase (prev_length_''_update (\<lambda>_. 0) b)"
  shows "lz_erase (prev_length_''_update (\<lambda>_. prev_length_'' b) a) = lz_erase b"
proof -
  have "prev_length_''_update (\<lambda>_. prev_length_'' b) (prev_length_''_update (\<lambda>_. 0) (lz_erase a)) =
      prev_length_''_update (\<lambda>_. prev_length_'' b) (prev_length_''_update (\<lambda>_. 0) (lz_erase b))"
    using assms unfolding lz_erase_pl by simp
  then have e1: "(lz_erase a)\<lparr>prev_length_'' := prev_length_'' b\<rparr> = (lz_erase b)\<lparr>prev_length_'' := prev_length_'' b\<rparr>"
    by simp
  have "prev_length_'' (lz_erase b) = prev_length_'' b"
    by (simp add: lz_erase_def lzx_erase_def fr_erase_def)
  then have e2: "(lz_erase b)\<lparr>prev_length_'' := prev_length_'' b\<rparr> = lz_erase b"
    using pl_triv[of "lz_erase b"] by simp
  show ?thesis
    unfolding lz_erase_pl using e1 e2 by simp
qed

lemma lz_emit_ins_correct:
  fixes u :: lifted_globals
  defines "S \<equiv> unat (strstart_'' u)" and "c \<equiv> unat (prev_length_'' u)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) u (prev_'' u +\<^sub>p int j)"
    and ihs: "ins_h_'' u = hsh u S" and ok: "ins_ok u J (S + 1) E"
    and c1: "1 \<le> c" and b1: "S + c + 2 < 65536" and b2: "S + c + 3 \<le> E"
  shows "lz_emit_ins \<bullet> u \<lbrace>\<lambda>r u'. r = Result () \<and> (\<exists>J'. ins_ok u' J' (S + c + 1) E) \<and>
      lz_erase (prev_length_''_update (\<lambda>_. 0) u') = lz_erase (prev_length_''_update (\<lambda>_. 0) u) \<and> wb u' = wb u \<and>
      unat (strstart_'' u') = S + c + 1 \<and> lookahead_'' u' = lookahead_'' u \<and> eofile_'' u' = eofile_'' u \<and>
      block_start_'' u' = block_start_'' u \<and> src_pos_'' u' = src_pos_'' u \<and> match_start_'' u' = match_start_'' u \<and>
      prev_length_'' u' = 0 \<and> (\<exists>h. ins_h_'' u' = upd_h (upd_h h (wb u (S + c + 1))) (wb u (S + c + 2))) \<and>
      rsync_chunk_end_'' u' = rsync_chunk_end_'' u\<rbrace>"
  unfolding lz_emit_ins_def
  apply (rule ins_step_bind[OF v8 v16 _ ihs[unfolded S_def] ok[unfolded S_def]])
  subgoal using c1 b1 unfolding S_def by (timed2 20 \<open>simp\<close>)
  subgoal using c1 b2 unfolding S_def by (timed2 20 \<open>simp\<close>)
  subgoal premises q for hh t1
  proof -
    have r: "lz_erase t1 = lz_erase u" "wb t1 = wb u" "unat (strstart_'' t1) = unat (strstart_'' u) + 1"
      "lookahead_'' t1 = lookahead_'' u" "eofile_'' t1 = eofile_'' u" "block_start_'' t1 = block_start_'' u"
      "src_pos_'' t1 = src_pos_'' u" "match_start_'' t1 = match_start_'' u"
      "ins_h_'' t1 = hsh t1 (unat (strstart_'' t1))"
      "ins_ok t1 (insert (unat (strstart_'' t1)) J) (unat (strstart_'' t1) + 1) E"
      "rsync_chunk_end_'' t1 = rsync_chunk_end_'' u"
      using q unfolding ins_res_def by (timed2 20 \<open>blast+\<close>)
    have pl1: "prev_length_'' t1 = prev_length_'' u" using lz_erase_sel[OF r(1)] by simp
    define t1' where "t1' = prev_length_''_update (\<lambda>a. a - 1) t1"
    have uc: "unat (prev_length_'' t1') = c - 1"
      unfolding t1'_def using pl1 c1 unfolding c_def by (simp add: unat_sub word_le_nat_alt)
    note vt0 = lz_valid[OF r(1) v8 v16]
    have vt: "\<forall>j < 65536. IS_VALID(8 word) t1' (window_'' t1' +\<^sub>p int j)"
      "\<forall>j < 65536. IS_VALID(16 word) t1' (prev_'' t1' +\<^sub>p int j)"
      using vt0 unfolding t1'_def by simp_all
    have S1: "unat (strstart_'' t1') = S + 1" unfolding t1'_def using r(3) unfolding S_def by simp
    have ih1: "ins_h_'' t1' = hsh t1' (unat (strstart_'' t1'))" unfolding t1'_def using r(9) by simp
    have ok1: "ins_ok t1' (insert (S + 1) J) (unat (strstart_'' t1') + 1) E" unfolding t1'_def using r(10) S1 by (simp add: t1'_def)
    have b1': "unat (strstart_'' t1') + unat (prev_length_'' t1') + 2 < 65536" using S1 uc b1 c1 by simp
    have b2': "unat (strstart_'' t1') + unat (prev_length_'' t1') + 3 \<le> E" using S1 uc b2 c1 by simp
    note IL = ins_loop_pl[OF vt ih1 ok1 b1' b2', folded lz_ins_loop_def]
    show ?thesis
      apply runs_to_vcg
      apply (fold t1'_def)
      apply (rule runs_to_weaken[OF IL])
      subgoal premises p for ra t2
      proof -
        have ra: "ra = Result ()" and okk: "\<exists>J'. ins_ok t2 J' (unat (strstart_'' t2) + 1) E"
          and s: "lz_erase (prev_length_''_update (\<lambda>_. 0) t2) = lz_erase (prev_length_''_update (\<lambda>_. 0) t1')" "wb t2 = wb t1'"
            "unat (strstart_'' t2) = unat (strstart_'' t1') + unat (prev_length_'' t1')"
            "lookahead_'' t2 = lookahead_'' t1'" "eofile_'' t2 = eofile_'' t1'" "block_start_'' t2 = block_start_'' t1'"
            "src_pos_'' t2 = src_pos_'' t1'" "match_start_'' t2 = match_start_'' t1'"
            "ins_h_'' t2 = hsh t2 (unat (strstart_'' t2))" "prev_length_'' t2 = 0"
            "rsync_chunk_end_'' t2 = rsync_chunk_end_'' t1'"
          using p by (timed2 20 \<open>blast+\<close>)
        have s2: "unat (strstart_'' t2) = S + c" using s(3) S1 uc c1 by simp
        have s3: "unat (strstart_'' t2 + 1) = S + c + 1" using s2 b1 by (simp add: unat_inc)
        have wb2: "wb t2 = wb u" using s(2) r(2) unfolding t1'_def by simp
        have ih: "\<exists>h. ins_h_'' t2 = upd_h (upd_h h (wb u (S + c + 1))) (wb u (S + c + 2))"
        proof -
          have "ins_h_'' t2 = hash3 (wb u (S + c)) (wb u (S + c + 1)) (wb u (S + c + 2))"
            using s(9) wb2 s2 unfolding hsh_def by (simp add: add.assoc)
          then have "ins_h_'' t2 = upd_h (upd_h (upd_h 0 (wb u (S + c))) (wb u (S + c + 1))) (wb u (S + c + 2))"
            unfolding hash3_def .
          then show ?thesis by (rule exI)
        qed
        obtain J' where okj: "ins_ok t2 J' (S + c + 1) E" using okk s2 by auto
        have lz2: "lz_erase (prev_length_''_update (\<lambda>_. 0) t2) = lz_erase (prev_length_''_update (\<lambda>_. 0) u)"
        proof -
          have "lz_erase (prev_length_''_update (\<lambda>_. 0) t1') = prev_length_''_update (\<lambda>_. 0) (lz_erase t1)"
            unfolding t1'_def lz_erase_pl by simp
          also have "\<dots> = lz_erase (prev_length_''_update (\<lambda>_. 0) u)"
            unfolding lz_erase_pl r(1) ..
          finally show ?thesis using s(1) by simp
        qed
        show ?thesis
          unfolding ra apply simp apply runs_to_vcg
          using okj lz2 wb2 s3 s(4-8,10,11) r(4-8,11) ih unfolding t1'_def by (timed2 30 \<open>auto simp: lz_erase_pl\<close>)
      qed
      done
  qed
  done

definition pm_ok :: "byte list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "pm_ok inp off D n pm t \<longleftrightarrow> 1 \<le> D \<and> D \<le> 32506 \<and> D + 1 \<le> off + unat (strstart_'' t) \<and> n \<le> unat (lookahead_'' t) + 1 \<and>
     pm = strstart_'' t - 1 - word_of_nat D \<and>
     (\<forall>k < n. inp ! (off + unat (strstart_'' t) - 1 - D + k) = inp ! (off + unat (strstart_'' t) - 1 + k))"

lemma pm_ok_cong:
  assumes "strstart_'' t' = strstart_'' t" "lookahead_'' t' = lookahead_'' t"
  shows "pm_ok inp off D n pm t' = pm_ok inp off D n pm t"
  unfolding pm_ok_def assms ..

text \<open>
  The rsync sequence point: unset after a match (when no literal is pending), and otherwise
  at most the position of the pending literal \<open>strstart - 1\<close>.  So the forced flush of Gzip's
  third branch (no match, no pending literal) never happens.
\<close>

lemma tl_erase_ce:
  assumes "tl_erase t = tl_erase s"
  shows "rsync_chunk_end_'' t = rsync_chunk_end_'' s"
proof -
  have "rsync_chunk_end_'' (tl_erase t) = rsync_chunk_end_'' (tl_erase s)" using assms by (rule arg_cong)
  then show ?thesis by (simp add: tl_erase_def)
qed

definition lz_mid :: "byte list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lz_mid inp fl ma ml t \<longleftrightarrow>
     (\<exists>off bl J. dfi0p (nat ma) inp off bl J t \<and> (3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' t) t))) \<and>
     ih t \<and> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> unat (last_lit_'' t) < 32767 \<and>
     (fl = 0 \<or> fl = 1 \<or> fl = 2) \<and> (ma = 0 \<or> ma = 1) \<and> unat ml \<le> 258 \<and> (unat ml < 2 \<longrightarrow> lookahead_'' t = 0) \<and>
     (3 \<le> unat ml \<longrightarrow> ma = 1)"

lemma lz_mid_rs:
  assumes r: "rs_eq u u'" and l: "lz_mid inp fl ma ml u"
  shows "lz_mid inp fl ma ml u'"
proof -
  note F = rs_frame[OF r]
  obtain off bl J where d: "dfi0p (nat ma) inp off bl J u" and pm: "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' u) u)"
    using l unfolding lz_mid_def by blast
  have pm': "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' u') u')"
    using pm pm_ok_cong[OF F(6,7)] unfolding F by simp
  show ?thesis
    using l dfi0_rs[OF r d] pm' ih_rs[OF r] unfolding lz_mid_def F by blast
qed

definition lz_inv :: "byte list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lz_inv inp fl ma ml t \<longleftrightarrow>
     (\<exists>off bl J. dfi0p (nat ma) inp off bl J t \<and> (3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' t) t))) \<and>
     ih t \<and> (262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> unat (last_lit_'' t) < 32767 \<and>
     (fl = 0 \<or> fl = 1 \<or> fl = 2) \<and> (ma = 0 \<or> ma = 1) \<and> unat ml \<le> 258 \<and> (unat ml < 2 \<longrightarrow> lookahead_'' t = 0) \<and>
     (3 \<le> unat ml \<longrightarrow> ma = 1) \<and> lce ma t"

lemma dfi0p_apos:
  assumes "dfi0p p inp off bl J t"
  shows "apos t = off + unat (strstart_'' t)" "apos t \<le> length inp"
  using assms unfolding dfi0p_def win_inv_def apos_def by auto

subsection \<open>Flushing with a general insertion bound\<close>

lemma fb_args2:
  fixes t :: lifted_globals
  defines "S \<equiv> unat (strstart_'' t)" and "sl \<equiv> ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)"
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    and Sb: "S < 65536"
  shows "fb_pre t" "bw_ok (nfb 0 bl) t" "omem_ok t" "0 \<le> sint (compressed_len_'' t)" "sint (compressed_len_'' t) \<le> 2 ^ 63 - 2 ^ 50"
    "- long_max - 1 \<le> long_val_u32 (strstart_'' t) - sint (block_start_'' t)" "long_val_u32 (strstart_'' t) - sint (block_start_'' t) \<le> long_max"
    "fb_buf t \<noteq> - 1 \<Longrightarrow> 0 \<le> fb_buf t \<and> win_ok t (nat (fb_buf t)) (unat sl) \<and> nat (fb_buf t) + unat sl < 2 ^ 32 \<and> unat sl < 65536"
    "fb_buf t \<noteq> - 1 \<Longrightarrow> take (nat (int off + sint (block_start_'' t))) inp @ wbytes t (nat (fb_buf t)) (unat sl) = take (off + S) inp"
proof -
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

lemma flush_new2:
  fixes t t1 :: lifted_globals
  defines "S \<equiv> unat (strstart_'' t)" and "sl \<equiv> ulg_of_u32 (strstart_'' t) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' t)"
    and "t2 \<equiv> block_start_''_update (\<lambda>_. UCAST(32 \<rightarrow> addr_bitsize signed) (strstart_'' t1)) t1"
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    and ok: "ins_ok t J Si (epad t)" and Sb: "S < 65536" and n: "1 \<le> unat (last_lit_'' t)"
    and n4: "rsync_'' t = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' t) \<and> pd = 0"
    and fp: "fb_post t (nfb 0 bl) (fb_buf t) sl pd 0 t1"
  shows "\<exists>bs. mem_inv inp t2 \<and> win_inv inp off t2 \<and> tok_inv inp off (bl @ bs) t2 \<and> out_inv (bl @ bs) t2"
    "ins_ok t2 J Si (epad t2)" "match_start_'' t2 = match_start_'' t" "\<forall>i < 65536. wb t2 i = wb t i" "unat (last_lit_'' t2) = 0"
    "strstart_'' t2 = strstart_'' t" "lookahead_'' t2 = lookahead_'' t" "eofile_'' t2 = eofile_'' t"
    "src_pos_'' t2 = src_pos_'' t" "ins_h_'' t2 = ins_h_'' t" "prev_length_'' t2 = prev_length_'' t"
    "ih t \<Longrightarrow> ih t2" "dstc t2 = dstc t" "rsync_chunk_end_'' t2 = rsync_chunk_end_'' t"
proof -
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
  show ok2: "ins_ok t2 J Si (epad t2)"
  proof -
    have "ins_ok t2 J Si (epad t)"
      by (rule ins_ok_window[OF ok]) (use wb2 E65 in \<open>auto simp: t2_def FF(3)\<close>)
    then show ?thesis unfolding ep .
  qed
  show "match_start_'' t2 = match_start_'' t" unfolding t2_def using D(14) by simp
  show "\<forall>i < 65536. wb t2 i = wb t i" using wb2 .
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
      using fb_args2(9)[OF m w tk o Sb[unfolded S_def]] a unfolding S_def sl_def by blast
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
      unfolding bs2 bs_def using tk1(1,2,3,7) lc xp p0 True by (simp add: nblk_ok_def)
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
      using bw unfolding bs_def by (cases x) (simp_all add: nfb_snoc[of 0 "bl @ [b]", simplified] nfb_snoc fb_bits_def)
    moreover have "sint (compressed_len_'' t) \<le> 14 * int (toks_len (concat (map blk_toks bl))) + 128 * int (length bl)"
      using o unfolding out_inv_def by blast
    ultimately show ?thesis
      unfolding out_inv_def t2_def using cl ctb unfolding bs_def by (cases x) (simp_all add: algebra_simps)
  qed
  show "\<exists>bs. mem_inv inp t2 \<and> win_inv inp off t2 \<and> tok_inv inp off (bl @ bs) t2 \<and> out_inv (bl @ bs) t2"
    using mi2 wi2 tk2 o2 by blast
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

lemma tl_flush2:
  fixes t :: lifted_globals
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and tk: "tok_inv inp off bl t" and o: "out_inv bl t"
    and ok: "ins_ok t J Si (epad t)" and Sb: "unat (strstart_'' t) < 65536" and n: "1 \<le> unat (last_lit_'' t)"
    and f: "f = 1 \<or> f = 2" and n4: "rsync_'' t = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' t) \<and> f - 1 = 0"
  shows "tl_flush f \<bullet> t \<lbrace>\<lambda>r t2. r = Result () \<and> (\<exists>bs. mem_inv inp t2 \<and> win_inv inp off t2 \<and> tok_inv inp off (bl @ bs) t2 \<and> out_inv (bl @ bs) t2) \<and>
    ins_ok t2 J Si (epad t2) \<and> match_start_'' t2 = match_start_'' t \<and> (\<forall>i < 65536. wb t2 i = wb t i) \<and> unat (last_lit_'' t2) = 0 \<and>
    strstart_'' t2 = strstart_'' t \<and> lookahead_'' t2 = lookahead_'' t \<and> eofile_'' t2 = eofile_'' t \<and>
    src_pos_'' t2 = src_pos_'' t \<and> ins_h_'' t2 = ins_h_'' t \<and> prev_length_'' t2 = prev_length_'' t \<and> (ih t \<longrightarrow> ih t2) \<and>
    dstc t2 = dstc t \<and> rsync_chunk_end_'' t2 = rsync_chunk_end_'' t\<rbrace>"
proof -
  note FA = fb_args2[OF m w tk o Sb]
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
      note FN = flush_new2[OF m w tk o ok Sb n n4 fp]
      show ?thesis
        using r apply clarsimp
        apply (insert FN)
        apply runs_to_vcg
        by (timed2 30 \<open>simp_all\<close>) blast
    qed
    done
qed

lemma df_final2:
  fixes t :: lifted_globals
  assumes d: "dfi0 inp off bl I t" and e: "eofile_'' t \<noteq> 0" and L0: "lookahead_'' t = 0" and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2"
  shows "df_final fl \<bullet> t \<lbrace>\<lambda>r t'. (\<exists>x. r = Result x) \<and> df_res inp t' \<and> dframe t t'\<rbrace>"
proof -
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

subsection \<open>Emitting the previous match\<close>

definition lz_em_pre :: "32 word \<Rightarrow> (int, lifted_globals) res_monad" where
  "lz_em_pre prev_match = do {
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match);
     guard (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match \<le> INT_MAX);
     dist \<leftarrow> gets (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - 1) - sint prev_match);
     lc \<leftarrow> gets (\<lambda>s. sint (UCAST(32 \<rightarrow> 32 signed) (prev_length_'' s) - 3));
     ct_tally' dist lc
   }"

definition lz_em_mid :: "(unit, lifted_globals) res_monad" where
  "lz_em_mid = do {
     modify (\<lambda>s. lookahead_''_update (\<lambda>a. a - (prev_length_'' s - 1)) s);
     modify (prev_length_''_update (\<lambda>a. a - 2));
     lz_rs_roll;
     lz_emit_ins
   }"

definition lz_em_end :: "int \<Rightarrow> (int \<times> int \<times> 32 word, lifted_globals) res_monad" where
  "lz_em_end flush = do { flush \<leftarrow> df_force flush; unless (flush = 0) (tl_flush flush); return (flush, 0, 2) }"

lemma lz_rs_roll_correct:
  fixes s :: lifted_globals
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and b: "unat (strstart_'' s) + unat (prev_length_'' s) + 1 \<le> 65536"
  shows "lz_rs_roll \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    rr_upd (unat (strstart_'' s)) (unat (strstart_'' s) + unat (prev_length_'' s) + 1) s t \<and> (rsync_'' s = 0 \<longrightarrow> t = s)\<rbrace>"
proof -
  have u: "unat (prev_length_'' s + 1) = unat (prev_length_'' s) + 1"
    by (rule unat_inc32) (use b in simp)
  have b': "unat (strstart_'' s) + unat (prev_length_'' s + 1) \<le> 65536"
    using b u by simp
  show ?thesis
    unfolding lz_rs_roll_def
    apply runs_to_vcg
     apply (rule runs_to_weaken[OF rsync_roll'_correct[OF v8 b']])
     apply (simp add: u add.assoc)
    by (simp add: rr_upd_refl)
qed

lemma lz_emitm_split2: "lz_emitm pm = do { fl \<leftarrow> lz_em_pre pm; lz_em_mid; lz_em_end fl }"
  unfolding lz_emitm_split lz_em_pre_def lz_em_mid_def lz_em_end_def by (simp only: bind_assoc)

lemma em_pre_correct:
  fixes t :: lifted_globals and pm :: "32 word"
  defines "S \<equiv> unat (strstart_'' t)" and "PL \<equiv> unat (prev_length_'' t)"
  assumes bs: "blk_st t" and ll: "unat (last_lit_'' t) < 32767" and S1: "1 \<le> S" and S6: "S < 65536"
    and p3: "3 \<le> PL" and p258: "PL \<le> 258" and D1: "1 \<le> D" and D2: "D \<le> 32506"
    and pmw: "pm = strstart_'' t - 1 - word_of_nat D"
  shows "lz_em_pre pm \<bullet> t \<lbrace>\<lambda>r ta. (r = Result 0 \<or> r = Result 1) \<and> (unat (last_lit_'' ta) = 32767 \<longrightarrow> r = Result 1) \<and>
    (r = Result 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' ta)) \<and> blk_st ta \<and>
    cur_toks ta = cur_toks t @ [Copy PL D] \<and> tl_erase ta = tl_erase t \<and>
    (\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p) \<and>
    (\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p)\<rbrace>"
proof -
  have ss: "sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - 1) = int S - 1"
  proof -
    have u1: "UCAST(32 \<rightarrow> 32 signed) (1::32 word) = 1" by simp
    have "sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - UCAST(32 \<rightarrow> 32 signed) (1::32 word)) =
        int (unat (strstart_'' t) - unat (1::32 word))"
      by (rule sint_dist) (use S1 S6 in \<open>simp_all add: S_def\<close>)
    then show ?thesis using S1 unfolding u1 S_def by simp
  qed
  have spm: "sint pm = int S - 1 - int D"
  proof -
    have "pm = of_int (int S - 1 - int D)" using pmw unfolding S_def by simp
    moreover have "sint (of_int (int S - 1 - int D) :: 32 word) = int S - 1 - int D"
      by (rule sint_of_int_eq) (use S6 D2 in simp_all)
    ultimately show ?thesis by simp
  qed
  have dq: "sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' t) - 1) - sint pm = int D"
    using ss spm by simp
  have lq: "sint (UCAST(32 \<rightarrow> 32 signed) (prev_length_'' t) - 3) = int PL - 3"
  proof -
    have u3: "UCAST(32 \<rightarrow> 32 signed) (3::32 word) = 3" by simp
    have "sint (UCAST(32 \<rightarrow> 32 signed) (prev_length_'' t) - UCAST(32 \<rightarrow> 32 signed) (3::32 word)) =
        int (unat (prev_length_'' t) - unat (3::32 word))"
      by (rule sint_dist) (use p3 p258 in \<open>simp_all add: PL_def\<close>)
    then show ?thesis using p3 unfolding u3 PL_def by simp
  qed
  have lc0: "0 \<le> int PL - 3" and lc1: "int PL - 3 < 256" using p3 p258 by simp_all
  have dd: "int D = 0 \<or> (1 \<le> int D \<and> int D \<le> 32768)" using D1 D2 by simp
  have tk0: "tok_of (int D) (int PL - 3) = Copy PL D"
  proof -
    have "nat (int PL - 3) + 3 = PL" using p3 by linarith
    then show ?thesis unfolding tok_of_def using D1 by simp
  qed
  show ?thesis
    unfolding lz_em_pre_def
    apply runs_to_vcg
    subgoal using dq D2 by (simp add: INT_MAX_def)
    subgoal using dq D2 by (simp add: INT_MAX_def)
    apply (simp only: dq lq)
    apply (rule runs_to_weaken[OF ct_tally'_correct[OF bs ll lc0 lc1 dd]])
    by (simp (no_asm_use) only: tk0) (elim conjE, intro conjI, assumption+)
qed

lemma em_mid_correct:
  fixes ta :: lifted_globals
  defines "S \<equiv> unat (strstart_'' ta)" and "PL \<equiv> unat (prev_length_'' ta)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) ta (window_'' ta +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) ta (prev_'' ta +\<^sub>p int j)"
    and ihs: "ins_h_'' ta = hsh ta S" and ok: "ins_ok ta J (S + 1) E"
    and p3: "3 \<le> PL" and b1: "S + PL < 65536" and b2: "S + PL + 1 \<le> E" and n: "PL - 1 \<le> unat (lookahead_'' ta)"
  shows "lz_em_mid \<bullet> ta \<lbrace>\<lambda>r u5. r = Result () \<and> (\<exists>J'. ins_ok u5 J' (S + PL - 1) E) \<and>
      lz_erase (prev_length_''_update (\<lambda>_. prev_length_'' ta) u5) = lz_erase ta \<and> wb u5 = wb ta \<and>
      unat (strstart_'' u5) = S + PL - 1 \<and> unat (lookahead_'' u5) = unat (lookahead_'' ta) - (PL - 1) \<and>
      eofile_'' u5 = eofile_'' ta \<and> block_start_'' u5 = block_start_'' ta \<and> src_pos_'' u5 = src_pos_'' ta \<and>
      match_start_'' u5 = match_start_'' ta \<and> prev_length_'' u5 = 0 \<and>
      (\<exists>h. ins_h_'' u5 = upd_h (upd_h h (wb ta (S + PL - 1))) (wb ta (S + PL))) \<and>
      (rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' u5 = rsync_chunk_end_'' ta) \<and>
      (rsync_chunk_end_'' u5 \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<or>
         (rsync_'' ta \<noteq> 0 \<and> S \<le> unat (rsync_chunk_end_'' u5) \<and> unat (rsync_chunk_end_'' u5) < S + PL - 1))\<rbrace>"
proof -
  define u1 where "u1 = prev_length_''_update (\<lambda>a. a - 2) (lookahead_''_update (\<lambda>a. a - (prev_length_'' ta - 1)) ta)"
  have v8u: "\<forall>j < 65536. IS_VALID(8 word) u1 (window_'' u1 +\<^sub>p int j)"
    and v16u: "\<forall>j < 65536. IS_VALID(16 word) u1 (prev_'' u1 +\<^sub>p int j)"
    using v8 v16 unfolding u1_def by simp_all
  have Su: "unat (strstart_'' u1) = S" unfolding u1_def S_def by simp
  have cu: "unat (prev_length_'' u1) = PL - 2"
    unfolding u1_def using p3 unfolding PL_def by (simp add: unat_sub word_le_nat_alt)
  have wbu: "wb u1 = wb ta" unfolding u1_def by simp
  have ihu: "ins_h_'' u1 = hsh u1 (unat (strstart_'' u1))" unfolding Su using ihs wbu hsh_wb[OF wbu] unfolding u1_def by simp
  have oku: "ins_ok u1 J (unat (strstart_'' u1) + 1) E" unfolding Su using ok unfolding u1_def by simp
  have c1: "1 \<le> unat (prev_length_'' u1)" using cu p3 by simp
  have b1u: "unat (strstart_'' u1) + unat (prev_length_'' u1) + 2 < 65536" using Su cu b1 p3 by simp
  have b2u: "unat (strstart_'' u1) + unat (prev_length_'' u1) + 3 \<le> E" using Su cu b2 p3 by simp
  have pl1: "1 \<le> unat (prev_length_'' ta)" using p3 unfolding PL_def by simp
  have lu: "unat (lookahead_'' u1) = unat (lookahead_'' ta) - (PL - 1)"
  proof -
    have a: "unat (prev_length_'' ta - 1) = PL - 1" using pl1 unfolding PL_def by (simp add: unat_sub word_le_nat_alt)
    have "prev_length_'' ta - 1 \<le> lookahead_'' ta" using a n by (simp add: word_le_nat_alt)
    then show ?thesis unfolding u1_def using a by (simp add: unat_sub)
  qed
  have bru: "unat (strstart_'' u1) + unat (prev_length_'' u1) + 1 \<le> 65536"
    using b1u by simp
  show ?thesis
    unfolding lz_em_mid_def
    apply runs_to_vcg
    apply (fold u1_def)
    apply (rule runs_to_weaken[OF lz_rs_roll_correct[OF v8u bru]])
    subgoal premises p0 for r0 u1r
    proof -
    have r0: "r0 = Result ()" and rr: "rr_upd (unat (strstart_'' u1)) (unat (strstart_'' u1) + unat (prev_length_'' u1) + 1) u1 u1r"
      and rs0: "rsync_'' u1 = 0 \<longrightarrow> u1r = u1"
      using p0 by simp_all
    note G = rr_upd_frame[OF rr]
    have v8r: "\<forall>j < 65536. IS_VALID(8 word) u1r (window_'' u1r +\<^sub>p int j)" unfolding G using v8u .
    have v16r: "\<forall>j < 65536. IS_VALID(16 word) u1r (prev_'' u1r +\<^sub>p int j)" unfolding G using v16u .
    have ihr: "ins_h_'' u1r = hsh u1r (unat (strstart_'' u1r))" unfolding G using ihu .
    have okr: "ins_ok u1r J (unat (strstart_'' u1r) + 1) E" unfolding G using oku .
    have c1r: "1 \<le> unat (prev_length_'' u1r)" unfolding G using c1 .
    have b1r: "unat (strstart_'' u1r) + unat (prev_length_'' u1r) + 2 < 65536" unfolding G using b1u .
    have b2r: "unat (strstart_'' u1r) + unat (prev_length_'' u1r) + 3 \<le> E" unfolding G using b2u .
    have lzr: "lz_erase (prev_length_''_update (\<lambda>_. 0) u1r) = lz_erase (prev_length_''_update (\<lambda>_. 0) u1)"
      unfolding lz_erase_pl G(1) ..
    have cer: "(rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' u1r = rsync_chunk_end_'' ta) \<and>
      (rsync_chunk_end_'' u1r \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<or>
         (rsync_'' ta \<noteq> 0 \<and> S \<le> unat (rsync_chunk_end_'' u1r) \<and> unat (rsync_chunk_end_'' u1r) < S + PL - 1))"
    proof -
      have ce1: "rsync_chunk_end_'' u1 = rsync_chunk_end_'' ta" "rsync_'' u1 = rsync_'' ta" unfolding u1_def by simp_all
      have e: "unat (strstart_'' u1) + unat (prev_length_'' u1) + 1 = S + PL - 1" using Su cu p3 by simp
      note RC = rr_upd_cases[OF rr]
      show ?thesis
      proof (cases "rsync_'' ta = 0")
        case True
        then have "u1r = u1" using rs0 ce1 by simp
        then show ?thesis using ce1 by simp
      next
        case False
        then show ?thesis using RC ce1 Su cu p3 by (cases "rsync_chunk_end_'' ta = 0xFFFFFFFF") auto
      qed
    qed
    show ?thesis
    unfolding r0
    apply simp
    apply (rule runs_to_weaken[OF lz_emit_ins_correct[OF v8r v16r ihr okr c1r b1r b2r]])
    subgoal premises p for r u5
    proof -
      have p': "r = Result () \<and> (\<exists>J'. ins_ok u5 J' (unat (strstart_'' u1) + unat (prev_length_'' u1) + 1) E) \<and>
        lz_erase (prev_length_''_update (\<lambda>_. 0) u5) = lz_erase (prev_length_''_update (\<lambda>_. 0) u1) \<and> wb u5 = wb u1 \<and>
        unat (strstart_'' u5) = unat (strstart_'' u1) + unat (prev_length_'' u1) + 1 \<and> lookahead_'' u5 = lookahead_'' u1 \<and>
        eofile_'' u5 = eofile_'' u1 \<and> block_start_'' u5 = block_start_'' u1 \<and> src_pos_'' u5 = src_pos_'' u1 \<and>
        match_start_'' u5 = match_start_'' u1 \<and> prev_length_'' u5 = 0 \<and>
        (\<exists>h. ins_h_'' u5 = upd_h (upd_h h (wb u1 (unat (strstart_'' u1) + unat (prev_length_'' u1) + 1)))
            (wb u1 (unat (strstart_'' u1) + unat (prev_length_'' u1) + 2))) \<and>
        rsync_chunk_end_'' u5 = rsync_chunk_end_'' u1r"
        using p unfolding G lzr by blast
      have r: "r = Result ()" and okj: "\<exists>J'. ins_ok u5 J' (unat (strstart_'' u1) + unat (prev_length_'' u1) + 1) E"
        and q: "lz_erase (prev_length_''_update (\<lambda>_. 0) u5) = lz_erase (prev_length_''_update (\<lambda>_. 0) u1)" "wb u5 = wb u1"
          "unat (strstart_'' u5) = unat (strstart_'' u1) + unat (prev_length_'' u1) + 1"
          "lookahead_'' u5 = lookahead_'' u1" "eofile_'' u5 = eofile_'' u1"
          "block_start_'' u5 = block_start_'' u1" "src_pos_'' u5 = src_pos_'' u1" "match_start_'' u5 = match_start_'' u1"
          "prev_length_'' u5 = 0"
        and ih: "\<exists>h. ins_h_'' u5 = upd_h (upd_h h (wb u1 (unat (strstart_'' u1) + unat (prev_length_'' u1) + 1)))
            (wb u1 (unat (strstart_'' u1) + unat (prev_length_'' u1) + 2))"
        and ce5: "rsync_chunk_end_'' u5 = rsync_chunk_end_'' u1r"
        using p' by (timed2 20 \<open>blast+\<close>)
      have e1: "unat (strstart_'' u1) + unat (prev_length_'' u1) + 1 = S + PL - 1" using Su cu p3 by simp
      have e2: "unat (strstart_'' u1) + unat (prev_length_'' u1) + 2 = S + PL" using Su cu p3 by simp
      have lz: "lz_erase (prev_length_''_update (\<lambda>_. prev_length_'' ta) u5) = lz_erase ta"
      proof -
        have "lz_erase (prev_length_''_update (\<lambda>_. 0) u1) = lz_erase (prev_length_''_update (\<lambda>_. 0) ta)"
          unfolding u1_def by (simp add: lz_erase_pl)
        then show ?thesis using q(1) lz_pl0_eq by simp
      qed
      show ?thesis
        using r okj q(2-9) ih lz lu wbu cer ce5 unfolding e1 e2 by (simp add: u1_def)
    qed
    done
    qed
    done
qed

lemma em_end_correct:
  fixes u :: lifted_globals
  assumes d: "dfi0 inp off bl J u" and ihs: "ih u" and l2: "2 \<le> unat (lookahead_'' u) \<or> eofile_'' u \<noteq> 0"
    and fl: "(fl = 0 \<or> fl = 1) \<and> (unat (last_lit_'' u) = 32767 \<longrightarrow> fl = 1) \<and> (fl = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' u))"
    and nl: "1 \<le> unat (last_lit_'' u)"
    and ce: "rsync_chunk_end_'' u \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_'' u \<noteq> 0 \<and> unat (rsync_chunk_end_'' u) < unat (strstart_'' u)"
  shows "lz_em_end fl \<bullet> u \<lbrace>\<lambda>r t'. \<exists>fl'. r = Result (fl', 0, 2) \<and> lz_mid inp fl' 0 2 t' \<and> apos t' = apos u \<and> dstc t' = dstc u \<and>
    lce 0 t'\<rbrace>"
proof -
  have w: "win_inv inp off u" and tk: "tok_inv inp off bl u"
    using d unfolding dfi0_def by blast+
  have Sb: "unat (strstart_'' u) < 65536"
    using w l2 unfolding win_inv_def by auto
  have lt: "unat (last_lit_'' u) \<le> 32767"
    using tk unfolding tok_inv_def blk_st_def by blast
  show ?thesis
    unfolding lz_em_end_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF df_force_exact])
    subgoal premises pf for rf u'
    proof -
      obtain fl3 where rf: "rf = Result fl3"
        and c: "if rsync_'' u \<noteq> 0 \<and> rsync_chunk_end_'' u < ulg_of_u32 (strstart_'' u)
          then fl3 = 2 \<and> u' = rsync_chunk_end_''_update (\<lambda>_. 0xFFFFFFFF) u else fl3 = fl \<and> u' = u"
        using pf by blast
      have rs: "rs_eq u u'"
        using c rs_eq_ce[of u] rs_eq_refl[of u] by (simp split: if_splits)
      have ceu: "rsync_chunk_end_'' u' = 0xFFFFFFFF"
      proof (cases "rsync_'' u \<noteq> 0 \<and> rsync_chunk_end_'' u < ulg_of_u32 (strstart_'' u)")
        case True then show ?thesis using c by simp
      next
        case False
        have "rsync_chunk_end_'' u = 0xFFFFFFFF"
        proof (rule ccontr)
          assume a: "rsync_chunk_end_'' u \<noteq> 0xFFFFFFFF"
          then have "rsync_'' u \<noteq> 0" "unat (rsync_chunk_end_'' u) < unat (strstart_'' u)"
            using ce by simp_all
          then show False
            using False by (simp add: word_less_nat_alt unat_ucast_ulg)
        qed
        then show ?thesis using c False by simp
      qed
      have f3: "fl3 = fl \<or> (fl3 = 2 \<and> rsync_'' u \<noteq> 0)"
        using c by (auto split: if_splits)
      note G = rs_frame[OF rs]
      have d': "dfi0 inp off bl J u'" using dfi0_rs[OF rs d] .
      have ih': "ih u'" using ihs ih_rs[OF rs] by simp
      have l2': "2 \<le> unat (lookahead_'' u') \<or> eofile_'' u' \<noteq> 0" using l2 unfolding G .
      have Sb': "unat (strstart_'' u') < 65536" using Sb unfolding G .
      have ap: "apos u' = apos u" unfolding apos_def G ..
      have tk': "tok_inv inp off bl u'" using d' unfolding dfi0_def by blast
      have lt': "unat (last_lit_'' u') \<le> 32767" using lt unfolding G .
      show ?thesis
      proof (cases "fl3 = 0")
        case True
        have n0: "unat (last_lit_'' u) \<noteq> 32767" using fl f3 True by auto
        have "lz_mid inp 0 0 2 u'"
          unfolding lz_mid_def using d' ih' l2' n0 lt' unfolding G by (auto intro!: exI[of _ off])
        moreover have "lce 0 u'" unfolding lce_def using ceu by simp
        ultimately show ?thesis
          unfolding rf True using ap G by (simp; runs_to_vcg; simp)
      next
        case False
        have f: "fl3 = 1 \<or> fl3 = 2" using fl f3 False by auto
        have n1: "1 \<le> unat (last_lit_'' u')" using nl unfolding G .
        have n4: "rsync_'' u' = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' u') \<and> fl3 - 1 = 0"
          using fl f3 False unfolding G by auto
        show ?thesis
          unfolding rf apply (simp add: False)
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF tl_flush_correct[OF d' Sb' n1 f n4]])
          subgoal premises p for r t2
          proof -
            obtain bs where d2: "dfi0 inp off (bl @ bs) J t2" and r: "r = Result ()"
              and q: "unat (last_lit_'' t2) = 0" "strstart_'' t2 = strstart_'' u'" "lookahead_'' t2 = lookahead_'' u'"
                "eofile_'' t2 = eofile_'' u'" "src_pos_'' t2 = src_pos_'' u'" "ih t2" "dstc t2 = dstc u'"
                "rsync_chunk_end_'' t2 = rsync_chunk_end_'' u'"
              using p ih' by blast
            have "lz_mid inp fl3 0 2 t2"
              unfolding lz_mid_def using d2 q l2' f by (auto intro!: exI[of _ off])
            moreover have "apos t2 = apos u" unfolding apos_def using q ap unfolding apos_def by simp
            moreover have "lce 0 t2" unfolding lce_def using ceu q(8) by simp
            ultimately show ?thesis
              unfolding r using q G by (simp; runs_to_vcg; simp)
          qed
          done
      qed
    qed
    done
qed

lemma emit_correct:
  fixes t :: lifted_globals and pm :: "32 word"
  defines "S \<equiv> unat (strstart_'' t)" and "L \<equiv> unat (lookahead_'' t)" and "PL \<equiv> unat (prev_length_'' t)" and "E \<equiv> epad t"
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t J (S + 1) E" and tk: "tok_invp 1 inp off bl t"
    and o: "out_inv bl t" and ihs: "ins_h_'' t = hsh t S" and L1: "1 \<le> L" and Lc: "262 \<le> L \<or> eofile_'' t \<noteq> 0"
    and ll: "unat (last_lit_'' t) < 32767" and p3: "3 \<le> PL" and p258: "PL \<le> 258" and pmo: "pm_ok inp off D PL pm t"
    and lc: "lce 1 t"
  shows "lz_emitm pm \<bullet> t \<lbrace>\<lambda>r t'. \<exists>fl'. r = Result (fl', 0, 2) \<and> lz_mid inp fl' 0 2 t' \<and> apos t < apos t' \<and> dstc t' = dstc t \<and>
    lce 0 t'\<rbrace>"
proof -
  have bs: "blk_st t" and S1: "1 \<le> S" using tk unfolding tok_invp_def S_def by simp_all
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
  have pm: "1 \<le> D" "D \<le> 32506" "D + 1 \<le> off + S" "PL \<le> L + 1" "pm = strstart_'' t - 1 - word_of_nat D"
    "\<forall>k < PL. inp ! (off + S - 1 - D + k) = inp ! (off + S - 1 + k)"
    using pmo unfolding pm_ok_def S_def L_def by blast+
  have b1: "S + PL < 65536" and b2: "S + PL + 1 \<le> E"
    using pm(4) p258 Lb wi(1,5) Ed by (cases "eofile_'' t = 0"; simp)+
  have S6: "S < 65536" using b1 by simp
  show ?thesis
    unfolding lz_emitm_split2
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF em_pre_correct[OF bs ll S1[unfolded S_def] S6[unfolded S_def] p3[unfolded PL_def]
          p258[unfolded PL_def] pm(1,2,5)]])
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
        and ct: "cur_toks ta = cur_toks t @ [Copy PL D]"
        and te: "tl_erase ta = tl_erase t"
        and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p"
        and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p"
        using q unfolding PL_def by (timed2 30 \<open>simp_all\<close>)
      note TF = tl_frame[OF te m h8 h16 bs1]
      have mi1: "mem_inv inp ta" using TF(1) .
      have v8a: "\<forall>j < 65536. IS_VALID(8 word) ta (window_'' ta +\<^sub>p int j)"
        and v16a: "\<forall>j < 65536. IS_VALID(16 word) ta (prev_'' ta +\<^sub>p int j)"
        using mi1 unfolding mem_inv_def by simp_all
      have Sa: "unat (strstart_'' ta) = S" unfolding S_def using TF(4) by simp
      have PLa: "unat (prev_length_'' ta) = PL" unfolding PL_def using TF(11) by simp
      have hsha: "hsh ta S = hsh t S"
        unfolding hsh_def using TF(2) b1 p3 by simp
      have iha: "ins_h_'' ta = hsh ta (unat (strstart_'' ta))"
        unfolding Sa hsha using TF(9) ihs by simp
      have oka: "ins_ok ta J (unat (strstart_'' ta) + 1) E"
      proof -
        have "ins_ok ta J (S + 1) E"
          by (rule ins_ok_window[OF ok]) (use TF(2,3) E65 in auto)
        then show ?thesis using Sa by simp
      qed
      have p3a: "3 \<le> unat (prev_length_'' ta)" and b1a: "unat (strstart_'' ta) + unat (prev_length_'' ta) < 65536"
        and b2a: "unat (strstart_'' ta) + unat (prev_length_'' ta) + 1 \<le> E"
        and na: "unat (prev_length_'' ta) - 1 \<le> unat (lookahead_'' ta)"
        using Sa PLa p3 b1 b2 pm(4) TF(5) unfolding L_def by simp_all
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF em_mid_correct[OF v8a v16a iha oka p3a b1a b2a na]])
        subgoal premises p for r2 u5
        proof -
          have r2: "r2 = Result ()" and okk: "\<exists>J'. ins_ok u5 J' (S + PL - 1) E"
            and lzt0: "lz_erase (prev_length_''_update (\<lambda>_. prev_length_'' ta) u5) = lz_erase ta" and wbu: "wb u5 = wb ta"
            and s5: "unat (strstart_'' u5) = S + PL - 1" and l5: "unat (lookahead_'' u5) = L - (PL - 1)"
            and f5: "eofile_'' u5 = eofile_'' t" "block_start_'' u5 = block_start_'' t" "src_pos_'' u5 = src_pos_'' t"
            and pl5: "prev_length_'' u5 = 0"
            and ih: "\<exists>h. ins_h_'' u5 = upd_h (upd_h h (wb ta (S + PL - 1))) (wb ta (S + PL))"
            using p Sa PLa TF(5-8) unfolding L_def by (timed2 30 \<open>simp_all\<close>)
          have cm: "(rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' u5 = rsync_chunk_end_'' ta) \<and>
            (rsync_chunk_end_'' u5 \<noteq> 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<or>
               (rsync_'' ta \<noteq> 0 \<and> S \<le> unat (rsync_chunk_end_'' u5) \<and> unat (rsync_chunk_end_'' u5) < S + PL - 1))"
            using p Sa PLa by blast
          obtain J' where okj: "ins_ok u5 J' (S + PL - 1) E" using okk by blast
          define u5' where "u5' = prev_length_''_update (\<lambda>_. prev_length_'' ta) u5"
          have lzt: "lz_erase u5' = lz_erase ta" using lzt0 unfolding u5'_def .
          have wbt: "\<forall>i < 65536. wb u5' i = wb ta i" unfolding u5'_def using wbu by simp
          have g1: "unat (strstart_'' u5') = unat (strstart_'' t) + (PL - 1)" unfolding u5'_def using s5 p3 S_def by simp
          have g2: "unat (lookahead_'' u5') = unat (lookahead_'' t) - (PL - 1)" unfolding u5'_def using l5 L_def by simp
          have g3: "eofile_'' u5' = eofile_'' t" "src_pos_'' u5' = src_pos_'' t" "block_start_'' u5' = block_start_'' t"
            unfolding u5'_def using f5 by simp_all
          have gn: "PL - 1 \<le> unat (lookahead_'' t)" using pm(4) unfolding L_def by simp
          have gp: "(0::nat) \<le> 1" "(0::nat) \<le> unat (strstart_'' u5')" by simp_all
          have gm: "unat (strstart_'' t) - 1 + PL = unat (strstart_'' t) + (PL - 1) - 0" using S1 p3 unfolding S_def by simp
          have gk: "1 \<le> PL" "PL \<le> 258" using p3 p258 by simp_all
          have dec: "lz_decode [Copy PL D] (take (off + unat (strstart_'' t) - 1) inp) =
              Some (take (off + unat (strstart_'' t) - 1 + PL) inp)"
            unfolding S_def[symmetric]
          proof (rule dec_copy)
            show "0 < D" "D \<le> off + S - 1" using pm(1,3) by simp_all
            show "off + S - 1 + PL \<le> length inp" using wi(2,3) pm(4) S1 by simp
            fix k assume k: "k < PL"
            show "inp ! (off + S - 1 + k) = inp ! (off + S - 1 - D + k)" using pm(6) k by simp
          qed
          have okt: "ins_ok u5' J' (unat (strstart_'' t) + (PL - 1)) (epad t)"
            using okj p3 unfolding u5'_def S_def E_def by simp
          note EF = emit_finp[OF m w tk o te h8 h16 bs1 ct lzt wbt g1 g2 g3 gn gp gm gk dec okt]
          have u5e: "prev_length_''_update (\<lambda>_. 0) u5' = u5"
          proof -
            have "prev_length_''_update (\<lambda>_. 0) u5' = prev_length_''_update (\<lambda>_. prev_length_'' u5) u5"
              unfolding u5'_def using pl5 by simp
            then show ?thesis using pl_triv by simp
          qed
          have d5: "dfi0 inp off bl J' u5"
            using dfi0p_pl[OF EF(1), of "\<lambda>_. 0"] unfolding u5e .
          have ll5: "last_lit_'' u5 = last_lit_'' ta" using EF(2) unfolding u5'_def by simp
          have ih5: "ih u5"
            unfolding ih_def using ih wbu s5 p3 by (simp add: add.assoc)
          have l2: "2 \<le> unat (lookahead_'' u5) \<or> eofile_'' u5 \<noteq> 0"
            using l5 f5(1) Lb p258 by (cases "eofile_'' t = 0") simp_all
          have flp5: "(fl = 0 \<or> fl = 1) \<and> (unat (last_lit_'' u5) = 32767 \<longrightarrow> fl = 1) \<and> (fl = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' u5))"
            using flp ll5 by simp
          have ap: "apos t < apos u5"
          proof -
            have "apos u5 = off + unat (strstart_'' u5)" using dfi0p_apos(1)[OF d5] .
            moreover have "apos t = off + S" unfolding apos_def using wi(2) unfolding L_def by simp
            ultimately show ?thesis using s5 p3 by simp
          qed
          have ds: "dstc u5 = dstc t"
          proof -
            have "dstc u5' = dstc ta" using lz_erase_sel(8,9)[OF lzt] by simp
            then show ?thesis using tl_sel(9,10)[OF te] unfolding u5'_def by simp
          qed
          have rs5: "rsync_'' u5 = rsync_'' ta"
          proof -
            have "rsync_'' u5' = rsync_'' ta" by (rule lz_erase_rs[OF lzt])
            then show ?thesis unfolding u5'_def by simp
          qed
          have rsa: "rsync_'' ta = rsync_'' t" and cea: "rsync_chunk_end_'' ta = rsync_chunk_end_'' t"
            using tl_erase_rs[OF te] tl_erase_ce[OF te] by simp_all
          have nl5: "1 \<le> unat (last_lit_'' u5)"
            using ll5 ct by (simp add: length_cur_toks[symmetric])
          have ce5: "rsync_chunk_end_'' u5 \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_'' u5 \<noteq> 0 \<and> unat (rsync_chunk_end_'' u5) < unat (strstart_'' u5)"
            using cm lc rs5 rsa cea s5 p3 S1 unfolding lce_def S_def by auto
          show ?thesis
            unfolding r2
            apply simp
            apply (rule runs_to_weaken[OF em_end_correct[OF d5 ih5 l2 flp5 nl5 ce5]])
            using ap ds by auto
        qed
        done
    qed
    done
qed

subsection \<open>The literal branches\<close>

definition lz_lit_pre :: "(int, lifted_globals) res_monad" where
  "lz_lit_pre = do {
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s - 1)));
     lc \<leftarrow> gets (\<lambda>s. uint (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s - 1))));
     ct_tally' 0 lc
   }"

definition lz_lit_tail :: "int \<Rightarrow> 32 word \<Rightarrow> (int \<times> int \<times> 32 word, lifted_globals) res_monad" where
  "lz_lit_tail flush ml = do {
     df_rs_roll 1;
     modify (strstart_''_update (\<lambda>a. a + 1));
     modify (lookahead_''_update (\<lambda>a. a - 1));
     return (flush, 1, ml)
   }"

definition lz_lit_end :: "int \<Rightarrow> 32 word \<Rightarrow> (int \<times> int \<times> 32 word, lifted_globals) res_monad" where
  "lz_lit_end flush ml = do {
     flush \<leftarrow> df_force flush;
     unless (flush = 0) (tl_flush flush);
     lz_lit_tail flush ml
   }"

lemma lz_lit1: "lz_lit fl 1 ml = do { flush \<leftarrow> lz_lit_pre; lz_lit_end flush ml }"
  unfolding lz_lit_def lz_lit_pre_def lz_lit_end_def lz_lit_tail_def by (simp add: bind_assoc)

lemma lz_lit0: "lz_lit fl 0 ml = do { flush \<leftarrow> lz_force0 fl; lz_lit_tail flush ml }"
  unfolding lz_lit_def lz_lit_tail_def by (simp add: bind_assoc)

lemma lit_pre_correct:
  fixes t :: lifted_globals
  assumes bs: "blk_st t" and ll: "unat (last_lit_'' t) < 32767" and S1: "1 \<le> unat (strstart_'' t)"
    and S6: "unat (strstart_'' t) \<le> 65536" and v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
  shows "lz_lit_pre \<bullet> t \<lbrace>\<lambda>r ta. (r = Result 0 \<or> r = Result 1) \<and> (unat (last_lit_'' ta) = 32767 \<longrightarrow> r = Result 1) \<and>
    (r = Result 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' ta)) \<and> blk_st ta \<and>
    cur_toks ta = cur_toks t @ [Lit (wb t (unat (strstart_'' t) - 1))] \<and> tl_erase ta = tl_erase t \<and>
    (\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p) \<and>
    (\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p)\<rbrace>"
proof -
  have us: "unat (strstart_'' t - 1) = unat (strstart_'' t) - 1"
    using S1 by (simp add: unat_sub word_le_nat_alt)
  have lcq: "heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t - 1)) = wb t (unat (strstart_'' t) - 1)"
    unfolding hw_wb us ..
  have lc0: "0 \<le> uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t - 1)))" by simp
  have lc1: "uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t - 1))) < 256"
    using uint_lt2p[of "heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t - 1))"] by simp
  have d0: "(0::int) = 0 \<or> (1 \<le> (0::int) \<and> (0::int) \<le> 32768)" by simp
  have tk0: "tok_of 0 (uint (heap_w8 t (window_'' t +\<^sub>p uint (strstart_'' t - 1)))) = Lit (wb t (unat (strstart_'' t) - 1))"
    unfolding lcq tok_of_def by simp
  show ?thesis
    unfolding lz_lit_pre_def
    apply runs_to_vcg
    subgoal unfolding uint_nat us by (rule v8[rule_format]) (use S1 S6 in simp)
    apply (rule runs_to_weaken[OF ct_tally'_correct[OF bs ll lc0 lc1 d0]])
    by (simp (no_asm_use) only: tk0) (elim conjE, intro conjI, assumption+)
qed

lemma lit_fin:
  fixes u :: lifted_globals
  defines "S \<equiv> unat (strstart_'' u)" and "L \<equiv> unat (lookahead_'' u)" and "M \<equiv> unat (match_start_'' u)"
    and "u' \<equiv> lookahead_''_update (\<lambda>a. a - 1) (strstart_''_update (\<lambda>a. a + 1) u)"
  assumes m: "mem_inv inp u" and w: "win_inv inp off u" and tk: "tok_inv inp off bl u" and o: "out_inv bl u"
    and ok: "ins_ok u J (S + 1) (epad u)" and ihs: "ins_h_'' u = hsh u S" and L1: "1 \<le> L"
    and Lc: "262 \<le> L \<or> eofile_'' u \<noteq> 0" and ll: "unat (last_lit_'' u) < 32767" and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2"
    and m258: "unat ml \<le> 258" and m2: "unat ml < 2 \<longrightarrow> L < 2"
    and mf: "3 \<le> unat ml \<longrightarrow> unat ml \<le> L \<and> 0 < M \<and> M < S \<and> S - M \<le> 32506 \<and> (\<forall>k < unat ml. wb u (M + k) = wb u (S + k))"
  shows "lz_mid inp fl 1 ml u'" "apos u' = apos u + 1" "dstc u' = dstc u"
proof -
  have eq: "u' = strstart_''_update (\<lambda>a. a + 1) (lookahead_''_update (\<lambda>a. a - 1) u)" unfolding u'_def by simp
  note A = dfi0p_adv[OF m w tk o L1[unfolded L_def], folded eq]
  have ok': "ins_ok u' J (unat (strstart_'' u')) (epad u')" using ok A(5,7) unfolding S_def eq by simp
  have d: "dfi0p 1 inp off bl J u'" unfolding dfi0p_def using A(1-4) ok' by blast
  have wi: "S + L \<le> 65536" "unat (src_pos_'' u) = off + S + L" "\<forall>i < S + L. wb u i = inp ! (off + i)"
    using w unfolding win_inv_def S_def L_def by blast+
  have ms': "match_start_'' u' = match_start_'' u" and ss': "strstart_'' u' = strstart_'' u + 1"
    and ih': "ins_h_'' u' = ins_h_'' u" and ef': "eofile_'' u' = eofile_'' u" and ll': "last_lit_'' u' = last_lit_'' u"
    and ds': "dstc u' = dstc u"
    unfolding u'_def by simp_all
  have pmc: "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' u') u')"
  proof
    assume m3: "3 \<le> unat ml"
    have mL: "unat ml \<le> L" and M0: "0 < M" and MS: "M < S" and Md: "S - M \<le> 32506"
      and eqw: "\<forall>k < unat ml. wb u (M + k) = wb u (S + k)"
      using mf m3 by blast+
    define D where "D = S - M"
    have w1: "word_of_nat D = strstart_'' u - match_start_'' u"
    proof -
      have "match_start_'' u \<le> strstart_'' u" using MS unfolding M_def S_def by (simp add: word_le_nat_alt)
      then have a: "unat (strstart_'' u - match_start_'' u) = D" unfolding D_def S_def M_def by (simp add: unat_sub)
      have "word_of_nat (unat (strstart_'' u - match_start_'' u)) = strstart_'' u - match_start_'' u" by simp
      then show ?thesis unfolding a .
    qed
    have "pm_ok inp off D (unat ml) (match_start_'' u') u'"
      unfolding pm_ok_def
    proof (intro conjI)
      show "1 \<le> D" "D \<le> 32506" using M0 MS Md unfolding D_def by simp_all
      show "D + 1 \<le> off + unat (strstart_'' u')" using A(5) MS unfolding D_def S_def by simp
      show "unat ml \<le> unat (lookahead_'' u') + 1" using A(6) mL L1 unfolding L_def by simp
      show "match_start_'' u' = strstart_'' u' - 1 - word_of_nat D" unfolding ms' ss' w1 by simp
      show "\<forall>k < unat ml. inp ! (off + unat (strstart_'' u') - 1 - D + k) = inp ! (off + unat (strstart_'' u') - 1 + k)"
      proof (intro allI impI)
        fix k assume k: "k < unat ml"
        have e1: "off + unat (strstart_'' u') - 1 - D + k = off + (M + k)" using A(5) MS unfolding D_def S_def by simp
        have e2: "off + unat (strstart_'' u') - 1 + k = off + (S + k)" using A(5) unfolding S_def by simp
        have "wb u (M + k) = inp ! (off + (M + k))" using wi(3) k mL MS by simp
        moreover have "wb u (S + k) = inp ! (off + (S + k))" using wi(3) k mL by simp
        ultimately show "inp ! (off + unat (strstart_'' u') - 1 - D + k) = inp ! (off + unat (strstart_'' u') - 1 + k)"
          unfolding e1 e2 using eqw k by simp
      qed
    qed
    then show "\<exists>D. pm_ok inp off D (unat ml) (match_start_'' u') u'" by blast
  qed
  have ihu: "ih u'"
  proof -
    have "ins_h_'' u' = upd_h (upd_h (upd_h 0 (wb u S)) (wb u' (S + 1))) (wb u' (S + 1 + 1))"
      using ih' ihs A(8) unfolding hsh_def hash3_def by (simp add: add.assoc)
    then show ?thesis unfolding ih_def A(5) S_def by blast
  qed
  have l2: "2 \<le> unat (lookahead_'' u') \<or> eofile_'' u' \<noteq> 0"
    using A(6) ef' Lc unfolding L_def by auto
  have mL0: "unat ml < 2 \<longrightarrow> lookahead_'' u' = 0"
  proof
    assume "unat ml < 2"
    then have "L = 1" using m2 L1 by simp
    then have "unat (lookahead_'' u') = 0" using A(6) unfolding L_def by simp
    then show "lookahead_'' u' = 0" by (simp add: unat_eq_zero)
  qed
  have ex: "\<exists>off bl J. dfi0p (nat 1) inp off bl J u' \<and> (3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' u') u'))"
    using d pmc by auto
  show "lz_mid inp fl 1 ml u'"
    unfolding lz_mid_def using ex ihu l2 ll' ll fl m258 mL0 by simp
  show "apos u' = apos u + 1"
    using dfi0p_apos(1)[OF d] A(5) wi(2) unfolding apos_def S_def L_def by simp
  show "dstc u' = dstc u" by (rule ds')
qed

lemma apos_adv:
  fixes u :: lifted_globals
  assumes "1 \<le> unat (lookahead_'' u)" "unat (lookahead_'' u) \<le> unat (src_pos_'' u)"
  shows "apos u < apos (lookahead_''_update (\<lambda>a. a - 1) (strstart_''_update (\<lambda>a. a + 1) u))"
proof -
  have "unat (lookahead_'' u - 1) = unat (lookahead_'' u) - 1"
    using assms(1) by (simp add: unat_sub word_le_nat_alt)
  then show ?thesis unfolding apos_def using assms by simp
qed

lemma lit_tail_correct:
  fixes u :: lifted_globals
  defines "S \<equiv> unat (strstart_'' u)" and "L \<equiv> unat (lookahead_'' u)" and "M \<equiv> unat (match_start_'' u)"
  assumes m: "mem_inv inp u" and w: "win_inv inp off u" and tk: "tok_inv inp off bl u" and o: "out_inv bl u"
    and ok: "ins_ok u J (S + 1) (epad u)" and ihs: "ins_h_'' u = hsh u S" and L1: "1 \<le> L"
    and Lc: "262 \<le> L \<or> eofile_'' u \<noteq> 0" and ll: "unat (last_lit_'' u) < 32767" and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2"
    and m258: "unat ml \<le> 258" and m2: "unat ml < 2 \<longrightarrow> L < 2"
    and mf: "3 \<le> unat ml \<longrightarrow> unat ml \<le> L \<and> 0 < M \<and> M < S \<and> S - M \<le> 32506 \<and> (\<forall>k < unat ml. wb u (M + k) = wb u (S + k))"
    and ceu: "rsync_chunk_end_'' u = 0xFFFFFFFF"
  shows "lz_lit_tail fl ml \<bullet> u \<lbrace>\<lambda>r t'. r = Result (fl, 1, ml) \<and> lz_mid inp fl 1 ml t' \<and> apos t' = apos u + 1 \<and>
    dstc t' = dstc u \<and> lce 1 t'\<rbrace>"
proof -
  note LF = lit_fin[OF m w tk o ok[unfolded S_def] ihs[unfolded S_def] L1[unfolded L_def] Lc[unfolded L_def] ll fl m258
      m2[unfolded L_def] mf[unfolded S_def L_def M_def]]
  have v8: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    using m unfolding mem_inv_def by blast
  have SL: "S + L \<le> 65536" using w unfolding win_inv_def S_def L_def by blast
  have b: "unat (strstart_'' u) + unat (1::32 word) \<le> 65536" using SL L1 unfolding S_def by simp
  show ?thesis
    unfolding lz_lit_tail_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF df_rs_roll_correct[OF v8 b]])
    subgoal premises p for r t3
    proof -
      have r: "r = Result ()" and rr: "rr_upd S (S + 1) u t3" and rz: "rsync_'' u = 0 \<longrightarrow> t3 = u"
        using p unfolding S_def by simp_all
      define X2 where "X2 = lookahead_''_update (\<lambda>a. a - 1) (strstart_''_update (\<lambda>a. a + 1) u)"
      define X3 where "X3 = lookahead_''_update (\<lambda>a. a - 1) (strstart_''_update (\<lambda>a. a + 1) t3)"
      have rs: "rs_eq X2 X3"
        unfolding X2_def X3_def by (rule rs_eq_fun[OF rr_rs[OF rr]]) simp
      note F = rs_frame[OF rs]
      have lm: "lz_mid inp fl 1 ml X3" using lz_mid_rs[OF rs LF(1)[folded X2_def]] .
      have ap: "apos X3 = apos u + 1" using LF(2)[folded X2_def] unfolding apos_def F .
      have ds: "dstc X3 = dstc u" using LF(3)[folded X2_def] unfolding F .
      have s3: "unat (strstart_'' X3) = S + 1"
      proof -
        have "strstart_'' t3 = strstart_'' u" using rr_upd_frame(6)[OF rr] .
        then show ?thesis unfolding X3_def S_def using SL L1 unfolding S_def L_def by (simp add: unat_inc32)
      qed
      have lc: "lce 1 X3"
      proof -
        have "rsync_chunk_end_'' X3 = rsync_chunk_end_'' t3" "rsync_'' X3 = rsync_'' u"
          unfolding X3_def using rr_upd_frame(16)[OF rr] by simp_all
        moreover have "rsync_chunk_end_'' t3 \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_'' u \<noteq> 0 \<and> unat (rsync_chunk_end_'' t3) = S"
        proof -
          assume a: "rsync_chunk_end_'' t3 \<noteq> 0xFFFFFFFF"
          have "rsync_'' u \<noteq> 0" using rz a ceu by auto
          moreover have "S \<le> unat (rsync_chunk_end_'' t3) \<and> unat (rsync_chunk_end_'' t3) < S + 1"
            using rr_upd_cases(2)[OF rr ceu] a by simp
          ultimately show "rsync_'' u \<noteq> 0 \<and> unat (rsync_chunk_end_'' t3) = S" by simp
        qed
        ultimately show ?thesis unfolding lce_def using s3 by auto
      qed
      show ?thesis
        unfolding r apply simp apply runs_to_vcg
        using lm ap ds lc unfolding X3_def by simp_all
    qed
    done
qed

lemma lit_end_correct:
  fixes u :: lifted_globals
  defines "S \<equiv> unat (strstart_'' u)" and "L \<equiv> unat (lookahead_'' u)" and "M \<equiv> unat (match_start_'' u)"
  assumes m: "mem_inv inp u" and w: "win_inv inp off u" and tk: "tok_inv inp off bl u" and o: "out_inv bl u"
    and ok: "ins_ok u J (S + 1) (epad u)" and ihs: "ins_h_'' u = hsh u S" and L1: "1 \<le> L"
    and Lc: "262 \<le> L \<or> eofile_'' u \<noteq> 0"
    and fl: "(fl = 0 \<or> fl = 1) \<and> (unat (last_lit_'' u) = 32767 \<longrightarrow> fl = 1) \<and> (fl = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' u))"
    and m258: "unat ml \<le> 258" and m2: "unat ml < 2 \<longrightarrow> L < 2"
    and mf: "3 \<le> unat ml \<longrightarrow> unat ml \<le> L \<and> 0 < M \<and> M < S \<and> S - M \<le> 32506 \<and> (\<forall>k < unat ml. wb u (M + k) = wb u (S + k))"
    and nl: "1 \<le> unat (last_lit_'' u)"
    and ce: "rsync_chunk_end_'' u \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_'' u \<noteq> 0 \<and> unat (rsync_chunk_end_'' u) < S"
  shows "lz_lit_end fl ml \<bullet> u \<lbrace>\<lambda>r t'. \<exists>fl'. r = Result (fl', 1, ml) \<and> lz_mid inp fl' 1 ml t' \<and> apos u < apos t' \<and>
    dstc t' = dstc u \<and> lce 1 t'\<rbrace>"
proof -
  have lt: "unat (last_lit_'' u) \<le> 32767"
    using tk unfolding tok_inv_def blk_st_def by blast
  show ?thesis
    unfolding lz_lit_end_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF df_force_exact])
    subgoal premises pf for rf u'
    proof -
      obtain fl3 where rf: "rf = Result fl3"
        and c: "if rsync_'' u \<noteq> 0 \<and> rsync_chunk_end_'' u < ulg_of_u32 (strstart_'' u)
          then fl3 = 2 \<and> u' = rsync_chunk_end_''_update (\<lambda>_. 0xFFFFFFFF) u else fl3 = fl \<and> u' = u"
        using pf by blast
      have rs: "rs_eq u u'"
        using c rs_eq_ce[of u] rs_eq_refl[of u] by (simp split: if_splits)
      have ceu: "rsync_chunk_end_'' u' = 0xFFFFFFFF"
      proof (cases "rsync_'' u \<noteq> 0 \<and> rsync_chunk_end_'' u < ulg_of_u32 (strstart_'' u)")
        case True then show ?thesis using c by simp
      next
        case False
        have "rsync_chunk_end_'' u = 0xFFFFFFFF"
        proof (rule ccontr)
          assume a: "rsync_chunk_end_'' u \<noteq> 0xFFFFFFFF"
          then have "rsync_'' u \<noteq> 0" "unat (rsync_chunk_end_'' u) < unat (strstart_'' u)"
            using ce unfolding S_def by simp_all
          then show False
            using False by (simp add: word_less_nat_alt unat_ucast_ulg)
        qed
        then show ?thesis using c False by simp
      qed
      have f3: "fl3 = fl \<or> (fl3 = 2 \<and> rsync_'' u \<noteq> 0)"
        using c by (auto split: if_splits)
      note F = rs_frame[OF rs]
      note RP = rs_parts[OF rs m]
      have m': "mem_inv inp u'" and w': "win_inv inp off u'" and tk': "tok_inv inp off bl u'" and o': "out_inv bl u'"
        using RP w tk o by simp_all
      have ok': "ins_ok u' J (unat (strstart_'' u') + 1) (epad u')" using ok unfolding F S_def .
      have ihs': "ins_h_'' u' = hsh u' (unat (strstart_'' u'))" using ihs unfolding F S_def .
      have L1': "1 \<le> unat (lookahead_'' u')" and Lc': "262 \<le> unat (lookahead_'' u') \<or> eofile_'' u' \<noteq> 0"
        and m2': "unat ml < 2 \<longrightarrow> unat (lookahead_'' u') < 2"
        using L1 Lc m2 unfolding F L_def by simp_all
      have mf': "3 \<le> unat ml \<longrightarrow> unat ml \<le> unat (lookahead_'' u') \<and> 0 < unat (match_start_'' u') \<and>
          unat (match_start_'' u') < unat (strstart_'' u') \<and> unat (strstart_'' u') - unat (match_start_'' u') \<le> 32506 \<and>
          (\<forall>k < unat ml. wb u' (unat (match_start_'' u') + k) = wb u' (unat (strstart_'' u') + k))"
        using mf unfolding F S_def L_def M_def .
      have Sb: "unat (strstart_'' u') < 65536"
        using w' L1' unfolding win_inv_def by auto
      have apu: "apos u' = apos u" unfolding apos_def F ..
      show ?thesis
      proof (cases "fl3 = 0")
        case True
        have ll': "unat (last_lit_'' u') < 32767" using fl f3 True lt unfolding F by auto
        have fl0: "(0::int) = 0 \<or> (0::int) = 1 \<or> (0::int) = 2" by simp
        note LT = lit_tail_correct[OF m' w' tk' o' ok' ihs' L1' Lc' ll' fl0 m258 m2' mf' ceu]
        show ?thesis
          unfolding rf apply (simp add: True)
          apply (rule runs_to_weaken[OF LT])
          using apu F by auto
      next
        case False
        have f: "fl3 = 1 \<or> fl3 = 2" using fl f3 False by auto
        have n1: "1 \<le> unat (last_lit_'' u')" using nl unfolding F .
        have n4: "rsync_'' u' = 0 \<longrightarrow> 4096 \<le> unat (last_lit_'' u') \<and> fl3 - 1 = 0"
          using fl f3 False unfolding F by auto
        show ?thesis
          unfolding rf apply (simp add: False)
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF tl_flush2[OF m' w' tk' o' ok' Sb n1 f n4]])
          subgoal premises p for r t2
          proof -
            obtain bs where r: "r = Result ()"
              and q: "mem_inv inp t2" "win_inv inp off t2" "tok_inv inp off (bl @ bs) t2" "out_inv (bl @ bs) t2"
                "ins_ok t2 J (unat (strstart_'' u') + 1) (epad t2)" "match_start_'' t2 = match_start_'' u'" "\<forall>i < 65536. wb t2 i = wb u' i"
                "unat (last_lit_'' t2) = 0" "strstart_'' t2 = strstart_'' u'" "lookahead_'' t2 = lookahead_'' u'"
                "eofile_'' t2 = eofile_'' u'" "src_pos_'' t2 = src_pos_'' u'" "ins_h_'' t2 = ins_h_'' u'" "dstc t2 = dstc u'"
                "rsync_chunk_end_'' t2 = rsync_chunk_end_'' u'"
              using p by blast
            have S2: "unat (strstart_'' u') + 2 < 65536" using w' Lc' L1' unfolding win_inv_def by auto
            have wa: "unat (strstart_'' u') + unat (lookahead_'' u') \<le> 65536" using w' unfolding win_inv_def by blast
            have hh2: "hsh t2 (unat (strstart_'' u')) = hsh u' (unat (strstart_'' u'))" unfolding hsh_def using q(7) S2 by simp
            have ih2: "ins_h_'' t2 = hsh t2 (unat (strstart_'' t2))"
              using q(9,13) ihs' hh2 by simp
            have mf2: "3 \<le> unat ml \<longrightarrow> unat ml \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
                unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
                (\<forall>k < unat ml. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))"
            proof
              assume m3: "3 \<le> unat ml"
              then have a: "unat ml \<le> unat (lookahead_'' u')" "0 < unat (match_start_'' u')" "unat (match_start_'' u') < unat (strstart_'' u')"
                "unat (strstart_'' u') - unat (match_start_'' u') \<le> 32506"
                "\<forall>k < unat ml. wb u' (unat (match_start_'' u') + k) = wb u' (unat (strstart_'' u') + k)"
                using mf' by blast+
              have "\<forall>k < unat ml. wb t2 (unat (match_start_'' u') + k) = wb t2 (unat (strstart_'' u') + k)"
                using a q(7) wa by simp
              then show "unat ml \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
                unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
                (\<forall>k < unat ml. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))"
                using a q(6,9,10) by simp
            qed
            have ok2: "ins_ok t2 J (unat (strstart_'' t2) + 1) (epad t2)" using q(5,9) by simp
            have c1: "1 \<le> unat (lookahead_'' t2)" "262 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0"
              "unat (last_lit_'' t2) < 32767" "fl3 = 0 \<or> fl3 = 1 \<or> fl3 = 2" "unat ml < 2 \<longrightarrow> unat (lookahead_'' t2) < 2"
              using L1' Lc' q(8,10,11) m2' f by auto
            have ce2: "rsync_chunk_end_'' t2 = 0xFFFFFFFF" using q(15) ceu by simp
            note LT = lit_tail_correct[OF q(1-4) ok2 ih2 c1(1-4) m258 c1(5) mf2 ce2]
            have apt: "apos t2 = apos u" unfolding apos_def using q(10,12) apu unfolding apos_def by simp
            show ?thesis
              unfolding r apply simp
              apply (rule runs_to_weaken[OF LT])
              using apt q(14) F by auto
          qed
          done
      qed
    qed
    done
qed

lemma lit_correct:
  fixes t :: lifted_globals and fl ma :: int and ml :: "32 word"
  defines "S \<equiv> unat (strstart_'' t)" and "L \<equiv> unat (lookahead_'' t)" and "M \<equiv> unat (match_start_'' t)"
  assumes m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t J (S + 1) (epad t)"
    and tk: "tok_invp (nat ma) inp off bl t" and o: "out_inv bl t" and ihs: "ins_h_'' t = hsh t S" and L1: "1 \<le> L"
    and Lc: "262 \<le> L \<or> eofile_'' t \<noteq> 0" and ll: "unat (last_lit_'' t) < 32767" and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2"
    and ma: "ma = 0 \<or> ma = 1" and m258: "unat ml \<le> 258" and m2: "unat ml < 2 \<longrightarrow> L < 2"
    and mf: "3 \<le> unat ml \<longrightarrow> unat ml \<le> L \<and> 0 < M \<and> M < S \<and> S - M \<le> 32506 \<and> (\<forall>k < unat ml. wb t (M + k) = wb t (S + k))"
    and lc: "lce ma t"
  shows "lz_lit fl ma ml \<bullet> t \<lbrace>\<lambda>r t'. \<exists>fl'. r = Result (fl', 1, ml) \<and> lz_mid inp fl' 1 ml t' \<and> apos t < apos t' \<and>
    dstc t' = dstc t \<and> lce 1 t'\<rbrace>"
proof (cases "ma = 0")
  case True
  have tk0: "tok_inv inp off bl t" using tk True by simp
  have ce0: "rsync_chunk_end_'' t = 0xFFFFFFFF" using lc True unfolding lce_def by simp
  note LT = lit_tail_correct[OF m w tk0 o ok[unfolded S_def] ihs[unfolded S_def] L1[unfolded L_def] Lc[unfolded L_def] ll fl m258
      m2[unfolded L_def] mf[unfolded S_def L_def M_def] ce0]
  have nc: "\<not> (rsync_'' t \<noteq> 0 \<and> rsync_chunk_end_'' t < ulg_of_u32 (strstart_'' t))"
  proof -
    have "S + L \<le> 65536" using w unfolding win_inv_def S_def L_def by blast
    then have "unat (ulg_of_u32 (strstart_'' t)) < 4294967295"
      unfolding S_def by (simp add: unat_ucast_ulg)
    then show ?thesis using ce0 by (simp add: word_less_nat_alt)
  qed
  have f0: "lz_force0 fl \<bullet> t \<lbrace>\<lambda>r t'. r = Result fl \<and> t' = t\<rbrace>"
    unfolding lz_force0_def using nc by runs_to_vcg
  show ?thesis
    unfolding True lz_lit0
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF f0])
    apply clarsimp
    apply (rule runs_to_weaken[OF LT])
    by auto
next
  case False
  then have ma1: "ma = 1" using ma by simp
  have tk1: "tok_invp 1 inp off bl t" using tk ma1 by simp
  have bs: "blk_st t" and S1: "1 \<le> S" using tk1 unfolding tok_invp_def S_def by simp_all
  have v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
    using m unfolding mem_inv_def by blast
  have wi: "S + L \<le> 65536" "unat (src_pos_'' t) = off + S + L" "unat (src_pos_'' t) \<le> length inp"
    "\<forall>i < S + L. wb t i = inp ! (off + i)"
    using w unfolding win_inv_def S_def L_def by blast+
  have S6: "S \<le> 65536" using wi(1) by simp
  have E65: "epad t \<le> 65536"
    using w unfolding win_inv_def epad_def by auto
  show ?thesis
    unfolding ma1 lz_lit1
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF lit_pre_correct[OF bs ll S1[unfolded S_def] S6[unfolded S_def] v8]])
    subgoal premises q for r ta
    proof -
      obtain fl' :: int where r: "r = Result fl'"
        and flp: "(fl' = 0 \<or> fl' = 1) \<and> (unat (last_lit_'' ta) = 32767 \<longrightarrow> fl' = 1) \<and> (fl' = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' ta))"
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
        and ct: "cur_toks ta = cur_toks t @ [Lit (wb t (unat (strstart_'' t) - 1))]"
        and te: "tl_erase ta = tl_erase t"
        and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p"
        and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p"
        using q by (timed2 30 \<open>simp_all\<close>)
      note TF = tl_frame[OF te m h8 h16 bs1]
      have g1: "unat (strstart_'' ta) = unat (strstart_'' t) + 0" and g2: "unat (lookahead_'' ta) = unat (lookahead_'' t) - 0"
        using TF(4,5) by simp_all
      have g3: "eofile_'' ta = eofile_'' t" "src_pos_'' ta = src_pos_'' t" "block_start_'' ta = block_start_'' t"
        using TF(6-8) by simp_all
      have gn: "0 \<le> unat (lookahead_'' t)" by simp
      have gp: "(0::nat) \<le> 1" "(0::nat) \<le> unat (strstart_'' ta)" by simp_all
      have gm: "unat (strstart_'' t) - 1 + 1 = unat (strstart_'' t) + 0 - 0" using S1 unfolding S_def by simp
      have gk: "(1::nat) \<le> 1" "(1::nat) \<le> 258" by simp_all
      have dec: "lz_decode [Lit (wb t (unat (strstart_'' t) - 1))] (take (off + unat (strstart_'' t) - 1) inp) =
          Some (take (off + unat (strstart_'' t) - 1 + 1) inp)"
      proof -
        have "inp ! (off + (S - 1)) = wb t (S - 1)" using wi(4) S1 L1 by simp
        moreover have "off + (S - 1) < length inp" using wi(2,3) L1 S1 by simp
        moreover have "off + S - 1 = off + (S - 1)" using S1 by simp
        ultimately show ?thesis unfolding S_def[symmetric] using dec_lit[of "off + (S - 1)" inp] by simp
      qed
      have wbr: "\<forall>i < 65536. wb ta i = wb ta i" by simp
      note EC = emit_finc[OF m w tk1 o te h8 h16 bs1 ct refl wbr g1 g2 g3 gn gp gm gk dec]
      have oka: "ins_ok ta J (unat (strstart_'' ta) + 1) (epad ta)"
      proof -
        have "ins_ok ta J (S + 1) (epad t)"
          by (rule ins_ok_window[OF ok]) (use TF(2,3) E65 in auto)
        then show ?thesis using EC(6) TF(4) unfolding S_def by simp
      qed
      have tka: "tok_inv inp off bl ta" using EC(3) by simp
      have S2: "S + 2 < 65536" using w Lc L1 unfolding win_inv_def S_def L_def by auto
      have hsha: "hsh ta S = hsh t S"
        unfolding hsh_def using TF(2) S2 by simp
      have iha: "ins_h_'' ta = hsh ta (unat (strstart_'' ta))"
        using TF(4,9) ihs hsha unfolding S_def by simp
      have flp': "(fl' = 0 \<or> fl' = 1) \<and> (unat (last_lit_'' ta) = 32767 \<longrightarrow> fl' = 1) \<and> (fl' = 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' ta))"
        using flp .
      have La: "1 \<le> unat (lookahead_'' ta)" "262 \<le> unat (lookahead_'' ta) \<or> eofile_'' ta \<noteq> 0"
        "unat ml < 2 \<longrightarrow> unat (lookahead_'' ta) < 2"
        using L1 Lc m2 TF(5,6) unfolding L_def by simp_all
      have mfa: "3 \<le> unat ml \<longrightarrow> unat ml \<le> unat (lookahead_'' ta) \<and> 0 < unat (match_start_'' ta) \<and>
          unat (match_start_'' ta) < unat (strstart_'' ta) \<and> unat (strstart_'' ta) - unat (match_start_'' ta) \<le> 32506 \<and>
          (\<forall>k < unat ml. wb ta (unat (match_start_'' ta) + k) = wb ta (unat (strstart_'' ta) + k))"
      proof
        assume m3: "3 \<le> unat ml"
        then have a: "unat ml \<le> L" "0 < M" "M < S" "S - M \<le> 32506" "\<forall>k < unat ml. wb t (M + k) = wb t (S + k)"
          using mf by blast+
        have "\<forall>k < unat ml. wb ta (M + k) = wb ta (S + k)"
          using a TF(2) wi(1) by simp
        then show "unat ml \<le> unat (lookahead_'' ta) \<and> 0 < unat (match_start_'' ta) \<and>
          unat (match_start_'' ta) < unat (strstart_'' ta) \<and> unat (strstart_'' ta) - unat (match_start_'' ta) \<le> 32506 \<and>
          (\<forall>k < unat ml. wb ta (unat (match_start_'' ta) + k) = wb ta (unat (strstart_'' ta) + k))"
          using a TF(4,5,10) unfolding M_def S_def L_def by simp
      qed
      have nla: "1 \<le> unat (last_lit_'' ta)"
        using ct by (simp add: length_cur_toks[symmetric])
      have cea: "rsync_chunk_end_'' ta \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_'' ta \<noteq> 0 \<and> unat (rsync_chunk_end_'' ta) < unat (strstart_'' ta)"
        using lc ma1 tl_erase_ce[OF te] tl_erase_rs[OF te] TF(4) unfolding lce_def by auto
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_weaken[OF lit_end_correct[OF EC(1,2) tka EC(4) oka iha La(1,2) flp' m258 La(3) mfa nla cea]])
        using TF(4,5,7) tl_sel(9,10)[OF te] unfolding apos_def by auto
    qed
    done
qed

lemma lz_partsp:
  fixes t t' :: lifted_globals
  assumes d: "dfi0p p inp off bl I t" and lz: "lz_erase t' = lz_erase t" and w: "wb t' = wb t"
    and f: "strstart_'' t' = strstart_'' t" "lookahead_'' t' = lookahead_'' t" "eofile_'' t' = eofile_'' t"
      "src_pos_'' t' = src_pos_'' t" "block_start_'' t' = block_start_'' t"
  shows "mem_inv inp t'" "win_inv inp off t'" "tok_invp p inp off bl t'" "out_inv bl t'"
    "last_lit_'' t' = last_lit_'' t" "prev_length_'' t' = prev_length_'' t" "epad t' = epad t"
proof -
  have m: "mem_inv inp t" and wi: "win_inv inp off t" and tk: "tok_invp p inp off bl t" and o: "out_inv bl t"
    using d unfolding dfi0p_def by blast+
  note LF = lz_frame[OF lz m]
  note LS = lz_erase_sel[OF lz]
  have bs: "blk_st t" using tk unfolding tok_invp_def by blast
  show "mem_inv inp t'" by (rule LF(1))
  have rd: "rd_ok inp t' = rd_ok inp t"
    using lz_erase_crc[OF lz] by (intro rd_ok_cong[OF f(4)]) simp_all
  show "win_inv inp off t'" using wi unfolding win_inv_def f w rd .
  show "tok_invp p inp off bl t'" using tk LF(2)[OF bs] LF(3)[OF bs] lz_erase_rs[OF lz] unfolding tok_invp_def f by simp
  show "out_inv bl t'" using o LF(4) LF(5) unfolding out_inv_def by simp
  show "last_lit_'' t' = last_lit_'' t" "prev_length_'' t' = prev_length_'' t" using LS by simp_all
  show "epad t' = epad t" unfolding epad_def f ..
qed

subsection \<open>Insertion and matching\<close>

definition lz_A :: "32 word \<Rightarrow> (32 word \<times> 32 word, lifted_globals) res_monad" where
  "lz_A ml = do {
     hh \<leftarrow> df_ins;
     modify (prev_length_''_update (\<lambda>old. ml));
     pm \<leftarrow> gets match_start_'';
     ml2 \<leftarrow> lz_match hh;
     return (pm, ml2)
   }"

definition lz_fill :: "(unit, lifted_globals) res_monad" where
  "lz_fill = whileLoop (\<lambda>_ s. lookahead_'' s < 0x106 \<and> eofile_'' s = 0) (\<lambda>_. fill_window') ()"

lemma lz_body_split: "lz_body fl ma ml = do {
     (pm, ml2) \<leftarrow> lz_A ml;
     (fl2, ma2, ml3) \<leftarrow> condition (\<lambda>s. 3 \<le> prev_length_'' s \<and> ml2 \<le> prev_length_'' s) (lz_emitm pm) (lz_lit fl ma ml2);
     lz_fill;
     return (fl2, ma2, ml3)
   }"
  unfolding lz_body_def lz_A_def lz_fill_def by (simp add: bind_assoc)

definition lzA_post :: "byte list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lzA_post inp fl ma ml pm ml2 t t2 \<longleftrightarrow>
     (\<exists>off bl J. mem_inv inp t2 \<and> win_inv inp off t2 \<and> ins_ok t2 J (unat (strstart_'' t2) + 1) (epad t2) \<and>
        tok_invp (nat ma) inp off bl t2 \<and> out_inv bl t2 \<and> (3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) pm t2))) \<and>
     ins_h_'' t2 = hsh t2 (unat (strstart_'' t2)) \<and> 1 \<le> unat (lookahead_'' t2) \<and>
     (262 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0) \<and> unat (last_lit_'' t2) < 32767 \<and>
     (fl = 0 \<or> fl = 1 \<or> fl = 2) \<and> (ma = 0 \<or> ma = 1) \<and> prev_length_'' t2 = ml \<and> 2 \<le> unat ml \<and> unat ml \<le> 258 \<and>
     (3 \<le> unat ml \<longrightarrow> ma = 1) \<and> unat ml2 \<le> 258 \<and> (unat ml2 < 2 \<longrightarrow> unat (lookahead_'' t2) < 2) \<and>
     (3 \<le> unat ml2 \<and> unat ml < unat ml2 \<longrightarrow> unat ml2 \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
       unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
       (\<forall>k < unat ml2. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))) \<and>
     apos t2 = apos t \<and> dstc t2 = dstc t \<and> lce ma t2"

lemma lzA_correct:
  fixes t :: lifted_globals
  assumes li: "lz_inv inp fl ma ml t" and L0: "lookahead_'' t \<noteq> 0"
  shows "lz_A ml \<bullet> t \<lbrace>\<lambda>r t2. \<exists>pm ml2. r = Result (pm, ml2) \<and> lzA_post inp fl ma ml pm ml2 t t2\<rbrace>"
proof -
  define S where "S = unat (strstart_'' t)"
  obtain off bl I where d: "dfi0p (nat ma) inp off bl I t"
    and pmo: "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' t) t)"
    and ihs: "ih t" and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0" and ll: "unat (last_lit_'' t) < 32767"
    and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2" and ma: "ma = 0 \<or> ma = 1" and m258: "unat ml \<le> 258"
    and mL0: "unat ml < 2 \<longrightarrow> lookahead_'' t = 0" and m3: "3 \<le> unat ml \<longrightarrow> ma = 1" and lc: "lce ma t"
    using li unfolding lz_inv_def by blast
  have L1: "1 \<le> unat (lookahead_'' t)" using L0 by (simp add: Suc_le_eq unat_gt_0)
  have m2: "2 \<le> unat ml" using mL0 L0 by linarith
  have m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t I S (epad t)"
    using d unfolding dfi0p_def S_def by blast+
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
    unfolding lz_A_def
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
        "match_start_'' t1 = match_start_'' t" "rsync_chunk_end_'' t1 = rsync_chunk_end_'' t"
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
      define t1' where "t1' = prev_length_''_update (\<lambda>old. ml) t1"
      have S1: "unat (strstart_'' t1') = S" unfolding t1'_def using q(6) unfolding S_def by (timed2 30 \<open>simp\<close>)
      have v8': "\<forall>j < 65536. IS_VALID(8 word) t1' (window_'' t1' +\<^sub>p int j)"
        and v16': "\<forall>j < 65536. IS_VALID(16 word) t1' (prev_'' t1' +\<^sub>p int j)"
        using lz_valid[OF q(4) v8 v16] unfolding t1'_def by simp_all
      have pl1: "2 \<le> unat (prev_length_'' t1')" "unat (prev_length_'' t1') \<le> 258"
        unfolding t1'_def using m2 m258 by simp_all
      have ok1': "ins_ok t1' (insert (unat (strstart_'' t1')) I) (unat (strstart_'' t1') + 1) (epad t)"
        using ok1 S1 unfolding t1'_def by (timed2 30 \<open>simp\<close>)
      have IS': "I \<subseteq> {..<unat (strstart_'' t1')}" using IS S1 by (timed2 30 \<open>simp\<close>)
      have hhf': "hh \<noteq> 0 \<Longrightarrow> unat hh \<in> I \<and> hsh t1' (unat hh) = hsh t1' (unat (strstart_'' t1'))"
        using hhf S1 unfolding t1'_def by (timed2 30 \<open>simp\<close>)
      show ?thesis
        unfolding r
        apply simp
        apply runs_to_vcg
        apply (fold t1'_def)
        apply (rule runs_to_weaken[OF lz_match_correct[OF v8' v16' pl1 ok1' IS' hhf']])
         apply assumption
        subgoal premises p2 for r2 t2
        proof -
          obtain ml2 where r2: "r2 = Result ml2"
            and mo: "lzm_ok t1' (unat (strstart_'' t1')) (unat (lookahead_'' t1')) (unat (prev_length_'' t1')) ml2 t2"
            using p2 by (timed2 30 \<open>blast\<close>)
          obtain ms where t2: "t2 = match_start_''_update (\<lambda>_. ms) t1'"
            using mo unfolding lzm_ok_def by (timed2 30 \<open>blast\<close>)
          define tp where "tp = prev_length_''_update (\<lambda>old. ml) t"
          have dp: "dfi0p (nat ma) inp off bl I tp" unfolding tp_def by (rule dfi0p_pl[OF d])
          have lz2: "lz_erase t2 = lz_erase tp"
            unfolding t2 t1'_def tp_def using q(4) by (simp add: lz_erase_pl)
          have wb2: "wb t2 = wb tp" unfolding t2 t1'_def tp_def using q(5) by simp
          have f2: "strstart_'' t2 = strstart_'' tp" "lookahead_'' t2 = lookahead_'' tp" "eofile_'' t2 = eofile_'' tp"
            "src_pos_'' t2 = src_pos_'' tp" "block_start_'' t2 = block_start_'' tp"
            unfolding t2 t1'_def tp_def using q by (timed2 30 \<open>simp_all\<close>)
          note LP = lz_partsp[OF dp lz2 wb2 f2]
          have ep: "epad tp = epad t" unfolding tp_def epad_def by simp
          have ok2: "ins_ok t2 (insert S I) (unat (strstart_'' t2) + 1) (epad t2)"
            using ok1 f2(1) LP(7) ep unfolding t2 t1'_def tp_def S_def by (timed2 30 \<open>simp\<close>)
          have ih2: "ins_h_'' t2 = hsh t2 (unat (strstart_'' t2))"
            using q(1) hsh_wb[OF wb2] f2(1) unfolding t2 t1'_def tp_def H_def S_def by (timed2 30 \<open>simp\<close>)
          have pm2: "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' t1) t2)"
          proof
            assume "3 \<le> unat ml"
            then obtain D where "pm_ok inp off D (unat ml) (match_start_'' t) t" using pmo by blast
            moreover have "strstart_'' t2 = strstart_'' t" "lookahead_'' t2 = lookahead_'' t"
              using f2(1,2) unfolding tp_def by simp_all
            ultimately have "pm_ok inp off D (unat ml) (match_start_'' t1) t2"
              using q(11) pm_ok_cong by metis
            then show "\<exists>D. pm_ok inp off D (unat ml) (match_start_'' t1) t2" by blast
          qed
          have plt2: "prev_length_'' t2 = ml" unfolding t2 t1'_def by simp
          have mo2: "unat ml2 \<le> 258 \<and> (unat ml2 < 2 \<longrightarrow> unat (lookahead_'' t2) < 2) \<and>
             (3 \<le> unat ml2 \<and> unat ml < unat ml2 \<longrightarrow> unat ml2 \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
             unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
             (\<forall>k < unat ml2. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k)))"
          proof -
            have wq: "wb t1' = wb t2" using wb2 unfolding t2 t1'_def tp_def using q(5) by simp
            have sq: "strstart_'' t1' = strstart_'' t2" "lookahead_'' t1' = lookahead_'' t2" "prev_length_'' t1' = ml"
              unfolding t2 t1'_def by simp_all
            show ?thesis using mo unfolding lzm_ok_def Let_def wq sq by (timed2 30 \<open>simp\<close>)
          qed
          have ap2: "apos t2 = apos t" unfolding apos_def using f2 unfolding tp_def by simp
          have ds2: "dstc t2 = dstc t" using lz_erase_sel(8,9)[OF lz2] unfolding tp_def by simp
          have L2: "1 \<le> unat (lookahead_'' t2)" "262 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0"
            using L1 Lc f2(2,3) unfolding tp_def by simp_all
          have ll2: "unat (last_lit_'' t2) < 32767" using LP(5) ll unfolding tp_def by simp
          have lc2: "lce ma t2"
          proof -
            have "rsync_chunk_end_'' t2 = rsync_chunk_end_'' t" "strstart_'' t2 = strstart_'' t" "rsync_'' t2 = rsync_'' t"
              unfolding t2 t1'_def using q(6,12) lz_erase_rs[OF q(4)] by simp_all
            then show ?thesis using lc unfolding lce_def by simp
          qed
          have "lzA_post inp fl ma ml (match_start_'' t1) ml2 t t2"
            unfolding lzA_post_def
            using LP(1-4) ok2 pm2 ih2 L2 ll2 fl ma plt2 m2 m258 m3 mo2 ap2 ds2 lc2 by blast
          then show ?thesis using r2 by (timed2 30 \<open>simp\<close>)
        qed
        done
    qed
    done
qed

subsection \<open>The loop body\<close>

lemma lz_fill_correct:
  fixes t :: lifted_globals
  assumes mi: "lz_mid inp fl ma ml t" and lc: "lce ma t"
  shows "lz_fill \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> lz_inv inp fl ma ml t' \<and> apos t' = apos t \<and> dstc t' = dstc t\<rbrace>"
proof -
  obtain off bl J where d: "dfi0p (nat ma) inp off bl J t"
    and pmo: "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) (match_start_'' t) t)"
    and ihs: "ih t" and l2: "2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0" and ll: "unat (last_lit_'' t) < 32767"
    and rest: "fl = 0 \<or> fl = 1 \<or> fl = 2" "ma = 0 \<or> ma = 1" "unat ml \<le> 258" "3 \<le> unat ml \<longrightarrow> ma = 1"
    and mL0: "unat ml < 2 \<longrightarrow> lookahead_'' t = 0"
    using mi unfolding lz_mid_def by blast
  have c: "True \<longrightarrow> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> ih t" using l2 ihs by simp
  show ?thesis
    unfolding lz_fill_def
    apply (rule runs_to_weaken[OF fill_loop2[OF d c]])
    subgoal premises p for r t'
    proof -
      obtain off' I' where d': "dfi0p (nat ma) inp off' bl I' t'" and ab: "off' + unat (strstart_'' t') = off + unat (strstart_'' t)"
        using p by blast
      have r: "r = Result ()" and Lc: "262 \<le> unat (lookahead_'' t') \<or> eofile_'' t' \<noteq> 0" and ih': "ih t'"
        and lg: "unat (lookahead_'' t) \<le> unat (lookahead_'' t')" and es: "eofile_'' t \<noteq> 0 \<longrightarrow> t' = t"
        and ll': "last_lit_'' t' = last_lit_'' t" and ds: "dstc t' = dstc t"
        and msq: "strstart_'' t' - match_start_'' t' = strstart_'' t - match_start_'' t"
        and lc': "lce ma t'"
        using p lc by simp_all
      have pm': "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off' D (unat ml) (match_start_'' t') t')"
      proof
        assume m3: "3 \<le> unat ml"
        then obtain D where pd: "pm_ok inp off D (unat ml) (match_start_'' t) t" using pmo by blast
        have a: "1 \<le> D" "D \<le> 32506" "D + 1 \<le> off + unat (strstart_'' t)" "unat ml \<le> unat (lookahead_'' t) + 1"
          "match_start_'' t = strstart_'' t - 1 - word_of_nat D"
          "\<forall>k < unat ml. inp ! (off + unat (strstart_'' t) - 1 - D + k) = inp ! (off + unat (strstart_'' t) - 1 + k)"
          using pd unfolding pm_ok_def by blast+
        have "match_start_'' t' = strstart_'' t' - 1 - word_of_nat D"
        proof -
          have "strstart_'' t - match_start_'' t = 1 + word_of_nat D" using a(5) by simp
          then have "strstart_'' t' - match_start_'' t' = 1 + word_of_nat D" using msq by simp
          then show ?thesis by (simp add: algebra_simps)
        qed
        then have "pm_ok inp off' D (unat ml) (match_start_'' t') t'"
          unfolding pm_ok_def using a ab lg by simp
        then show "\<exists>D. pm_ok inp off' D (unat ml) (match_start_'' t') t'" by blast
      qed
      have mL0': "unat ml < 2 \<longrightarrow> lookahead_'' t' = 0"
        using mL0 l2 es by auto
      have "lz_inv inp fl ma ml t'"
        unfolding lz_inv_def using d' pm' ih' Lc ll ll' rest mL0' lc' by auto
      moreover have "apos t' = apos t"
        using dfi0p_apos(1)[OF d] dfi0p_apos(1)[OF d'] ab by simp
      ultimately show ?thesis using r ds by simp
    qed
    done
qed

lemma body_lz:
  fixes t :: lifted_globals
  assumes li: "lz_inv inp fl ma ml t" and L0: "lookahead_'' t \<noteq> 0"
  shows "lz_body fl ma ml \<bullet> t \<lbrace>\<lambda>r t'. \<forall>v'. r = Result v' \<longrightarrow> lz_inv inp (fst v') (fst (snd v')) (snd (snd v')) t' \<and>
    length inp - apos t' < length inp - apos t \<and> dstc t' = dstc t\<rbrace>"
proof -
  have apt: "apos t \<le> length inp"
  proof -
    obtain off bl J where "dfi0p (nat ma) inp off bl J t" using li unfolding lz_inv_def by blast
    then show ?thesis by (rule dfi0p_apos(2))
  qed
  show ?thesis
    unfolding lz_body_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF lzA_correct[OF li L0]])
    subgoal premises p for r t2
    proof -
      obtain pm ml2 where r: "r = Result (pm, ml2)" and ap: "lzA_post inp fl ma ml pm ml2 t t2"
        using p by blast
      obtain off bl J where m: "mem_inv inp t2" and w: "win_inv inp off t2"
        and ok: "ins_ok t2 J (unat (strstart_'' t2) + 1) (epad t2)" and tk: "tok_invp (nat ma) inp off bl t2"
        and o: "out_inv bl t2" and pmo: "3 \<le> unat ml \<longrightarrow> (\<exists>D. pm_ok inp off D (unat ml) pm t2)"
        using ap unfolding lzA_post_def by blast
      have ihs: "ins_h_'' t2 = hsh t2 (unat (strstart_'' t2))" and L1: "1 \<le> unat (lookahead_'' t2)"
        and Lc: "262 \<le> unat (lookahead_'' t2) \<or> eofile_'' t2 \<noteq> 0" and ll: "unat (last_lit_'' t2) < 32767"
        and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2" and ma: "ma = 0 \<or> ma = 1" and pl: "prev_length_'' t2 = ml"
        and m2: "2 \<le> unat ml" and m258: "unat ml \<le> 258" and m3: "3 \<le> unat ml \<longrightarrow> ma = 1"
        and n258: "unat ml2 \<le> 258" and n2: "unat ml2 < 2 \<longrightarrow> unat (lookahead_'' t2) < 2"
        and nf: "3 \<le> unat ml2 \<and> unat ml < unat ml2 \<longrightarrow> unat ml2 \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
          unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
          (\<forall>k < unat ml2. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))"
        and ap2: "apos t2 = apos t" and ds2: "dstc t2 = dstc t" and lc2: "lce ma t2"
        using ap unfolding lzA_post_def by blast+
      have Q: "\<And>v t3. (\<exists>fl' ma'. v = (fl', ma', snd (snd v)) \<and> lz_mid inp fl' ma' (snd (snd v)) t3 \<and> lce ma' t3) \<Longrightarrow>
          apos t2 < apos t3 \<Longrightarrow> dstc t3 = dstc t2 \<Longrightarrow>
          (do { lz_fill; return v } \<bullet> t3 \<lbrace>\<lambda>r t'. \<forall>v'. r = Result v' \<longrightarrow> lz_inv inp (fst v') (fst (snd v')) (snd (snd v')) t' \<and>
            length inp - apos t' < length inp - apos t \<and> dstc t' = dstc t\<rbrace>)"
      proof -
        fix v t3
        assume a: "\<exists>fl' ma'. v = (fl', ma', snd (snd v)) \<and> lz_mid inp fl' ma' (snd (snd v)) t3 \<and> lce ma' t3"
          and b: "apos t2 < apos t3" and c: "dstc t3 = dstc t2"
        obtain fl' ma' where v: "v = (fl', ma', snd (snd v))" and mi: "lz_mid inp fl' ma' (snd (snd v)) t3"
          and lc3: "lce ma' t3" using a by blast
        show "(do { lz_fill; return v } \<bullet> t3 \<lbrace>\<lambda>r t'. \<forall>v'. r = Result v' \<longrightarrow> lz_inv inp (fst v') (fst (snd v')) (snd (snd v')) t' \<and>
            length inp - apos t' < length inp - apos t \<and> dstc t' = dstc t\<rbrace>)"
          apply (rule runs_to_bind)
          apply (rule runs_to_weaken[OF lz_fill_correct[OF mi lc3]])
          subgoal premises q for r4 t4
          proof -
            have r4: "r4 = Result ()" and li4: "lz_inv inp fl' ma' (snd (snd v)) t4" and a4: "apos t4 = apos t3"
              and d4: "dstc t4 = dstc t3" using q by simp_all
            have le: "apos t4 \<le> length inp"
            proof -
              obtain off bl J where "dfi0p (nat ma') inp off bl J t4" using li4 unfolding lz_inv_def by blast
              then show ?thesis by (rule dfi0p_apos(2))
            qed
            have "length inp - apos t4 < length inp - apos t" using a4 b ap2 le by linarith
            moreover have "lz_inv inp (fst v) (fst (snd v)) (snd (snd v)) t4"
              using li4 v by (metis fst_conv snd_conv)
            moreover have "\<forall>a aa b. v = (a, aa, b) \<longrightarrow> lz_inv inp a aa b t4"
              using li4 v by auto
            ultimately show ?thesis unfolding r4 using d4 c ds2 by (simp; runs_to_vcg; simp)
          qed
          done
      qed
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_bind)
        apply (rule runs_to_condition)
        subgoal premises c
        proof -
          have p3: "3 \<le> unat (prev_length_'' t2)" and le: "ml2 \<le> prev_length_'' t2"
            using c by (simp_all add: word_le_nat_alt)
          have p3': "3 \<le> unat ml" using p3 pl by simp
          obtain D where pd: "pm_ok inp off D (unat (prev_length_'' t2)) pm t2" using pmo p3' pl by auto
          have tk1: "tok_invp 1 inp off bl t2" using tk m3 p3' by simp
          have lc1: "lce 1 t2" using lc2 m3 p3' by simp
          show ?thesis
            apply (rule runs_to_weaken[OF emit_correct[OF m w ok tk1 o ihs L1 Lc ll p3 _ pd lc1]])
            subgoal using m258 pl by simp
            subgoal premises e for r3 t3
            proof -
              obtain fl' where r3: "r3 = Result (fl', 0, 2)" and mi: "lz_mid inp fl' 0 2 t3" and a3: "apos t2 < apos t3"
                and d3: "dstc t3 = dstc t2" and lc3: "lce 0 t3" using e by blast
              have "\<exists>fl'' ma'. (fl', 0::int, 2::32 word) = (fl'', ma', snd (snd (fl', 0::int, 2::32 word))) \<and>
                  lz_mid inp fl'' ma' (snd (snd (fl', 0::int, 2::32 word))) t3 \<and> lce ma' t3"
                using mi lc3 by simp
              note QQ = Q[OF this a3 d3]
              show ?thesis unfolding r3 using QQ by simp
            qed
            done
        qed
        subgoal premises c
        proof -
          have mf: "3 \<le> unat ml2 \<longrightarrow> unat ml2 \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
              unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
              (\<forall>k < unat ml2. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))"
          proof
            assume n3: "3 \<le> unat ml2"
            have "unat ml < unat ml2"
            proof (cases "3 \<le> unat ml")
              case True
              then have "\<not> ml2 \<le> prev_length_'' t2" using c pl by (simp add: word_le_nat_alt)
              then show ?thesis using pl by (simp add: word_le_nat_alt)
            next
              case False
              then show ?thesis using n3 by simp
            qed
            then show "unat ml2 \<le> unat (lookahead_'' t2) \<and> 0 < unat (match_start_'' t2) \<and>
              unat (match_start_'' t2) < unat (strstart_'' t2) \<and> unat (strstart_'' t2) - unat (match_start_'' t2) \<le> 32506 \<and>
              (\<forall>k < unat ml2. wb t2 (unat (match_start_'' t2) + k) = wb t2 (unat (strstart_'' t2) + k))"
              using nf n3 by blast
          qed
          show ?thesis
            apply (rule runs_to_weaken[OF lit_correct[OF m w ok tk o ihs L1 Lc ll fl ma n258 n2 mf lc2]])
            subgoal premises e for r3 t3
            proof -
              obtain fl' where r3: "r3 = Result (fl', 1, ml2)" and mi: "lz_mid inp fl' 1 ml2 t3" and a3: "apos t2 < apos t3"
                and d3: "dstc t3 = dstc t2" and lc3: "lce 1 t3" using e by blast
              have "\<exists>fl'' ma'. (fl', 1::int, ml2) = (fl'', ma', snd (snd (fl', 1::int, ml2))) \<and>
                  lz_mid inp fl'' ma' (snd (snd (fl', 1::int, ml2))) t3 \<and> lce ma' t3"
                using mi lc3 by simp
              note QQ = Q[OF this a3 d3]
              show ?thesis unfolding r3 using QQ by simp
            qed
            done
        qed
        done
    qed
    done
qed

subsection \<open>The main loop and the final block\<close>

lemma lz_main_loop:
  fixes t :: lifted_globals
  assumes li: "lz_inv inp 0 0 2 t"
  shows "(whileLoop (\<lambda>(fl, ma, ml) s. lookahead_'' s \<noteq> 0) (\<lambda>(fl, ma, ml). lz_body fl ma ml) (0, 0, 2)
      :: (int \<times> int \<times> 32 word, lifted_globals) res_monad) \<bullet> t
    \<lbrace>\<lambda>r t'. \<exists>fl ma ml. r = Result (fl, ma, ml) \<and> lz_inv inp fl ma ml t' \<and> lookahead_'' t' = 0 \<and> dstc t' = dstc t\<rbrace>"
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>v t'. lz_inv inp (fst v) (fst (snd v)) (snd (snd v)) t' \<and> dstc t' = dstc t"
        and R = "measure (\<lambda>(_ :: int \<times> int \<times> 32 word, t :: lifted_globals). length inp - apos t)"])
  subgoal by simp
  subgoal using li by simp
  subgoal for v t' by (cases v) auto
  subgoal premises p for v t'
  proof -
    obtain fl ma ml where v: "v = (fl, ma, ml)" by (cases v)
    have li': "lz_inv inp fl ma ml t'" and L0: "lookahead_'' t' \<noteq> 0" and d: "dstc t' = dstc t"
      using p unfolding v by simp_all
    show ?thesis
      unfolding v prod.case
      apply (rule runs_to_weaken[OF body_lz[OF li' L0]])
      using d by auto
  qed
  done

lemma lz_final1: "lz_final fl 1 = do { r \<leftarrow> lz_lit_pre; df_final fl }"
  unfolding lz_final_def lz_lit_pre_def by (simp add: bind_assoc)

lemma lz_final0: "lz_final fl 0 = df_final fl"
  unfolding lz_final_def by simp

lemma lz_final_correct:
  fixes t :: lifted_globals
  assumes li: "lz_inv inp fl ma ml t" and L0: "lookahead_'' t = 0"
  shows "lz_final fl ma \<bullet> t \<lbrace>\<lambda>r t'. (\<exists>x. r = Result x) \<and> df_res inp t' \<and> dstc t' = dstc t\<rbrace>"
proof -
  obtain off bl I where d: "dfi0p (nat ma) inp off bl I t"
    and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0" and ll: "unat (last_lit_'' t) < 32767"
    and fl: "fl = 0 \<or> fl = 1 \<or> fl = 2" and ma: "ma = 0 \<or> ma = 1"
    using li unfolding lz_inv_def by blast
  have e: "eofile_'' t \<noteq> 0" using Lc L0 by simp
  show ?thesis
  proof (cases "ma = 0")
    case True
    have d0: "dfi0 inp off bl I t" using d True by simp
    show ?thesis
      unfolding True lz_final0
      apply (rule runs_to_weaken[OF df_final2[OF d0 e L0 fl]])
      using dframe_sel(6,7) by fastforce
  next
    case False
    then have ma1: "ma = 1" using ma by simp
    have m: "mem_inv inp t" and w: "win_inv inp off t" and ok: "ins_ok t I (unat (strstart_'' t)) (epad t)"
      and tk1: "tok_invp 1 inp off bl t" and o: "out_inv bl t"
      using d ma1 unfolding dfi0p_def by simp_all
    have bs: "blk_st t" and S1: "1 \<le> unat (strstart_'' t)" using tk1 unfolding tok_invp_def by simp_all
    have v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
      using m unfolding mem_inv_def by blast
    have wi: "unat (strstart_'' t) + unat (lookahead_'' t) \<le> 65536"
      "unat (src_pos_'' t) = off + unat (strstart_'' t) + unat (lookahead_'' t)" "unat (src_pos_'' t) \<le> length inp"
      "\<forall>i < unat (strstart_'' t) + unat (lookahead_'' t). wb t i = inp ! (off + i)"
      using w unfolding win_inv_def by blast+
    have S6: "unat (strstart_'' t) \<le> 65536" using wi(1) by simp
    have E65: "epad t \<le> 65536"
      using w unfolding win_inv_def epad_def by auto
    show ?thesis
      unfolding ma1 lz_final1
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF lit_pre_correct[OF bs ll S1 S6 v8]])
      subgoal premises q for r ta
      proof -
        have bs1: "blk_st ta"
          and ct: "cur_toks ta = cur_toks t @ [Lit (wb t (unat (strstart_'' t) - 1))]"
          and te: "tl_erase ta = tl_erase t"
          and h8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' t +\<^sub>p int k) \<longrightarrow> heap_w8 ta p = heap_w8 t p"
          and h16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' t +\<^sub>p int k) \<longrightarrow> heap_w16 ta p = heap_w16 t p"
          and r: "r = Result 0 \<or> r = Result 1"
          using q by (timed2 30 \<open>simp_all\<close>)
        note TF = tl_frame[OF te m h8 h16 bs1]
        have g1: "unat (strstart_'' ta) = unat (strstart_'' t) + 0" and g2: "unat (lookahead_'' ta) = unat (lookahead_'' t) - 0"
          using TF(4,5) by simp_all
        have g3: "eofile_'' ta = eofile_'' t" "src_pos_'' ta = src_pos_'' t" "block_start_'' ta = block_start_'' t"
          using TF(6-8) by simp_all
        have gn: "0 \<le> unat (lookahead_'' t)" by simp
        have gp: "(0::nat) \<le> 1" "(0::nat) \<le> unat (strstart_'' ta)" by simp_all
        have gm: "unat (strstart_'' t) - 1 + 1 = unat (strstart_'' t) + 0 - 0" using S1 by simp
        have gk: "(1::nat) \<le> 1" "(1::nat) \<le> 258" by simp_all
        have dec: "lz_decode [Lit (wb t (unat (strstart_'' t) - 1))] (take (off + unat (strstart_'' t) - 1) inp) =
            Some (take (off + unat (strstart_'' t) - 1 + 1) inp)"
        proof -
          define S where "S = unat (strstart_'' t)"
          have "inp ! (off + (S - 1)) = wb t (S - 1)" using wi(4) S1 unfolding S_def by simp
          moreover have "off + (S - 1) < length inp" using wi(2,3) S1 unfolding S_def by simp
          moreover have "off + S - 1 = off + (S - 1)" using S1 unfolding S_def by simp
          ultimately show ?thesis unfolding S_def[symmetric] using dec_lit[of "off + (S - 1)" inp] by simp
        qed
        have wbr: "\<forall>i < 65536. wb ta i = wb ta i" by simp
        note EC = emit_finc[OF m w tk1 o te h8 h16 bs1 ct refl wbr g1 g2 g3 gn gp gm gk dec]
        have oka: "ins_ok ta I (unat (strstart_'' ta)) (epad ta)"
        proof -
          have "ins_ok ta I (unat (strstart_'' t)) (epad t)"
            by (rule ins_ok_window[OF ok]) (use TF(2,3) E65 in auto)
          then show ?thesis using EC(6) TF(4) by simp
        qed
        have da: "dfi0 inp off bl I ta" unfolding dfi0p_def using EC(1-4) oka by simp
        have ea: "eofile_'' ta \<noteq> 0" and La: "lookahead_'' ta = 0" using e L0 TF(5,6) by simp_all
        have dsa: "dstc ta = dstc t" using tl_sel(9,10)[OF te] by simp
        have rr: "\<exists>v. r = Result v" using r by auto
        show ?thesis
          using rr apply clarsimp
          apply (rule runs_to_weaken[OF df_final2[OF da ea La fl]])
          using dframe_sel(6,7) dsa by fastforce
      qed
      done
  qed
qed

subsection \<open>Correctness\<close>

theorem deflate_lazy_correct:
  fixes t :: lifted_globals
  assumes d: "dfi0 inp off bl J t" and ihs: "ih t" and Lc: "262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0"
    and ll: "unat (last_lit_'' t) < 32767" and ce0: "rsync_chunk_end_'' t = 0xFFFFFFFF"
  shows "deflate_lazy \<bullet> t \<lbrace>\<lambda>r t'. (\<exists>x. r = Result x) \<and> df_res inp t' \<and> dstc t' = dstc t\<rbrace>"
proof -
  have li: "lz_inv inp 0 0 2 t"
    unfolding lz_inv_def lce_def using d ihs Lc ll ce0 by (auto intro!: exI[of _ off])
  show ?thesis
    unfolding deflate_lazy_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF lz_main_loop[OF li]])
    subgoal premises p for r t1
    proof -
      obtain fl ma ml where r: "r = Result (fl, ma, ml)" and l1: "lz_inv inp fl ma ml t1" and L0: "lookahead_'' t1 = 0"
        and d1: "dstc t1 = dstc t"
        using p by blast
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_weaken[OF lz_final_correct[OF l1 L0]])
        using d1 by simp
    qed
    done
qed

end

end
