theory Zip_Deflate_Fast_Body
  imports Zip_Longest_Match_Unaligned
begin

context zip_pre
begin

section \<open>\<open>deflate_fast\<close>\<close>

definition df_ins :: "(32 word, lifted_globals) res_monad" where
  "df_ins = do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint ((2::32 word) + strstart_'' s))); modify (\<lambda>s::lifted_globals. ins_h_''_update (\<lambda>a::32 word. ((a << (5::nat)) xor UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p uint ((2::32 word) + strstart_'' s)))) && (0x7FFF::32 word)) s); guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint ((0x8000::32 word) + ins_h_'' s))); guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint (strstart_'' s && (0x7FFF::32 word)))); hash_head::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint ((0x8000::32 word) + ins_h_'' s)))); modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>a::16 word ptr \<Rightarrow> 16 word. a(prev_'' s +\<^sub>p uint (strstart_'' s && (0x7FFF::32 word)) := UCAST(32 \<rightarrow> 16) hash_head)) s); modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>a::16 word ptr \<Rightarrow> 16 word. a(prev_'' s +\<^sub>p uint ((0x8000::32 word) + ins_h_'' s) := UCAST(32 \<rightarrow> 16) (strstart_'' s))) s); return hash_head }"

definition df_match :: "32 word \<Rightarrow> 32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "df_match hash_head match_length = condition (\<lambda>s::lifted_globals. hash_head \<noteq> 0 \<and> strstart_'' s - hash_head \<le> (0x7EFA::32 word) \<and> ulg_of_u32 (strstart_'' s) \<le> (0xFEFA::ulg)) (do { ml::int \<leftarrow> longest_match' hash_head; match_length::32 word \<leftarrow> return (word_of_int ml); condition (\<lambda>s::lifted_globals. lookahead_'' s < match_length) (gets lookahead_'') (return match_length) }) (return match_length)"

definition df_rs_roll :: "32 word \<Rightarrow> (unit, lifted_globals) res_monad" where
  "df_rs_roll n = condition (\<lambda>s::lifted_globals. rsync_'' s \<noteq> 0) (do { start::32 word \<leftarrow> gets strstart_''; rsync_roll' start n }) skip"

definition df_force :: "int \<Rightarrow> (int, lifted_globals) res_monad" where
  "df_force flush = condition (\<lambda>s::lifted_globals. rsync_'' s \<noteq> 0 \<and> rsync_chunk_end_'' s < ulg_of_u32 (strstart_'' s)) (do { modify (rsync_chunk_end_''_update (\<lambda>old::ulg. 0xFFFFFFFF)); return 2 }) (return flush)"

definition df_emit :: "32 word \<Rightarrow> (int \<times> 32 word, lifted_globals) res_monad" where
  "df_emit match_length = condition (\<lambda>s::lifted_globals. (3::32 word) \<le> match_length) (do { guard (\<lambda>s::lifted_globals. 0 \<le> (2147483645::int) + sint match_length); guard (\<lambda>s::lifted_globals. sint match_length \<le> (2147483650::int)); dist::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (UCAST(32 \<rightarrow> 32 signed) (strstart_'' s) - UCAST(32 \<rightarrow> 32 signed) (match_start_'' s))); flush::int \<leftarrow> ct_tally' dist (sint match_length - (3::int)); modify (lookahead_''_update (\<lambda>a::32 word. a - match_length)); df_rs_roll match_length; match_length::32 word \<leftarrow> condition (\<lambda>s::lifted_globals. match_length \<le> max_lazy_match_'' s) (do { modify (strstart_''_update (\<lambda>a::32 word. a + 1)); hash_head::32 word \<leftarrow> df_ins; match_length::32 word \<leftarrow> whileLoop (\<lambda>(match_length::32 word) s::lifted_globals. match_length \<noteq> 0) (\<lambda>match_length::32 word. do { modify (strstart_''_update (\<lambda>a::32 word. a + 1)); hash_head::32 word \<leftarrow> df_ins; return (match_length - 1) }) ((0xFFFFFFFE::32 word) + match_length); modify (strstart_''_update (\<lambda>a::32 word. a + 1)); return match_length }) (do { modify (strstart_''_update (\<lambda>a::32 word. a + match_length)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s))); modify (\<lambda>s::lifted_globals. s\<lparr>ins_h_'' := UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)))\<rparr>); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + 1))); modify (\<lambda>s::lifted_globals. ins_h_''_update (\<lambda>a::32 word. ((a << (5::nat)) xor UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1)))) && (0x7FFF::32 word)) s); return 0 }); return (flush, match_length) }) (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s))); lc::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)))); flush::int \<leftarrow> ct_tally' 0 lc; df_rs_roll 1; modify (lookahead_''_update (\<lambda>a::32 word. a - 1)); modify (strstart_''_update (\<lambda>a::32 word. a + 1)); return (flush, match_length) })"

definition df_tail :: "int \<Rightarrow> 32 word \<Rightarrow> (int \<times> 32 word, lifted_globals) res_monad" where
  "df_tail flush match_length = do { unless (flush = 0) (do { guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> long_val_u32 (strstart_'' s) - sint (block_start_'' s)); guard (\<lambda>s::lifted_globals. long_val_u32 (strstart_'' s) - sint (block_start_'' s) \<le> long_max); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < flush); guard (\<lambda>s::lifted_globals. flush \<le> INT_MAX + 1); buf::int \<leftarrow> gets (\<lambda>s::lifted_globals. if 0 \<le>s block_start_'' s then sint (block_start_'' s) else sint (- 1 :: addr_bitsize signed word)); stored_len::ulg \<leftarrow> gets (\<lambda>s::lifted_globals. ulg_of_u32 (strstart_'' s) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' s)); r::int \<leftarrow> flush_block' buf stored_len (flush - 1) 0; modify (\<lambda>s::lifted_globals. s\<lparr>block_start_'' := UCAST(32 \<rightarrow> addr_bitsize signed) (strstart_'' s)\<rparr>) }); whileLoop (\<lambda>(_::unit) s::lifted_globals. lookahead_'' s < (0x106::32 word) \<and> eofile_'' s = 0) (\<lambda>_. fill_window') (); return (flush, match_length) }"

definition df_final :: "int \<Rightarrow> (int, lifted_globals) res_monad" where
  "df_final flush = do { guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> long_val_u32 (strstart_'' s) - sint (block_start_'' s)); guard (\<lambda>s::lifted_globals. long_val_u32 (strstart_'' s) - sint (block_start_'' s) \<le> long_max); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < flush); guard (\<lambda>s::lifted_globals. flush \<le> INT_MAX + 1); buf::int \<leftarrow> gets (\<lambda>s::lifted_globals. if 0 \<le>s block_start_'' s then sint (block_start_'' s) else sint (- 1 :: addr_bitsize signed word)); stored_len::ulg \<leftarrow> gets (\<lambda>s::lifted_globals. ulg_of_u32 (strstart_'' s) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' s)); flush_block' buf stored_len (flush - 1) 1 }"

lemma ws_106: "window_size - (0x106::ulg) = 0xFEFA"
  by (simp add: window_size_def)

lemma deflate_fast'_split: "deflate_fast' = do {
  modify (prev_length_''_update (\<lambda>old::32 word. 2::32 word));
  (fl::int, ml::32 word) \<leftarrow> whileLoop (\<lambda>(fl::int, ml::32 word) s::lifted_globals. lookahead_'' s \<noteq> 0)
    (\<lambda>(fl::int, ml::32 word). do {
       hh::32 word \<leftarrow> df_ins;
       ml2::32 word \<leftarrow> df_match hh ml;
       (fl2::int, ml3::32 word) \<leftarrow> df_emit ml2;
       fl3::int \<leftarrow> df_force fl2;
       df_tail fl3 ml3
     }) (0, 0);
  df_final fl
}"
  unfolding deflate_fast'_def df_ins_def df_match_def df_emit_def df_tail_def df_final_def ws_106 df_rs_roll_def df_force_def
  by (simp only: bind_assoc return_bind)

end


section \<open>The hash function of \<open>deflate_fast\<close>\<close>

definition upd_h :: "32 word \<Rightarrow> 8 word \<Rightarrow> 32 word" where
  "upd_h h c = ((h << 5) xor UCAST(8 \<rightarrow> 32) c) && 0x7FFF"

definition hash3 :: "8 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> 32 word" where
  "hash3 a b c = upd_h (upd_h (upd_h 0 a) b) c"

lemma m7fff: "(0x7FFF :: 32 word) = mask 15"
  by (simp add: mask_def)

lemma bit_upd_h: "bit (upd_h h c) n \<longleftrightarrow> n < 15 \<and> ((5 \<le> n \<and> bit h (n - 5)) \<noteq> (n < 8 \<and> bit c n))"
  unfolding upd_h_def m7fff by (auto simp: bit_simps dest: bit_imp_le_length)

lemma upd3_indep: "upd_h (upd_h (upd_h h a) b) c = hash3 a b c"
  unfolding hash3_def by (rule bit_word_eqI) (auto simp: bit_upd_h)

lemma hash3_inj:
  assumes "hash3 a b c = hash3 a b c'"
  shows "c = c'"
proof (rule bit_word_eqI)
  fix n
  assume n: "n < LENGTH(8)"
  have "bit (hash3 a b c) n = bit (hash3 a b c') n"
    using assms by simp
  then show "bit c n = bit c' n"
    using n unfolding hash3_def by (auto simp: bit_upd_h)
qed

lemma hash3_lt: "unat (hash3 a b c) < 32768"
proof -
  have "hash3 a b c = upd_h (upd_h (upd_h 0 a) b) c"
    by (simp add: hash3_def)
  moreover have "unat (upd_h h x) < 32768" for h x
  proof -
    have "upd_h h x \<le> 0x7FFF"
      unfolding upd_h_def by (rule word_and_le1)
    then show ?thesis
      by (simp add: word_le_nat_alt)
  qed
  ultimately show ?thesis
    by simp
qed

lemma upd_h_ucast: "upd_h 0 a = UCAST(8 \<rightarrow> 32) a"
  by (rule bit_word_eqI) (auto simp: bit_upd_h bit_simps dest: bit_imp_le_length)

context zip_pre
begin

section \<open>The hash chains\<close>

definition hsh :: "lifted_globals \<Rightarrow> nat \<Rightarrow> 32 word" where
  "hsh s x = hash3 (wb s x) (wb s (x + 1)) (wb s (x + 2))"

definition pv :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat" where
  "pv s i = unat (heap_w16 s (prev_'' s +\<^sub>p int i))"

definition owner :: "nat set \<Rightarrow> nat \<Rightarrow> bool" where
  "owner I x \<longleftrightarrow> (\<forall>z \<in> I. x < z \<longrightarrow> z mod 32768 \<noteq> x mod 32768)"

definition ins_ok :: "lifted_globals \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "ins_ok s I S E \<longleftrightarrow> I \<subseteq> {..<S} \<and>
    (\<forall>h < 32768. pv s (32768 + h) \<noteq> 0 \<longrightarrow> pv s (32768 + h) \<in> I \<and> unat (hsh s (pv s (32768 + h))) = h) \<and>
    (\<forall>x \<in> I. owner I x \<longrightarrow> pv s (x mod 32768) \<noteq> 0 \<longrightarrow>
       pv s (x mod 32768) \<in> I \<and> pv s (x mod 32768) < x \<and> hsh s (pv s (x mod 32768)) = hsh s x) \<and>
    (\<forall>x \<in> I. x + 3 \<le> E)"

lemma hsh_eq:
  assumes "\<forall>i < E. wb t i = wb s i" "x + 3 \<le> E"
  shows "hsh t x = hsh s x"
  using assms unfolding hsh_def by simp

lemma ins_ok_window:
  assumes ok: "ins_ok s I S E" and w: "\<forall>i < E. wb t i = wb s i" and p: "\<forall>i < 65536. pv t i = pv s i"
  shows "ins_ok t I S E"
proof -
  have h: "\<forall>x \<in> I. hsh t x = hsh s x"
    using ok hsh_eq[OF w] unfolding ins_ok_def by blast
  have pp: "pv t (32768 + h) = pv s (32768 + h)" if "h < 32768" for h
    using p that by simp
  have pq: "pv t (x mod 32768) = pv s (x mod 32768)" for x
    using p by simp
  show ?thesis
    using ok h unfolding ins_ok_def pp pq by (timed 30 \<open>auto simp: pp\<close>)
qed

lemma ins_ok_insert:
  fixes s t :: lifted_globals and S :: nat
  assumes ok: "ins_ok s I S E" and S3: "S + 3 \<le> E" and S16: "S < 65536"
    and w: "\<forall>i < E. wb t i = wb s i"
    and H: "H = hsh s S"
    and pvt: "\<forall>i < 65536. pv t i = (if i = 32768 + unat H then S else if i = S mod 32768 then pv s (32768 + unat H) else pv s i)"
  shows "ins_ok t (insert S I) (S + 1) E"
proof -
  have Hl: "unat H < 32768"
    unfolding H hsh_def by (rule hash3_lt)
  have ht: "\<forall>x \<in> insert S I. hsh t x = hsh s x"
    using ok S3 hsh_eq[OF w] unfolding ins_ok_def by blast
  have IS: "I \<subseteq> {..<S}" and J1: "\<forall>h < 32768. pv s (32768 + h) \<noteq> 0 \<longrightarrow> pv s (32768 + h) \<in> I \<and> unat (hsh s (pv s (32768 + h))) = h"
    and J2: "\<forall>x \<in> I. owner I x \<longrightarrow> pv s (x mod 32768) \<noteq> 0 \<longrightarrow>
       pv s (x mod 32768) \<in> I \<and> pv s (x mod 32768) < x \<and> hsh s (pv s (x mod 32768)) = hsh s x"
    and J3: "\<forall>x \<in> I. x + 3 \<le> E"
    using ok unfolding ins_ok_def by blast+
  have hh: "pv s (32768 + unat H) \<noteq> 0 \<longrightarrow> pv s (32768 + unat H) \<in> I \<and> hsh s (pv s (32768 + unat H)) = H"
    using J1 Hl by (metis word_unat.Rep_inverse)
  have j1: "\<forall>h < 32768. pv t (32768 + h) \<noteq> 0 \<longrightarrow> pv t (32768 + h) \<in> insert S I \<and> unat (hsh t (pv t (32768 + h))) = h"
  proof (intro allI impI)
    fix h :: nat
    assume h: "h < 32768" and nz: "pv t (32768 + h) \<noteq> 0"
    show "pv t (32768 + h) \<in> insert S I \<and> unat (hsh t (pv t (32768 + h))) = h"
    proof (cases "h = unat H")
      case True
      have pS: "pv t (32768 + unat H) = S"
        using pvt[rule_format, of "32768 + unat H"] Hl by simp
      then show ?thesis
        using ht H True by simp
    next
      case False
      have sm: "32768 + h \<noteq> S mod 32768"
      proof -
        have "S mod 32768 < 32768"
          by simp
        then show ?thesis
          by arith
      qed
      have e: "pv t (32768 + h) = pv s (32768 + h)"
        using pvt[rule_format, of "32768 + h"] h False sm by simp
      then have "pv s (32768 + h) \<in> I \<and> unat (hsh s (pv s (32768 + h))) = h"
        using J1 h nz by simp
      then show ?thesis
        using e ht by simp
    qed
  qed
  have j2: "\<forall>x \<in> insert S I. owner (insert S I) x \<longrightarrow> pv t (x mod 32768) \<noteq> 0 \<longrightarrow>
       pv t (x mod 32768) \<in> insert S I \<and> pv t (x mod 32768) < x \<and> hsh t (pv t (x mod 32768)) = hsh t x"
  proof (intro ballI impI)
    fix x
    assume x: "x \<in> insert S I" and ow: "owner (insert S I) x" and nz: "pv t (x mod 32768) \<noteq> 0"
    show "pv t (x mod 32768) \<in> insert S I \<and> pv t (x mod 32768) < x \<and> hsh t (pv t (x mod 32768)) = hsh t x"
    proof (cases "x = S")
      case True
      have sm: "S mod 32768 \<noteq> 32768 + unat H"
      proof -
        have "S mod 32768 < 32768"
          by simp
        then show ?thesis
          by arith
      qed
      have e: "pv t (x mod 32768) = pv s (32768 + unat H)"
        using pvt[rule_format, of "x mod 32768"] True sm by simp
      then have "pv s (32768 + unat H) \<in> I \<and> hsh s (pv s (32768 + unat H)) = H"
        using hh nz by simp
      then show ?thesis
        using e ht IS H True by auto
    next
      case False
      then have xI: "x \<in> I" and xS: "x < S"
        using x IS by auto
      have "S mod 32768 \<noteq> x mod 32768"
        using ow xS unfolding owner_def by simp
      moreover have "x mod 32768 \<noteq> 32768 + unat H"
      proof -
        have "x mod 32768 < 32768"
          by simp
        then show ?thesis
          by arith
      qed
      ultimately have e: "pv t (x mod 32768) = pv s (x mod 32768)"
        using pvt[rule_format, of "x mod 32768"] by simp
      have ow': "owner I x"
        using ow unfolding owner_def by simp
      have "pv s (x mod 32768) \<in> I \<and> pv s (x mod 32768) < x \<and> hsh s (pv s (x mod 32768)) = hsh s x"
        using J2 xI ow' nz e by simp
      then show ?thesis
        using e ht xI by auto
    qed
  qed
  show ?thesis
    unfolding ins_ok_def using IS j1 j2 J3 S3 by auto
qed


section \<open>Frames for the LZ77 state\<close>

definition in_win :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> bool" where
  "in_win y p \<longleftrightarrow> (\<exists>j < 65536. p = window_'' y +\<^sub>p int j)"

definition in_prev :: "lifted_globals \<Rightarrow> 16 word ptr \<Rightarrow> bool" where
  "in_prev y p \<longleftrightarrow> (\<exists>j < 65536. p = prev_'' y +\<^sub>p int j)"

definition lzx_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "lzx_erase y = (fr_erase y)\<lparr>heap_w8 := (\<lambda>p. if in_win y p then 0 else heap_w8 y p),
     heap_w16 := (\<lambda>p. if in_prev y p then 0 else heap_w16 y p),
     strstart_'' := 0, block_start_'' := 0, match_start_'' := 0, ins_h_'' := 0\<rparr>"

text \<open>Unlike \<^const>\<open>lzx_erase\<close>, \<open>lz_erase\<close> keeps the CRC and \<open>bytes_in\<close>: only \<open>fill_window\<close> changes them.\<close>

definition lz_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "lz_erase y = (lzx_erase y)\<lparr>crc_'' := crc_'' y, bytes_in_'' := bytes_in_'' y\<rparr>"

lemma lz_lzx_iff:
  "lz_erase t = lz_erase s \<longleftrightarrow> lzx_erase t = lzx_erase s \<and> crc_'' t = crc_'' s \<and> bytes_in_'' t = bytes_in_'' s"
proof
  have x: "lzx_erase y = (lz_erase y)\<lparr>crc_'' := 0, bytes_in_'' := 0\<rparr>" for y
    by (simp add: lz_erase_def lzx_erase_def fr_erase_def)
  assume e: "lz_erase t = lz_erase s"
  have c: "crc_'' t = crc_'' s" "bytes_in_'' t = bytes_in_'' s"
    using arg_cong[OF e, of crc_''] arg_cong[OF e, of bytes_in_''] by (simp_all add: lz_erase_def)
  have "lzx_erase t = lzx_erase s"
    by (subst (1 2) x) (simp only: e)
  then show "lzx_erase t = lzx_erase s \<and> crc_'' t = crc_'' s \<and> bytes_in_'' t = bytes_in_'' s"
    using c by simp
next
  assume "lzx_erase t = lzx_erase s \<and> crc_'' t = crc_'' s \<and> bytes_in_'' t = bytes_in_'' s"
  then show "lz_erase t = lz_erase s"
    unfolding lz_erase_def by simp
qed

lemma lz_lzx: "lz_erase t = lz_erase s \<Longrightarrow> lzx_erase t = lzx_erase s"
  by (simp add: lz_lzx_iff)

lemma lz_erase_crc: "lz_erase t = lz_erase s \<Longrightarrow> crc_'' t = crc_'' s \<and> bytes_in_'' t = bytes_in_'' s"
  by (simp add: lz_lzx_iff)

text \<open>Memory layout of the compressor: the buffers are valid and pairwise disjoint.\<close>

definition mem_inv :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "mem_inv inp s \<longleftrightarrow> (\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)) \<and>
     (\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)) \<and>
     bytes_at s (src_'' s) inp \<and> unat (src_len_'' s) = length inp \<and>
     (\<forall>j < 65536. \<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int j)) \<and>
     (\<forall>j < 65536. \<not> in_buf (outbuf_'' s) 32768 (window_'' s +\<^sub>p int j) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j) \<and>
        \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j)) \<and>
     (\<forall>k < length inp. \<not> in_buf (outbuf_'' s) 32768 (src_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (src_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (inbuf_'' s) 32768 (src_'' s +\<^sub>p int k)) \<and>
     (\<forall>j < 65536. \<forall>k < 32768. prev_'' s +\<^sub>p int j \<noteq> d_buf_'' s +\<^sub>p int k) \<and>
     omem_ok s \<and> buf_mem s \<and> length inp < 2 ^ 59"


lemma lzx_erase_sel:
  assumes "lzx_erase t = lzx_erase s"
  shows "window_'' t = window_'' s" "prev_'' t = prev_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s"
    "dst_cap_'' t = dst_cap_'' s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "trees_'' t = trees_'' s" "descs_'' t = descs_'' s"
    "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s" "base_length_'' t = base_length_'' s"
    "base_dist_'' t = base_dist_'' s" "last_lit_'' t = last_lit_'' s" "last_dist_'' t = last_dist_'' s"
    "last_flags_'' t = last_flags_'' s" "flags_'' t = flags_'' s" "flag_bit_'' t = flag_bit_'' s"
    "flag_buf_'' t = flag_buf_'' s" "prev_length_'' t = prev_length_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "\<And>p. \<not> in_win s p \<Longrightarrow> heap_w8 t p = heap_w8 s p" "\<And>p. \<not> in_prev s p \<Longrightarrow> heap_w16 t p = heap_w16 s p"
    "heap_w32 t = heap_w32 s" "IS_VALID(32 word) t = IS_VALID(32 word) s"
proof -
  show "heap_w32 t = heap_w32 s"
    using arg_cong[OF assms, of heap_w32] by (simp add: lzx_erase_def fr_erase_def)
  show "IS_VALID(32 word) t = IS_VALID(32 word) s"
    using arg_cong[OF assms, of "\<lambda>y. IS_VALID(32 word) y"] by (simp add: lzx_erase_def fr_erase_def)
  let ?f = "\<lambda>y. (window_'' y, prev_'' y, src_'' y, src_len_'' y, inbuf_'' y, d_buf_'' y, outbuf_'' y, dst_'' y, dst_cap_'' y,
     outcnt_'' y, gz_dst_len_'' y, gz_dst_overflow_'' y, bi_buf_'' y, bi_valid_'' y, compressed_len_'' y, trees_'' y,
     descs_'' y, length_code_'' y, dist_code_'' y, base_length_'' y, base_dist_'' y, last_lit_'' y, last_dist_'' y,
     last_flags_'' y, flags_'' y, flag_bit_'' y, flag_buf_'' y, prev_length_'' y)"
  have "?f (lzx_erase t) = ?f (lzx_erase s)"
    using assms by simp
  then have q: "?f t = ?f s"
    by (simp add: lzx_erase_def fr_erase_def)
  then show "window_'' t = window_'' s" "prev_'' t = prev_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s"
    "dst_cap_'' t = dst_cap_'' s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "compressed_len_'' t = compressed_len_'' s" "trees_'' t = trees_'' s" "descs_'' t = descs_'' s"
    "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s" "base_length_'' t = base_length_'' s"
    "base_dist_'' t = base_dist_'' s" "last_lit_'' t = last_lit_'' s" "last_dist_'' t = last_dist_'' s"
    "last_flags_'' t = last_flags_'' s" "flags_'' t = flags_'' s" "flag_bit_'' t = flag_bit_'' s"
    "flag_buf_'' t = flag_buf_'' s" "prev_length_'' t = prev_length_'' s"
    by simp_all
  have v: "(\<lambda>p. IS_VALID(8 word) (lzx_erase t) p) = (\<lambda>p. IS_VALID(8 word) (lzx_erase s) p)"
    "(\<lambda>p. IS_VALID(16 word) (lzx_erase t) p) = (\<lambda>p. IS_VALID(16 word) (lzx_erase s) p)"
    using assms by simp_all
  then show "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    by (simp_all add: lzx_erase_def fr_erase_def fun_eq_iff)
  have h: "heap_w8 (lzx_erase t) = heap_w8 (lzx_erase s)" "heap_w16 (lzx_erase t) = heap_w16 (lzx_erase s)"
    using assms by simp_all
  have iw: "in_win t = in_win s" "in_prev t = in_prev s"
    using q by (simp_all add: in_win_def in_prev_def fun_eq_iff)
  show "\<And>p. \<not> in_win s p \<Longrightarrow> heap_w8 t p = heap_w8 s p"
    using h(1) iw(1) by (simp add: lzx_erase_def fr_erase_def fun_eq_iff) metis
  show "\<And>p. \<not> in_prev s p \<Longrightarrow> heap_w16 t p = heap_w16 s p"
    using h(2) iw(2) by (simp add: lzx_erase_def fr_erase_def fun_eq_iff) metis
qed

lemmas lz_erase_sel = lzx_erase_sel[OF lz_lzx]


lemma tok_local:
  assumes q: "flag_buf_'' t = flag_buf_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s"
    and h8: "\<forall>k < 32768. heap_w8 t (inbuf_'' s +\<^sub>p int k) = heap_w8 s (inbuf_'' s +\<^sub>p int k)"
    and h16: "\<forall>k < 32768. heap_w16 t (d_buf_'' s +\<^sub>p int k) = heap_w16 s (d_buf_'' s +\<^sub>p int k)"
    and k: "k < 32768"
  shows "tok t k = tok s k" "fbit t k = fbit s k" "mc t k = mc s k"
proof -
  have fb: "fbit t = fbit s"
    by (rule ext) (simp add: fbit_def q)
  have m: "mc t = mc s"
    by (rule ext) (simp add: mc_def fb)
  have mk: "mc s k \<le> k"
    unfolding mc_def using length_filter_le[of _ "[0..<k]"] by simp
  show "tok t k = tok s k"
    unfolding tok_def fb m q using h8 h16 k mk by simp
  show "fbit t k = fbit s k" "mc t k = mc s k"
    using fb m by simp_all
qed

lemma blk_st_local:
  assumes b: "blk_st s"
    and q: "flag_buf_'' t = flag_buf_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s"
      "last_lit_'' t = last_lit_'' s" "last_dist_'' t = last_dist_'' s" "last_flags_'' t = last_flags_'' s"
      "flags_'' t = flags_'' s" "flag_bit_'' t = flag_bit_'' s" "trees_'' t = trees_'' s" "descs_'' t = descs_'' s"
      "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s" "base_length_'' t = base_length_'' s"
      "base_dist_'' t = base_dist_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
      "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    and h8: "\<forall>k < 32768. heap_w8 t (inbuf_'' s +\<^sub>p int k) = heap_w8 s (inbuf_'' s +\<^sub>p int k)"
    and h16: "\<forall>k < 32768. heap_w16 t (d_buf_'' s +\<^sub>p int k) = heap_w16 s (d_buf_'' s +\<^sub>p int k)"
    and w32: "heap_w32 t = heap_w32 s" "IS_VALID(32 word) t = IS_VALID(32 word) s"
    and ol: "opt_len_'' t = opt_len_'' s" "static_len_'' t = static_len_'' s"
  shows "blk_st t" "cur_toks t = cur_toks s"
proof -
  have n: "unat (last_lit_'' s) \<le> 32767"
    using b unfolding blk_st_def by simp
  have fq: "flag_buf_'' (fl_st t) = flag_buf_'' (fl_st s)"
    by (simp add: fl_st_def q)
  have fsel: "inbuf_'' (fl_st t) = inbuf_'' (fl_st s)" "d_buf_'' (fl_st t) = d_buf_'' (fl_st s)"
    "inbuf_'' (fl_st s) = inbuf_'' s" "d_buf_'' (fl_st s) = d_buf_'' s"
    "heap_w8 (fl_st t) = heap_w8 t" "heap_w8 (fl_st s) = heap_w8 s"
    "heap_w16 (fl_st t) = heap_w16 t" "heap_w16 (fl_st s) = heap_w16 s"
    by (simp_all add: fl_st_def q)
  note TL = tok_local[of "fl_st t" "fl_st s", OF fq fsel(1,2)]
  have tk: "\<forall>k < 32768. tok (fl_st t) k = tok (fl_st s) k \<and> fbit (fl_st t) k = fbit (fl_st s) k \<and> mc (fl_st t) k = mc (fl_st s) k"
    using TL h8 h16 unfolding fsel by simp
  show ct: "cur_toks t = cur_toks s"
    unfolding cur_toks_def buf_toks_def q using tk n by simp
  have mk: "mc X k \<le> k" for X k
    unfolding mc_def using length_filter_le[of _ "[0..<k]"] by simp
  have tms: "tok_mem (fl_st s)"
    using b unfolding blk_st_def by simp
  have tm: "tok_mem (fl_st t)"
  proof -
    have a1: "unat (last_lit_'' (fl_st t)) \<le> 32768"
      using n by (simp add: fl_st_def q)
    have a2: "\<forall>k < unat (last_lit_'' (fl_st t)). IS_VALID(8 word) (fl_st t) (inbuf_'' (fl_st t) +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' (fl_st t)) 32768 (inbuf_'' (fl_st t) +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' (fl_st t)) (unat (dst_cap_'' (fl_st t))) (inbuf_'' (fl_st t) +\<^sub>p int k)"
      using tms unfolding tok_mem_def by (simp add: fl_st_def q)
    have a3: "\<forall>k < unat (last_lit_'' (fl_st t)). fbit (fl_st t) k \<longrightarrow>
        IS_VALID(16 word) (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k)) \<and>
        unat (heap_w16 (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k))) < 32768"
    proof (intro allI impI)
      fix k
      assume k: "k < unat (last_lit_'' (fl_st t))" and f: "fbit (fl_st t) k"
      have k1: "k < unat (last_lit_'' s)" "k < 32768"
        using k n by (simp_all add: fl_st_def q)
      have e: "tok (fl_st t) k = tok (fl_st s) k \<and> fbit (fl_st t) k = fbit (fl_st s) k \<and> mc (fl_st t) k = mc (fl_st s) k"
        using tk k1(2) by blast
      have mk2: "mc (fl_st s) k < 32768"
        using mk[of "fl_st s" k] k1(2) by simp
      have hh: "heap_w16 t (d_buf_'' s +\<^sub>p int (mc (fl_st s) k)) = heap_w16 s (d_buf_'' s +\<^sub>p int (mc (fl_st s) k))"
        using h16 mk2 by blast
      have "IS_VALID(16 word) (fl_st s) (d_buf_'' (fl_st s) +\<^sub>p int (mc (fl_st s) k)) \<and>
          unat (heap_w16 (fl_st s) (d_buf_'' (fl_st s) +\<^sub>p int (mc (fl_st s) k))) < 32768"
        using tms k1(1) f e unfolding tok_mem_def by (simp add: fl_st_def)
      then show "IS_VALID(16 word) (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k)) \<and>
          unat (heap_w16 (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k))) < 32768"
        using e hh by (simp add: fl_st_def q)
    qed
    show ?thesis
      unfolding tok_mem_def using a1 a2 a3 by blast
  qed
  have fo: "freq_ok t = freq_ok s"
    unfolding freq_ok_def ct q ..
  have bm: "buf_mem t = buf_mem s"
    unfolding buf_mem_def q ..
  have tb: "tables_ok t = tables_ok s" "static_ok t = static_ok s" "descs_ok t = descs_ok s"
    unfolding tables_ok_def static_ok_def descs_ok_def q by simp_all
  have ld: "mc (fl_st t) (unat (last_lit_'' s)) = mc (fl_st s) (unat (last_lit_'' s))"
    unfolding mc_def using tk n by (intro arg_cong[where f = length] filter_cong) auto
  have et: "etabs_ok t = etabs_ok s"
    by (rule etabs_ok_cong[OF w32])
  show "blk_st t"
    using b tm unfolding blk_st_def q fo bm tb ld et ol by simp
qed


lemma bw_ok_local:
  assumes bw: "bw_ok B s"
    and q: "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s" "outcnt_'' t = outcnt_'' s"
      "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
      "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    and h1: "\<forall>j < 32768. heap_w8 t (outbuf_'' s +\<^sub>p int j) = heap_w8 s (outbuf_'' s +\<^sub>p int j)"
    and h2: "\<forall>j < unat (dst_cap_'' s). heap_w8 t (dst_'' s +\<^sub>p int j) = heap_w8 s (dst_'' s +\<^sub>p int j)"
  shows "bw_ok B t"
proof -
  obtain ob0 where ob: "ob_ok (pre @ ob0) s" and B: "B = bytes_bits ob0 @ pend s"
    and r: "0 \<le> sint (bi_valid_'' s)" "sint (bi_valid_'' s) \<le> 16" "\<forall>n. nat (sint (bi_valid_'' s)) \<le> n \<longrightarrow> \<not> bit (bi_buf_'' s) n"
    using bw unfolding bw_ok_def by blast
  define ob where "ob = pre @ ob0"
  have o1: "unat (outcnt_'' s) \<le> 32768" "unat (outcnt_'' s) \<le> length ob" "unat (gz_dst_len_'' s) \<le> unat (dst_cap_'' s)"
    "\<forall>j < unat (outcnt_'' s). heap_w8 s (outbuf_'' s +\<^sub>p int j) = ob ! (length ob - unat (outcnt_'' s) + j)"
    "gz_dst_overflow_'' s = 0 \<longrightarrow> unat (gz_dst_len_'' s) = length ob - unat (outcnt_'' s) \<and>
        (\<forall>j < length ob - unat (outcnt_'' s). heap_w8 s (dst_'' s +\<^sub>p int j) = ob ! j)"
    "unat (outcnt_'' s) < 32768"
    "gz_dst_overflow_'' s \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < length ob - unat (outcnt_'' s)"
    using ob unfolding ob_ok_def obr_def ob_def[symmetric] by simp_all
  have obt: "ob_ok ob t"
    unfolding ob_ok_def obr_def q using o1 h1 h2 by (timed 60 \<open>auto\<close>)
  have pe: "pend t = pend s"
    unfolding pend_def q ..
  have ex: "\<exists>ob'. ob_ok (pre @ ob') t \<and> B = bytes_bits ob' @ pend t"
    using obt B unfolding pe ob_def by blast
  show ?thesis
    unfolding bw_ok_def q using ex r by simp
qed

lemma lzx_frame:
  assumes e: "lzx_erase t = lzx_erase s" and m: "mem_inv inp s"
  shows "mem_inv inp t" "blk_st s \<Longrightarrow> blk_st t" "blk_st s \<Longrightarrow> cur_toks t = cur_toks s"
    "bw_ok B s \<Longrightarrow> bw_ok B t" "compressed_len_'' t = compressed_len_'' s"
    "prev_length_'' t = prev_length_'' s"
proof -
  note sel = lzx_erase_sel[OF e]
  have mi: "\<forall>j < 65536. \<not> in_buf (src_'' s) (length inp) (window_'' s +\<^sub>p int j)"
    "\<forall>j < 65536. \<not> in_buf (outbuf_'' s) 32768 (window_'' s +\<^sub>p int j) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j) \<and>
        \<not> in_buf (inbuf_'' s) 32768 (window_'' s +\<^sub>p int j)"
    "\<forall>j < 65536. \<forall>k < 32768. prev_'' s +\<^sub>p int j \<noteq> d_buf_'' s +\<^sub>p int k"
    "bytes_at s (src_'' s) inp"
    using m unfolding mem_inv_def by blast+
  have nw: "\<not> in_win s (b +\<^sub>p int k)" if "\<forall>j < 65536. \<not> in_buf b n (window_'' s +\<^sub>p int j)" "k < n" for b n k
    using that unfolding in_win_def in_buf_def by fastforce
  have h_in: "\<forall>k < 32768. heap_w8 t (inbuf_'' s +\<^sub>p int k) = heap_w8 s (inbuf_'' s +\<^sub>p int k)"
    using sel(31) nw[of "inbuf_'' s" 32768] mi(2) by blast
  have h_out: "\<forall>j < 32768. heap_w8 t (outbuf_'' s +\<^sub>p int j) = heap_w8 s (outbuf_'' s +\<^sub>p int j)"
    using sel(31) nw[of "outbuf_'' s" 32768] mi(2) by blast
  have h_dst: "\<forall>j < unat (dst_cap_'' s). heap_w8 t (dst_'' s +\<^sub>p int j) = heap_w8 s (dst_'' s +\<^sub>p int j)"
    using sel(31) nw[of "dst_'' s" "unat (dst_cap_'' s)"] mi(2) by blast
  have h_src: "\<forall>k < length inp. heap_w8 t (src_'' s +\<^sub>p int k) = heap_w8 s (src_'' s +\<^sub>p int k)"
    using sel(31) nw[of "src_'' s" "length inp"] mi(1) by blast
  have h_d: "\<forall>k < 32768. heap_w16 t (d_buf_'' s +\<^sub>p int k) = heap_w16 s (d_buf_'' s +\<^sub>p int k)"
  proof (intro allI impI)
    fix k :: nat
    assume "k < 32768"
    then have "\<not> in_prev s (d_buf_'' s +\<^sub>p int k)"
      using mi(3) unfolding in_prev_def by fastforce
    then show "heap_w16 t (d_buf_'' s +\<^sub>p int k) = heap_w16 s (d_buf_'' s +\<^sub>p int k)"
      by (rule sel(32))
  qed
  have ol0: "opt_len_'' t = opt_len_'' s" "static_len_'' t = static_len_'' s"
    using arg_cong[OF e, of opt_len_''] arg_cong[OF e, of static_len_''] by (simp_all add: lzx_erase_def fr_erase_def)
  show "blk_st s \<Longrightarrow> blk_st t" "blk_st s \<Longrightarrow> cur_toks t = cur_toks s"
    using blk_st_local[of s t, OF _ sel(27,5,6,22,23,24,25,26,16,17,18,19,20,21,7,8,9,29,30) h_in h_d sel(33,34) ol0] by simp_all
  show "bw_ok B s \<Longrightarrow> bw_ok B t"
    using bw_ok_local[OF _ sel(7,8,9,10,11,12,13,14) h_out h_dst] by simp
  show "compressed_len_'' t = compressed_len_'' s" "prev_length_'' t = prev_length_'' s"
    using sel by simp_all
  show "mem_inv inp t"
  proof -
    have "bytes_at t (src_'' t) inp"
      using mi(4) h_src sel(3,29) unfolding bytes_at_def by simp
    moreover have "omem_ok t = omem_ok s"
      unfolding omem_ok_def valid_buf_def sel ..
    moreover have "buf_mem t = buf_mem s"
      unfolding buf_mem_def sel ..
    ultimately show ?thesis
      using m unfolding mem_inv_def sel by simp
  qed
qed

lemmas lz_frame = lzx_frame[OF lz_lzx]


section \<open>The invariant of \<open>deflate_fast\<close>\<close>

definition epad :: "lifted_globals \<Rightarrow> nat" where
  "epad s = unat (strstart_'' s) + unat (lookahead_'' s) + (if eofile_'' s \<noteq> 0 then 2 else 0)"

definition win_inv :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "win_inv inp off s \<longleftrightarrow> unat (strstart_'' s) + unat (lookahead_'' s) \<le> 65536 \<and>
    unat (src_pos_'' s) = off + unat (strstart_'' s) + unat (lookahead_'' s) \<and> unat (src_pos_'' s) \<le> length inp \<and>
    (\<forall>i < unat (strstart_'' s) + unat (lookahead_'' s). wb s i = inp ! (off + i)) \<and>
    (eofile_'' s = 0 \<or> (eofile_'' s = 1 \<and> unat (src_pos_'' s) = length inp \<and>
       unat (strstart_'' s) + unat (lookahead_'' s) + 2 \<le> 65536)) \<and> rd_ok inp s"

definition hash_inv :: "nat set \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "hash_inv I s \<longleftrightarrow> ins_ok s I (unat (strstart_'' s)) (epad s) \<and>
    (unat (strstart_'' s) + 2 \<le> epad s \<longrightarrow>
       (\<exists>h. ins_h_'' s = upd_h (upd_h h (wb s (unat (strstart_'' s)))) (wb s (unat (strstart_'' s) + 1))))"

fun nfb :: "nat \<Rightarrow> blk list \<Rightarrow> bool list" where
  "nfb i [] = []"
| "nfb i (b # bs) = blk_bits i 0 b @ nfb (i + length (blk_bits i 0 b)) bs"

text \<open>
  The number of blocks: with \<open>--no-rsyncable\<close> every block but the last holds at least 4096 tokens;
  with \<open>--rsyncable\<close> a block (plus an empty padding block) can end after every input byte, and the
  input must be below \<open>2^54\<close> bytes so that \<open>compressed_len\<close> cannot overflow.
\<close>

definition nblk_ok :: "'a::zero \<Rightarrow> nat \<Rightarrow> blk list \<Rightarrow> nat \<Rightarrow> bool" where
  "nblk_ok r n bl P \<longleftrightarrow> (if r = 0 then 4096 * length bl \<le> P else length bl \<le> 2 * P \<and> n < 2 ^ 54)"

lemma nblk_ok_cong: "rsync_'' t = rsync_'' s \<Longrightarrow> nblk_ok (rsync_'' t) = nblk_ok (rsync_'' s)"
  by simp

definition tok_invp :: "nat \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> blk list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "tok_invp p inp off bl s \<longleftrightarrow> blk_st s \<and> p \<le> 1 \<and> p \<le> unat (strstart_'' s) \<and>
    sint (block_start_'' s) \<le> int (unat (strstart_'' s)) - int p \<and> 0 \<le> int off + sint (block_start_'' s) \<and>
    int (length (cur_toks s)) \<le> int (unat (strstart_'' s)) - int p - sint (block_start_'' s) \<and>
    int (unat (strstart_'' s)) - int p - sint (block_start_'' s) \<le> 258 * int (length (cur_toks s)) \<and>
    lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' s))) inp) \<and>
    lz_decode (cur_toks s) (take (nat (int off + sint (block_start_'' s))) inp) = Some (take (off + unat (strstart_'' s) - p) inp) \<and>
    (\<forall>b \<in> set bl. blk_ok b) \<and> nblk_ok (rsync_'' s) (length inp) bl (nat (int off + sint (block_start_'' s)))"

abbreviation "tok_inv \<equiv> tok_invp 0"

lemma tok_inv_def:
  "tok_inv inp off bl s \<longleftrightarrow> blk_st s \<and>
    sint (block_start_'' s) \<le> int (unat (strstart_'' s)) \<and> 0 \<le> int off + sint (block_start_'' s) \<and>
    int (length (cur_toks s)) \<le> int (unat (strstart_'' s)) - sint (block_start_'' s) \<and>
    int (unat (strstart_'' s)) - sint (block_start_'' s) \<le> 258 * int (length (cur_toks s)) \<and>
    lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' s))) inp) \<and>
    lz_decode (cur_toks s) (take (nat (int off + sint (block_start_'' s))) inp) = Some (take (off + unat (strstart_'' s)) inp) \<and>
    (\<forall>b \<in> set bl. blk_ok b) \<and> nblk_ok (rsync_'' s) (length inp) bl (nat (int off + sint (block_start_'' s)))"
  by (simp add: tok_invp_def)

definition out_inv :: "blk list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "out_inv bl s \<longleftrightarrow> bw_ok (nfb 0 bl) s \<and> 0 \<le> sint (compressed_len_'' s) \<and> sint (compressed_len_'' s) \<le>
     14 * int (toks_len (concat (map blk_toks bl))) + 128 * int (length bl)"

definition dfi :: "byte list \<Rightarrow> nat \<Rightarrow> blk list \<Rightarrow> nat set \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dfi inp off bl I s \<longleftrightarrow> mem_inv inp s \<and> win_inv inp off s \<and> hash_inv I s \<and> tok_inv inp off bl s \<and> out_inv bl s"

lemma ins_ok_mono: "ins_ok s I S E \<Longrightarrow> E \<le> E' \<Longrightarrow> ins_ok s I S E'"
  unfolding ins_ok_def by (timed 30 \<open>fastforce\<close>)

lemma ins_ok_slide:
  assumes ok: "ins_ok s I S E" and E: "E \<le> 65536" and S: "32768 \<le> S"
    and w: "\<forall>i < E - 32768. wb t i = wb s (i + 32768)"
    and p: "\<forall>i < 65536. pv t i = (if 32768 \<le> pv s i then pv s i - 32768 else 0)"
  shows "ins_ok t ((\<lambda>x. x - 32768) ` {x \<in> I. 32768 < x}) (S - 32768) (E - 32768)"
proof -
  define I' where "I' = (\<lambda>x. x - 32768) ` {x \<in> I. 32768 < x}"
  have IS: "I \<subseteq> {..<S}" and J1: "\<forall>h < 32768. pv s (32768 + h) \<noteq> 0 \<longrightarrow> pv s (32768 + h) \<in> I \<and> unat (hsh s (pv s (32768 + h))) = h"
    and J2: "\<forall>x \<in> I. owner I x \<longrightarrow> pv s (x mod 32768) \<noteq> 0 \<longrightarrow>
       pv s (x mod 32768) \<in> I \<and> pv s (x mod 32768) < x \<and> hsh s (pv s (x mod 32768)) = hsh s x"
    and J3: "\<forall>x \<in> I. x + 3 \<le> E"
    using ok unfolding ins_ok_def by blast+
  have mem: "y \<in> I' \<longleftrightarrow> 0 < y \<and> y + 32768 \<in> I" for y
    unfolding I'_def by (timed 30 \<open>auto simp: image_iff intro: bexI[of _ "y + 32768"]\<close>)
  have ht: "hsh t y = hsh s (y + 32768)" if "y + 32768 + 3 \<le> E" for y
    using w that unfolding hsh_def by simp
  have j1: "\<forall>h < 32768. pv t (32768 + h) \<noteq> 0 \<longrightarrow> pv t (32768 + h) \<in> I' \<and> unat (hsh t (pv t (32768 + h))) = h"
  proof (intro allI impI)
    fix h :: nat
    assume h: "h < 32768" and nz: "pv t (32768 + h) \<noteq> 0"
    have e: "pv t (32768 + h) = (if 32768 \<le> pv s (32768 + h) then pv s (32768 + h) - 32768 else 0)"
      using p[rule_format, of "32768 + h"] h by simp
    then have g: "32768 < pv s (32768 + h)"
      using nz by (simp split: if_splits)
    then have a: "pv s (32768 + h) \<in> I \<and> unat (hsh s (pv s (32768 + h))) = h"
      using J1 h by simp
    then have "pv s (32768 + h) + 3 \<le> E"
      using J3 by simp
    then show "pv t (32768 + h) \<in> I' \<and> unat (hsh t (pv t (32768 + h))) = h"
      using e g a ht[of "pv s (32768 + h) - 32768"] mem by simp
  qed
  have j2: "\<forall>x \<in> I'. owner I' x \<longrightarrow> pv t (x mod 32768) \<noteq> 0 \<longrightarrow>
       pv t (x mod 32768) \<in> I' \<and> pv t (x mod 32768) < x \<and> hsh t (pv t (x mod 32768)) = hsh t x"
  proof (intro ballI impI)
    fix x
    assume x: "x \<in> I'" and ow: "owner I' x" and nz: "pv t (x mod 32768) \<noteq> 0"
    have xI: "x + 32768 \<in> I" and x0: "0 < x"
      using x mem by simp_all
    have md: "(x + 32768) mod 32768 = x mod 32768"
      by simp
    have ow2: "owner I (x + 32768)"
      unfolding owner_def
    proof (intro ballI impI)
      fix z
      assume z: "z \<in> I" "x + 32768 < z"
      then have "z - 32768 \<in> I'"
        using mem[of "z - 32768"] by simp
      moreover have "x < z - 32768"
        using z by simp
      ultimately have "(z - 32768) mod 32768 \<noteq> x mod 32768"
        using ow unfolding owner_def by blast
      moreover have "z mod 32768 = (z - 32768) mod 32768"
        using z by (simp add: le_mod_geq)
      ultimately show "z mod 32768 \<noteq> (x + 32768) mod 32768"
        unfolding md by simp
    qed
    have e: "pv t (x mod 32768) = (if 32768 \<le> pv s (x mod 32768) then pv s (x mod 32768) - 32768 else 0)"
      using p[rule_format, of "x mod 32768"] by simp
    then have g: "32768 < pv s (x mod 32768)"
      using nz by (simp split: if_splits)
    have a: "pv s (x mod 32768) \<in> I \<and> pv s (x mod 32768) < x + 32768 \<and> hsh s (pv s (x mod 32768)) = hsh s (x + 32768)"
      using J2[rule_format, OF xI ow2] g unfolding md by simp
    have "pv s (x mod 32768) + 3 \<le> E" "x + 32768 + 3 \<le> E"
      using J3[rule_format, of "pv s (x mod 32768)"] J3[rule_format, OF xI] a by simp_all
    moreover have lt: "pv s (x mod 32768) - 32768 < x"
      using a g by linarith
    ultimately show "pv t (x mod 32768) \<in> I' \<and> pv t (x mod 32768) < x \<and> hsh t (pv t (x mod 32768)) = hsh t x"
      using e g a ht[of "pv s (x mod 32768) - 32768"] ht[of x] mem by simp
  qed
  have j0: "I' \<subseteq> {..<S - 32768}"
    using IS mem by (timed 30 \<open>auto\<close>)
  have j3: "\<forall>x \<in> I'. x + 3 \<le> E - 32768"
    using J3 mem by (timed 30 \<open>fastforce\<close>)
  show ?thesis
    unfolding ins_ok_def I'_def[symmetric] using j0 j1 j2 j3 by blast
qed


definition dfi0p :: "nat \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> blk list \<Rightarrow> nat set \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dfi0p p inp off bl I s \<longleftrightarrow> mem_inv inp s \<and> win_inv inp off s \<and> ins_ok s I (unat (strstart_'' s)) (epad s) \<and>
     tok_invp p inp off bl s \<and> out_inv bl s"

abbreviation "dfi0 \<equiv> dfi0p 0"

lemma dfi0_def:
  "dfi0 inp off bl I s \<longleftrightarrow> mem_inv inp s \<and> win_inv inp off s \<and> ins_ok s I (unat (strstart_'' s)) (epad s) \<and>
     tok_inv inp off bl s \<and> out_inv bl s"
  by (simp add: dfi0p_def)

definition fmeas :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> nat" where
  "fmeas inp s = 2 * (length inp - unat (src_pos_'' s)) + (if eofile_'' s = 0 then 1 else 0)"

lemma lzx_erase_eqI:
  assumes "window_'' t = window_'' s" "prev_'' t = prev_'' s"
    "\<And>p. \<not> in_win s p \<Longrightarrow> heap_w8 t p = heap_w8 s p" "\<And>p. \<not> in_prev s p \<Longrightarrow> heap_w16 t p = heap_w16 s p"
    "(fr_erase t)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
       match_start_'' := 0, ins_h_'' := 0\<rparr> =
     (fr_erase s)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0, match_start_'' := 0, ins_h_'' := 0\<rparr>"
  shows "lzx_erase t = lzx_erase s"
proof -
  have iw: "in_win t = in_win s" "in_prev t = in_prev s"
    using assms(1,2) by (simp_all add: in_win_def in_prev_def fun_eq_iff)
  have h8: "(\<lambda>p. if in_win t p then 0 else heap_w8 t p) = (\<lambda>p. if in_win s p then 0 else heap_w8 s p)"
    using assms(3) iw by (auto simp: fun_eq_iff)
  have h16: "(\<lambda>p. if in_prev t p then 0 else heap_w16 t p) = (\<lambda>p. if in_prev s p then 0 else heap_w16 s p)"
    using assms(4) iw by (auto simp: fun_eq_iff)
  have "lzx_erase t = ((fr_erase t)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
       match_start_'' := 0, ins_h_'' := 0\<rparr>)\<lparr>heap_w8 := (\<lambda>p. if in_win s p then 0 else heap_w8 s p),
     heap_w16 := (\<lambda>p. if in_prev s p then 0 else heap_w16 s p)\<rparr>"
    unfolding lzx_erase_def h8[symmetric] h16[symmetric] by simp
  also have "\<dots> = lzx_erase s"
    unfolding assms(5) lzx_erase_def by simp
  finally show ?thesis .
qed

lemma lz_erase_eqI:
  assumes "window_'' t = window_'' s" "prev_'' t = prev_'' s"
    "\<And>p. \<not> in_win s p \<Longrightarrow> heap_w8 t p = heap_w8 s p" "\<And>p. \<not> in_prev s p \<Longrightarrow> heap_w16 t p = heap_w16 s p"
    "(fr_erase t)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
       match_start_'' := 0, ins_h_'' := 0\<rparr> =
     (fr_erase s)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0, match_start_'' := 0, ins_h_'' := 0\<rparr>"
    "crc_'' t = crc_'' s" "bytes_in_'' t = bytes_in_'' s"
  shows "lz_erase t = lz_erase s"
  unfolding lz_lzx_iff using lzx_erase_eqI[OF assms(1-5)] assms(6,7) by blast

lemma lzx_erase_fr:
  assumes "fr_erase t = fr_erase u" "window_'' t = window_'' u" "prev_'' t = prev_'' u"
    "\<And>p. \<not> in_win u p \<Longrightarrow> heap_w8 t p = heap_w8 u p" "heap_w16 t = heap_w16 u"
  shows "lzx_erase t = lzx_erase u"
proof -
  have iw: "in_win t = in_win u" "in_prev t = in_prev u"
    using assms(2,3) by (simp_all add: in_win_def in_prev_def fun_eq_iff)
  have h8: "(\<lambda>p. if in_win u p then 0 else heap_w8 t p) = (\<lambda>p. if in_win u p then 0 else heap_w8 u p)"
    using assms(4) by (auto simp: fun_eq_iff)
  show ?thesis
    unfolding lzx_erase_def assms(1) iw assms(5) h8 ..
qed

lemma sint_sub_32768:
  fixes w :: "addr_bitsize signed word"
  assumes "- 2147450880 \<le> sint w"
  shows "sint (w - 0x8000) = sint w - 32768"
proof -
  have e1: "(word_of_int (sint w - 32768) :: addr_bitsize signed word) = word_of_int (sint w) - word_of_int 32768"
    by (rule of_int_diff)
  have e2: "(word_of_int (sint w) :: addr_bitsize signed word) = w"
    by (rule word_sint.Rep_inverse)
  have "w - 0x8000 = (word_of_int (sint w - 32768) :: addr_bitsize signed word)"
    unfolding e1 e2 by simp
  moreover have "sint (word_of_int (sint w - 32768) :: addr_bitsize signed word) = sint w - 32768"
    using assms sint_lt[of w] by (intro sint_of_int_eq) simp_all
  ultimately show ?thesis
    by simp
qed

lemma slid_facts:
  assumes sl: "slid s u" and S: "65274 \<le> unat (strstart_'' s)" and m: "mem_inv inp s"
    and bs: "- 2147450880 \<le> sint (block_start_'' s)" "sint (block_start_'' s) \<le> 2147516415"
  shows "unat (strstart_'' u) = unat (strstart_'' s) - 32768" "lookahead_'' u = lookahead_'' s"
    "src_pos_'' u = src_pos_'' s" "eofile_'' u = eofile_'' s" "ins_h_'' u = ins_h_'' s"
    "sint (block_start_'' u) = sint (block_start_'' s) - 32768"
    "\<forall>i < 32768. wb u i = wb s (i + 32768)"
    "\<forall>i < 65536. pv u i = (if 32768 \<le> pv s i then pv s i - 32768 else 0)"
    "lz_erase u = lz_erase s"
proof -
  obtain h8 h16 where ueq: "u = (block_start_''_update (\<lambda>a. a - 0x8000) (rsync_chunk_end_''_update ce_slide (strstart_''_update (\<lambda>a. a - 0x8000)
      (match_start_''_update (\<lambda>a. a - 0x8000) (s\<lparr>heap_w8 := h8\<rparr>)))))\<lparr>heap_w16 := h16\<rparr>"
    and w1: "\<forall>i < 32768. h8 (window_'' s +\<^sub>p int i) = heap_w8 s (window_'' s +\<^sub>p int (i + 32768))"
    and w2: "\<forall>p. (\<forall>i < 32768. p \<noteq> window_'' s +\<^sub>p int i) \<longrightarrow> h8 p = heap_w8 s p"
    and p1: "\<forall>i < 65536. h16 (prev_'' s +\<^sub>p int i) = slide16 (heap_w16 s (prev_'' s +\<^sub>p int i))"
    and p2: "\<forall>p. (\<forall>i < 65536. p \<noteq> prev_'' s +\<^sub>p int i) \<longrightarrow> h16 p = heap_w16 s p"
    using sl unfolding slid_def by blast
  have le: "0x8000 \<le> strstart_'' s"
    using S by (simp add: word_le_nat_alt)
  show "unat (strstart_'' u) = unat (strstart_'' s) - 32768"
    unfolding ueq using unat_sub[OF le] by simp
  show "lookahead_'' u = lookahead_'' s" "src_pos_'' u = src_pos_'' s" "eofile_'' u = eofile_'' s" "ins_h_'' u = ins_h_'' s"
    unfolding ueq by simp_all
  show "sint (block_start_'' u) = sint (block_start_'' s) - 32768"
  proof -
    have "sint (block_start_'' s - 0x8000) = sint (block_start_'' s) - 32768"
      by (rule sint_sub_32768) (use bs in simp)
    then show ?thesis
      unfolding ueq by simp
  qed
  show "\<forall>i < 32768. wb u i = wb s (i + 32768)"
    unfolding ueq wb_def using w1 by simp
  show "\<forall>i < 65536. pv u i = (if 32768 \<le> pv s i then pv s i - 32768 else 0)"
  proof (intro allI impI)
    fix i :: nat
    assume i: "i < 65536"
    have "pv u i = unat (slide16 (heap_w16 s (prev_'' s +\<^sub>p int i)))"
      unfolding ueq pv_def using p1 i by simp
    moreover have "unat (slide16 v) = (if 32768 \<le> unat v then unat v - 32768 else 0)" for v
    proof -
      have "32768 \<le> unat v \<Longrightarrow> unat (v - 0x8000) = unat v - 32768"
        using unat_sub[of "0x8000" v] by (simp add: word_le_nat_alt)
      then show ?thesis
        unfolding slide16_def by simp
    qed
    ultimately show "pv u i = (if 32768 \<le> pv s i then pv s i - 32768 else 0)"
      unfolding pv_def by simp
  qed
  show "lz_erase u = lz_erase s"
  proof (rule lz_erase_eqI)
    show "window_'' u = window_'' s" "prev_'' u = prev_'' s"
      unfolding ueq by simp_all
    show "\<And>p. \<not> in_win s p \<Longrightarrow> heap_w8 u p = heap_w8 s p"
      unfolding ueq in_win_def using w2 by auto
    show "\<And>p. \<not> in_prev s p \<Longrightarrow> heap_w16 u p = heap_w16 s p"
      unfolding ueq in_prev_def using p2 by auto
    show "(fr_erase u)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
       match_start_'' := 0, ins_h_'' := 0\<rparr> =
     (fr_erase s)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0, match_start_'' := 0, ins_h_'' := 0\<rparr>"
      unfolding ueq fr_erase_def by simp
    show "crc_'' u = crc_'' s" "bytes_in_'' u = bytes_in_'' s"
      unfolding ueq by simp_all
  qed
qed

lemma slid_rs:
  assumes "slid s u"
  shows "rsync_chunk_end_'' u = ce_slide (rsync_chunk_end_'' s)" "rsync_'' u = rsync_'' s"
  using assms unfolding slid_def by auto


lemma fr_facts:
  assumes fp: "fr_post inp mr u t" and e0: "eofile_'' u = 0"
    and b: "unat (strstart_'' u) + unat (lookahead_'' u) + max (min (unat mr) (length inp - unat (src_pos_'' u))) 2 \<le> 65536"
  defines "k \<equiv> min (unat mr) (length inp - unat (src_pos_'' u))"
  defines "B \<equiv> unat (strstart_'' u) + unat (lookahead_'' u)"
  shows "unat (src_pos_'' t) = unat (src_pos_'' u) + k" "unat (lookahead_'' t) = unat (lookahead_'' u) + k"
    "eofile_'' t = (if k = 0 then 1 else 0)" "strstart_'' t = strstart_'' u" "block_start_'' t = block_start_'' u"
    "ins_h_'' t = ins_h_'' u" "\<forall>j < k. wb t (B + j) = inp ! (unat (src_pos_'' u) + j)"
    "k = 0 \<Longrightarrow> wb t B = 0 \<and> wb t (B + 1) = 0" "\<forall>i < B. wb t i = wb u i" "\<forall>i. pv t i = pv u i"
    "lzx_erase t = lzx_erase u"
proof -
  have fe: "fr_erase t = fr_erase u"
    using fp unfolding fr_post_def by blast
  have r: "unat (src_pos_'' t) = unat (src_pos_'' u) + k \<and> unat (lookahead_'' t) = unat (lookahead_'' u) + k \<and>
        eofile_'' t = (if k = 0 then 1 else 0) \<and>
        (\<forall>j < k. heap_w8 t (window_'' u +\<^sub>p int (B + j)) = inp ! (unat (src_pos_'' u) + j)) \<and>
        (k = 0 \<longrightarrow> heap_w8 t (window_'' u +\<^sub>p int B) = 0 \<and> heap_w8 t (window_'' u +\<^sub>p int (B + 1)) = 0) \<and>
        (\<forall>p. (\<forall>j < (if k = 0 then 2 else k). p \<noteq> window_'' u +\<^sub>p int (B + j)) \<longrightarrow> heap_w8 t p = heap_w8 u p)"
    using fp e0 unfolding fr_post_def Let_def k_def[symmetric] B_def[symmetric] by simp
  let ?g = "\<lambda>y. y\<lparr>heap_w8 := (\<lambda>_. 0), src_pos_'' := 0, lookahead_'' := 0, eofile_'' := 0\<rparr>"
  have sel: "window_'' t = window_'' u" "prev_'' t = prev_'' u" "heap_w16 t = heap_w16 u"
    "strstart_'' t = strstart_'' u" "block_start_'' t = block_start_'' u" "ins_h_'' t = ins_h_'' u"
  proof -
    have "window_'' (fr_erase t) = window_'' (fr_erase u)" "prev_'' (fr_erase t) = prev_'' (fr_erase u)"
      "heap_w16 (fr_erase t) = heap_w16 (fr_erase u)" "strstart_'' (fr_erase t) = strstart_'' (fr_erase u)"
      "block_start_'' (fr_erase t) = block_start_'' (fr_erase u)" "ins_h_'' (fr_erase t) = ins_h_'' (fr_erase u)"
      using fe by simp_all
    then show "window_'' t = window_'' u" "prev_'' t = prev_'' u" "heap_w16 t = heap_w16 u"
      "strstart_'' t = strstart_'' u" "block_start_'' t = block_start_'' u" "ins_h_'' t = ins_h_'' u"
      by (simp_all add: fr_erase_def)
  qed
  show "unat (src_pos_'' t) = unat (src_pos_'' u) + k" "unat (lookahead_'' t) = unat (lookahead_'' u) + k"
    "eofile_'' t = (if k = 0 then 1 else 0)"
    using r by simp_all
  show "strstart_'' t = strstart_'' u" "block_start_'' t = block_start_'' u" "ins_h_'' t = ins_h_'' u"
    using sel by simp_all
  show "\<forall>j < k. wb t (B + j) = inp ! (unat (src_pos_'' u) + j)"
    using r sel unfolding wb_def by simp
  show "k = 0 \<Longrightarrow> wb t B = 0 \<and> wb t (B + 1) = 0"
    using r sel unfolding wb_def by simp
  have kb: "B + (if k = 0 then 2 else k) \<le> 65536"
    using b unfolding k_def[symmetric] B_def[symmetric] by (auto split: if_splits)
  show "\<forall>i < B. wb t i = wb u i"
  proof (intro allI impI)
    fix i
    assume i: "i < B"
    have "\<forall>j < (if k = 0 then 2 else k). window_'' u +\<^sub>p int i \<noteq> window_'' u +\<^sub>p int (B + j)"
      using ptr_add_inj8[of "window_'' u" i] i kb by fastforce
    then show "wb t i = wb u i"
      using r sel unfolding wb_def by simp
  qed
  show "\<forall>i. pv t i = pv u i"
    unfolding pv_def sel by simp
  show "lzx_erase t = lzx_erase u"
  proof (rule lzx_erase_fr[OF fe])
    show "window_'' t = window_'' u" "prev_'' t = prev_'' u" "heap_w16 t = heap_w16 u"
      using sel by simp_all
    show "\<And>p. \<not> in_win u p \<Longrightarrow> heap_w8 t p = heap_w8 u p"
    proof -
      fix p
      assume "\<not> in_win u p"
      then have nw: "\<forall>j < 65536. p \<noteq> window_'' u +\<^sub>p int j"
        unfolding in_win_def by blast
      have "\<forall>j < (if k = 0 then 2 else k). p \<noteq> window_'' u +\<^sub>p int (B + j)"
      proof (intro allI impI)
        fix j
        assume "j < (if k = 0 then 2 else k)"
        then have "B + j < 65536"
          using kb by linarith
        then show "p \<noteq> window_'' u +\<^sub>p int (B + j)"
          using nw by blast
      qed
      then show "heap_w8 t p = heap_w8 u p"
        using r by simp
    qed
  qed
qed


lemma blk_st_last_lit: "blk_st s \<Longrightarrow> length (cur_toks s) \<le> 32767"
  unfolding blk_st_def cur_toks_def buf_toks_def by simp

lemma tok_inv_bs:
  assumes "tok_invp p inp off bl s"
  shows "- 8454144 \<le> sint (block_start_'' s)" "sint (block_start_'' s) \<le> int (unat (strstart_'' s))"
proof -
  have b: "blk_st s" and r: "int (unat (strstart_'' s)) - int p - sint (block_start_'' s) \<le> 258 * int (length (cur_toks s))"
    and l: "sint (block_start_'' s) \<le> int (unat (strstart_'' s)) - int p" and pS: "p \<le> unat (strstart_'' s)"
    using assms unfolding tok_invp_def by simp_all
  have "length (cur_toks s) \<le> 32767"
    by (rule blk_st_last_lit[OF b])
  then show "- 8454144 \<le> sint (block_start_'' s)"
    using r pS by linarith
  show "sint (block_start_'' s) \<le> int (unat (strstart_'' s))"
    using l by linarith
qed

lemma dfi0_slide:
  assumes d: "dfi0p p inp off bl I s" and e0: "eofile_'' s = 0" and sl: "slid s u" and S: "65274 \<le> unat (strstart_'' s)"
  shows "dfi0p p inp (off + 32768) bl ((\<lambda>x. x - 32768) ` {x \<in> I. 32768 < x}) u" "fmeas inp u = fmeas inp s"
    "ins_h_'' u = ins_h_'' s" "unat (strstart_'' u) = unat (strstart_'' s) - 32768"
    "lookahead_'' u = lookahead_'' s" "eofile_'' u = 0"
    "\<forall>i < unat (lookahead_'' s). wb u (unat (strstart_'' u) + i) = wb s (unat (strstart_'' s) + i)"
proof -
  have m: "mem_inv inp s" and w: "win_inv inp off s" and h: "ins_ok s I (unat (strstart_'' s)) (epad s)"
    and tk: "tok_invp p inp off bl s" and o: "out_inv bl s"
    using d unfolding dfi0p_def by blast+
  have sw: "unat (strstart_'' s) \<le> 65536"
    using w unfolding win_inv_def by simp
  have bs: "- 2147450880 \<le> sint (block_start_'' s)" "sint (block_start_'' s) \<le> 2147516415"
    using tok_inv_bs[OF tk] sw by linarith+
  note F = slid_facts[OF sl S m bs]
  define S0 where "S0 = unat (strstart_'' s)"
  define L where "L = unat (lookahead_'' s)"
  have wi: "S0 + L \<le> 65536" "unat (src_pos_'' s) = off + S0 + L" "unat (src_pos_'' s) \<le> length inp"
    "\<forall>i < S0 + L. wb s i = inp ! (off + i)"
    using w unfolding win_inv_def S0_def L_def by simp_all
  have ep: "epad s = S0 + L"
    unfolding epad_def S0_def L_def using e0 by simp
  have Su: "unat (strstart_'' u) = S0 - 32768"
    using F(1) unfolding S0_def .
  have S32: "32768 \<le> S0"
    using S unfolding S0_def by simp
  note lzf = lz_frame[OF F(9) m]
  show "ins_h_'' u = ins_h_'' s" "unat (strstart_'' u) = unat (strstart_'' s) - 32768" "lookahead_'' u = lookahead_'' s"
    "eofile_'' u = 0"
    using F e0 by simp_all
  show "\<forall>i < unat (lookahead_'' s). wb u (unat (strstart_'' u) + i) = wb s (unat (strstart_'' s) + i)"
  proof (intro allI impI)
    fix i
    assume "i < unat (lookahead_'' s)"
    then have "S0 - 32768 + i < 32768"
      using wi S32 unfolding L_def by simp
    then show "wb u (unat (strstart_'' u) + i) = wb s (unat (strstart_'' s) + i)"
      using F(7) Su S32 unfolding S0_def by simp
  qed
  show "fmeas inp u = fmeas inp s"
    unfolding fmeas_def using F by simp
  have wu: "win_inv inp (off + 32768) u"
  proof -
    have "\<forall>i < S0 - 32768 + L. wb u i = inp ! (off + 32768 + i)"
    proof (intro allI impI)
      fix i
      assume "i < S0 - 32768 + L"
      then have "i < 32768" "i + 32768 < S0 + L"
        using wi S32 by simp_all
      then show "wb u i = inp ! (off + 32768 + i)"
        using F(7) wi(4) by (simp add: add.commute add.left_commute)
    qed
    moreover have "rd_ok inp u"
      using rd_ok_slid[OF sl, of inp] w unfolding win_inv_def by simp
    ultimately show ?thesis
      unfolding win_inv_def Su F(2,3,4) using wi e0 S32 unfolding L_def by simp
  qed
  have hu: "ins_ok u ((\<lambda>x. x - 32768) ` {x \<in> I. 32768 < x}) (unat (strstart_'' u)) (epad u)"
  proof -
    have "ins_ok u ((\<lambda>x. x - 32768) ` {x \<in> I. 32768 < x}) (S0 - 32768) (S0 + L - 32768)"
    proof (rule ins_ok_slide)
      show "ins_ok s I S0 (S0 + L)"
        using h unfolding ep S0_def .
      show "S0 + L \<le> 65536" "32768 \<le> S0"
        using wi S32 by simp_all
      show "\<forall>i < S0 + L - 32768. wb u i = wb s (i + 32768)"
        using F(7) wi S32 by simp
      show "\<forall>i < 65536. pv u i = (if 32768 \<le> pv s i then pv s i - 32768 else 0)"
        by (rule F(8))
    qed
    moreover have "epad u = S0 + L - 32768"
      unfolding epad_def Su F(2,4) e0 L_def using S32 by simp
    ultimately show ?thesis
      unfolding Su by simp
  qed
  have tu: "tok_invp p inp (off + 32768) bl u"
  proof -
    have t: "blk_st s" "p \<le> 1" "p \<le> S0" "sint (block_start_'' s) \<le> int S0 - int p" "0 \<le> int off + sint (block_start_'' s)"
      "int (length (cur_toks s)) \<le> int S0 - int p - sint (block_start_'' s)"
      "int S0 - int p - sint (block_start_'' s) \<le> 258 * int (length (cur_toks s))"
      "lz_decode (concat (map blk_toks bl)) [] = Some (take (nat (int off + sint (block_start_'' s))) inp)"
      "lz_decode (cur_toks s) (take (nat (int off + sint (block_start_'' s))) inp) = Some (take (off + S0 - p) inp)"
      "\<forall>b \<in> set bl. blk_ok b" "nblk_ok (rsync_'' s) (length inp) bl (nat (int off + sint (block_start_'' s)))"
      using tk unfolding tok_invp_def S0_def by simp_all
    have e1: "int (off + 32768) + sint (block_start_'' u) = int off + sint (block_start_'' s)"
      using F(6) by simp
    have e2: "int (unat (strstart_'' u)) - int p - sint (block_start_'' u) = int S0 - int p - sint (block_start_'' s)"
      using F(6) Su S32 by simp
    have e3: "off + 32768 + unat (strstart_'' u) - p = off + S0 - p"
      using Su S32 by simp
    have e4: "p \<le> unat (strstart_'' u)"
      using t(2) Su S unfolding S0_def by simp
    show ?thesis
      unfolding tok_invp_def e1 e2 e3 using t e4 lzf(2,3) F(6) Su S32 nblk_ok_cong[OF slid_rs(2)[OF sl]] by simp
  qed
  have ou: "out_inv bl u"
    using o lzf(4,5) unfolding out_inv_def by simp
  show "dfi0p p inp (off + 32768) bl ((\<lambda>x. x - 32768) ` {x \<in> I. 32768 < x}) u"
    unfolding dfi0p_def using lzf(1) wu hu tu ou by simp
qed


lemma dfi0_read:
  assumes d: "dfi0p p inp off bl I u" and e0: "eofile_'' u = 0" and fp: "fr_post inp mr u t"
    and mr: "unat mr = 65536 - unat (strstart_'' u) - unat (lookahead_'' u)" and m1: "1 \<le> unat mr"
    and e2: "unat (strstart_'' u) + unat (lookahead_'' u) + 2 \<le> 65536"
  shows "dfi0p p inp off bl I t" "fmeas inp t < fmeas inp u" "ins_h_'' t = ins_h_'' u" "strstart_'' t = strstart_'' u"
    "\<forall>i < unat (lookahead_'' u). wb t (unat (strstart_'' u) + i) = wb u (unat (strstart_'' u) + i)"
    "unat (lookahead_'' u) \<le> unat (lookahead_'' t)"
proof -
  have m: "mem_inv inp u" and w: "win_inv inp off u" and h: "ins_ok u I (unat (strstart_'' u)) (epad u)"
    and tk: "tok_invp p inp off bl u" and o: "out_inv bl u"
    using d unfolding dfi0p_def by blast+
  define S where "S = unat (strstart_'' u)"
  define L where "L = unat (lookahead_'' u)"
  define sp where "sp = unat (src_pos_'' u)"
  define k where "k = min (unat mr) (length inp - sp)"
  have wi: "S + L \<le> 65536" "sp = off + S + L" "sp \<le> length inp" "\<forall>i < S + L. wb u i = inp ! (off + i)"
    using w e0 unfolding win_inv_def S_def L_def sp_def by simp_all
  have kb: "S + L + max k 2 \<le> 65536"
    using mr e2 unfolding k_def S_def L_def by simp
  have kb': "unat (strstart_'' u) + unat (lookahead_'' u) + max (min (unat mr) (length inp - unat (src_pos_'' u))) 2 \<le> 65536"
    using kb unfolding k_def sp_def S_def L_def .
  note F0 = fr_facts[OF fp e0 kb']
  have ke: "min (unat mr) (length inp - unat (src_pos_'' u)) = k"
    unfolding k_def sp_def ..
  have be: "unat (strstart_'' u) + unat (lookahead_'' u) = S + L"
    unfolding S_def L_def ..
  note F = F0[unfolded ke be, folded sp_def]
  have ep: "epad u = S + L"
    unfolding epad_def S_def L_def using e0 by simp
  note lzf = lzx_frame[OF F(11) m]
  have St: "unat (strstart_'' t) = S" and Lt: "unat (lookahead_'' t) = L + k"
    using F(2,4) unfolding S_def L_def by simp_all
  show "ins_h_'' t = ins_h_'' u" "strstart_'' t = strstart_'' u" "unat (lookahead_'' u) \<le> unat (lookahead_'' t)"
    using F Lt unfolding L_def by simp_all
  show "\<forall>i < unat (lookahead_'' u). wb t (unat (strstart_'' u) + i) = wb u (unat (strstart_'' u) + i)"
    using F(9) unfolding S_def[symmetric] L_def[symmetric] by simp
  show "fmeas inp t < fmeas inp u"
    unfolding fmeas_def using F(1,3) e0 wi(3) unfolding sp_def[symmetric] k_def[symmetric]
    by (cases "k = 0") (auto simp: k_def)
  have k0: "k = 0 \<Longrightarrow> sp = length inp"
    using m1 wi(3) unfolding k_def by simp
  have wt: "win_inv inp off t"
  proof -
    have a: "\<forall>i < S + (L + k). wb t i = inp ! (off + i)"
    proof (intro allI impI)
      fix i
      assume i: "i < S + (L + k)"
      show "wb t i = inp ! (off + i)"
      proof (cases "i < S + L")
        case True
        then show ?thesis
          using F(9) wi(4) by simp
      next
        case False
        then have "wb t (S + L + (i - (S + L))) = inp ! (sp + (i - (S + L)))"
          using F(7)[rule_format, of "i - (S + L)"] i by linarith
        then show ?thesis
          using False wi(2) by (simp add: add.assoc)
      qed
    qed
    have b: "eofile_'' t = 0 \<or> (eofile_'' t = 1 \<and> unat (src_pos_'' t) = length inp \<and>
       unat (strstart_'' t) + unat (lookahead_'' t) + 2 \<le> 65536)"
      using F(1,3,8) k0 e2 St Lt unfolding S_def[symmetric] L_def[symmetric] sp_def[symmetric] by (cases "k = 0") simp_all
    have "S + L + k \<le> 65536" "sp + k \<le> length inp"
      using kb wi(3) unfolding k_def by simp_all
    moreover have "rd_ok inp t"
      using fp unfolding fr_post_def by blast
    ultimately show ?thesis
      unfolding win_inv_def St Lt using a b[unfolded St Lt] F(1) wi(2) unfolding sp_def[symmetric] by (simp add: add.assoc)
  qed
  have ht: "ins_ok t I (unat (strstart_'' t)) (epad t)"
  proof -
    have "ins_ok t I S (S + L)"
      by (rule ins_ok_window[OF h[unfolded ep, folded S_def]]) (use F(9,10) in simp_all)
    moreover have "S + L \<le> epad t"
      unfolding epad_def St Lt by simp
    ultimately show ?thesis
      unfolding St by (rule ins_ok_mono)
  qed
  have rs: "rsync_'' t = rsync_'' u"
    using fp unfolding fr_post_def by blast
  have tt: "tok_invp p inp off bl t"
    using tk lzf(2,3) F(4,5) nblk_ok_cong[OF rs] unfolding tok_invp_def by simp
  have ot: "out_inv bl t"
    using o lzf(4,5) unfolding out_inv_def by simp
  show "dfi0p p inp off bl I t"
    unfolding dfi0p_def using lzf(1) wt ht tt ot by simp
qed


definition ih :: "lifted_globals \<Rightarrow> bool" where
  "ih s \<longleftrightarrow> (1 \<le> unat (lookahead_'' s) \<and> unat (strstart_'' s) + 2 \<le> epad s \<longrightarrow>
    (\<exists>h. ins_h_'' s = upd_h (upd_h h (wb s (unat (strstart_'' s)))) (wb s (unat (strstart_'' s) + 1))))"

lemma unat_mr:
  fixes L S :: "32 word"
  assumes "unat S + unat L \<le> 65536"
  shows "unat (0x10000 - L - S) = 65536 - unat L - unat S"
proof -
  have a: "unat (L + S) = unat L + unat S"
    using assms by (simp add: unat_add_lem[symmetric])
  have b: "L + S \<le> 0x10000"
    using assms a by (simp add: word_le_nat_alt)
  have e: "0x10000 - L - S = 0x10000 - (L + S)"
    by simp
  have "unat (0x10000 - (L + S)) = unat (0x10000 :: 32 word) - unat (L + S)"
    by (rule unat_sub[OF b])
  then show ?thesis
    unfolding e a by simp
qed

lemma dfi0_fill:
  assumes d: "dfi0p p inp off bl I s" and la: "unat (lookahead_'' s) < 262" and e0: "eofile_'' s = 0"
    and fp: "fw_post inp s t"
  shows "\<exists>off' I'. dfi0p p inp off' bl I' t \<and> off' + unat (strstart_'' t) = off + unat (strstart_'' s) \<and> fmeas inp t < fmeas inp s \<and> unat (lookahead_'' s) \<le> unat (lookahead_'' t) \<and>
    (2 \<le> unat (lookahead_'' s) \<longrightarrow> ih s \<longrightarrow> ih t) \<and> unat (strstart_'' t) \<le> unat (strstart_'' s)"
proof -
  have w: "win_inv inp off s"
    using d unfolding dfi0p_def by blast
  define S where "S = unat (strstart_'' s)"
  define L where "L = unat (lookahead_'' s)"
  have sz: "S + L \<le> 65536"
    using w unfolding win_inv_def S_def L_def by simp
  define mr0 where "mr0 = (0x10000 :: 32 word) - lookahead_'' s - strstart_'' s"
  have umr0: "unat mr0 = 65536 - L - S"
    unfolding mr0_def L_def S_def by (rule unat_mr) (use sz in \<open>simp add: S_def L_def\<close>)
  obtain u where uc: "if 65274 \<le> S then slid s u else u = s"
    and fr: "fr_post inp (mr0 + (if 65274 \<le> S then 0x8000 else 0)) u t"
    using fp unfolding fw_post_def mr0_def S_def by blast
  have ihpres: "ih t" if L2: "2 \<le> L" and ihs: "ih s" and su: "\<forall>i < L. wb t (unat (strstart_'' t) + i) = wb s (S + i)"
    and it: "ins_h_'' t = ins_h_'' s"
  proof -
    have "S + 2 \<le> epad s"
      using L2 unfolding epad_def S_def L_def by simp
    then obtain h where "ins_h_'' s = upd_h (upd_h h (wb s S)) (wb s (S + 1))"
      using ihs L2 unfolding ih_def S_def L_def by auto
    moreover have "wb t (unat (strstart_'' t)) = wb s S" "wb t (unat (strstart_'' t) + 1) = wb s (S + 1)"
      using su[rule_format, of 0] su[rule_format, of 1] L2 by simp_all
    ultimately show ?thesis
      unfolding ih_def using it by metis
  qed
  show ?thesis
  proof (cases "65274 \<le> S")
    case True
    have sl: "slid s u"
      using uc True by simp
    note SL = dfi0_slide[OF d e0 sl True[unfolded S_def]]
    have mr: "unat (mr0 + 0x8000) = 65536 - unat (strstart_'' u) - unat (lookahead_'' u)"
    proof -
      have "unat mr0 + unat (0x8000 :: 32 word) < 2 ^ LENGTH(32)"
        using umr0 by simp
      then have "unat (mr0 + 0x8000) = unat mr0 + 32768"
        by (simp add: unat_add_lem[THEN iffD1])
      then show ?thesis
        using umr0 SL(4,5) True sz unfolding S_def L_def by simp
    qed
    have frm: "fr_post inp (mr0 + 0x8000) u t"
      using fr True by simp
    have e0u: "eofile_'' u = 0"
      using SL(6) .
    have m1: "1 \<le> unat (mr0 + 0x8000)" and e2: "unat (strstart_'' u) + unat (lookahead_'' u) + 2 \<le> 65536"
      using mr SL(4,5) True sz la unfolding S_def L_def by simp_all
    note RD = dfi0_read[OF SL(1) e0u frm mr m1 e2]
    have su: "\<forall>i < L. wb t (unat (strstart_'' t) + i) = wb s (S + i)"
      using RD(4,5) SL(5,7) unfolding S_def L_def by simp
    have ab: "off + 32768 + unat (strstart_'' t) = off + unat (strstart_'' s)"
      using RD(4) SL(4) True unfolding S_def by simp
    show ?thesis
      using RD(1,2,3,4,6) SL(2,3,4,5) su ihpres ab unfolding L_def by (intro exI) auto
  next
    case False
    have us: "u = s"
      using uc False by simp
    have frm: "fr_post inp mr0 s t"
      using fr False us by simp
    have mr: "unat mr0 = 65536 - unat (strstart_'' s) - unat (lookahead_'' s)"
      using umr0 unfolding S_def L_def by simp
    have m1: "1 \<le> unat mr0" and e2: "unat (strstart_'' s) + unat (lookahead_'' s) + 2 \<le> 65536"
      using umr0 False la unfolding S_def L_def by simp_all
    note RD = dfi0_read[OF d e0 frm mr m1 e2]
    have su: "\<forall>i < L. wb t (unat (strstart_'' t) + i) = wb s (S + i)"
      using RD(4,5) unfolding S_def L_def by simp
    show ?thesis
      using RD(1,2,3,4,6) su ihpres unfolding L_def by (intro exI) auto
  qed
qed


abbreviation dstc :: "lifted_globals \<Rightarrow> 8 word ptr \<times> ulg" where
  "dstc y \<equiv> (dst_'' y, dst_cap_'' y)"

lemma fw_last_lit:
  fixes s t :: lifted_globals
  assumes "fw_post inp s t"
  shows "last_lit_'' t = last_lit_'' s \<and> prev_length_'' t = prev_length_'' s \<and> dstc t = dstc s"
proof -
  obtain u where u: "if 65274 \<le> unat (strstart_'' s) then slid s u else u = s"
    and fr: "fr_post inp (0x10000 - lookahead_'' s - strstart_'' s + (if 65274 \<le> unat (strstart_'' s) then 0x8000 else 0)) u t"
    using assms unfolding fw_post_def by blast
  have "fr_erase t = fr_erase u"
    using fr unfolding fr_post_def by blast
  then have "last_lit_'' (fr_erase t) = last_lit_'' (fr_erase u)" "prev_length_'' (fr_erase t) = prev_length_'' (fr_erase u)"
    "dstc (fr_erase t) = dstc (fr_erase u)"
    by simp_all
  then have a: "last_lit_'' t = last_lit_'' u \<and> prev_length_'' t = prev_length_'' u \<and> dstc t = dstc u"
    unfolding fr_erase_def by simp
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

lemma fw_ce:
  assumes fp: "fw_post inp s t" and ce: "rsync_chunk_end_'' s = 0xFFFFFFFF"
  shows "rsync_chunk_end_'' t = 0xFFFFFFFF"
proof -
  obtain u where u: "if 65274 \<le> unat (strstart_'' s) then slid s u else u = s"
    and fr: "fr_post inp (0x10000 - lookahead_'' s - strstart_'' s + (if 65274 \<le> unat (strstart_'' s) then 0x8000 else 0)) u t"
    using fp unfolding fw_post_def by blast
  have "rsync_chunk_end_'' t = rsync_chunk_end_'' u"
    using fr unfolding fr_post_def by blast
  moreover have "rsync_chunk_end_'' u = 0xFFFFFFFF"
    using u slid_rs(1)[of s u] ce by (auto simp: ce_slide_def split: if_splits)
  ultimately show ?thesis by simp
qed

lemma fill_loop:
  fixes s :: lifted_globals
  assumes d: "dfi0p p inp off bl I s" and c: "c \<longrightarrow> (2 \<le> unat (lookahead_'' s) \<or> eofile_'' s \<noteq> 0) \<and> ih s"
  shows "(whileLoop (\<lambda>(_::unit) s::lifted_globals. lookahead_'' s < (0x106::32 word) \<and> eofile_'' s = 0)
      (\<lambda>_. fill_window') () :: (unit, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> (\<exists>off' I'. dfi0p p inp off' bl I' t \<and> off' + unat (strstart_'' t) = off + unat (strstart_'' s)) \<and>
      (262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and>
      (c \<longrightarrow> ih t \<and> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0)) \<and> unat (strstart_'' t) \<le> unat (strstart_'' s) \<and>
      unat (lookahead_'' s) \<le> unat (lookahead_'' t) \<and> (eofile_'' s \<noteq> 0 \<longrightarrow> t = s) \<and> last_lit_'' t = last_lit_'' s \<and> prev_length_'' t = prev_length_'' s \<and> dstc t = dstc s \<and>
      (rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' t = 0xFFFFFFFF)\<rbrace>"
proof -
  define Qf where "Qf = (\<lambda>(x::unit) (t :: lifted_globals). (\<exists>off' I'. dfi0p p inp off' bl I' t \<and> off' + unat (strstart_'' t) = off + unat (strstart_'' s)) \<and>
     (c \<longrightarrow> (2 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> ih t) \<and> unat (strstart_'' t) \<le> unat (strstart_'' s) \<and>
     unat (lookahead_'' s) \<le> unat (lookahead_'' t) \<and> (eofile_'' s \<noteq> 0 \<longrightarrow> t = s) \<and> last_lit_'' t = last_lit_'' s \<and> prev_length_'' t = prev_length_'' s \<and> dstc t = dstc s \<and>
     (rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' t = 0xFFFFFFFF))"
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
        and ces: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> rsync_chunk_end_'' t = 0xFFFFFFFF"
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
            unfolding Qf_def r using d2 fm sm sm2 ab ab2 ls lg lls pls dls ces fw_last_lit[OF fp] fw_ce[OF fp] by auto
        qed
        done
    qed
    done
qed


lemma dfi0_ins_h: "dfi0p p inp off bl I s \<Longrightarrow> dfi0p p inp off bl I (ins_h_''_update f s)"
proof -
  assume d: "dfi0p p inp off bl I s"
  have m: "mem_inv inp s" and w: "win_inv inp off s" and h: "ins_ok s I (unat (strstart_'' s)) (epad s)"
    and tk: "tok_invp p inp off bl s" and o: "out_inv bl s"
    using d unfolding dfi0p_def by blast+
  have e: "lz_erase (ins_h_''_update f s) = lz_erase s"
    by (rule lz_erase_eqI) (simp_all add: fr_erase_def)
  note lzf = lz_frame[OF e m]
  have p: "pv (ins_h_''_update f s) = pv s" "wb (ins_h_''_update f s) = wb s" "hsh (ins_h_''_update f s) = hsh s"
    by (simp_all add: pv_def wb_def hsh_def fun_eq_iff)
  have ep: "epad (ins_h_''_update f s) = epad s"
    by (simp add: epad_def)
  have "win_inv inp off (ins_h_''_update f s) = win_inv inp off s"
    unfolding win_inv_def p by (simp add: rd_ok_def)
  then have w2: "win_inv inp off (ins_h_''_update f s)"
    using w by simp
  have h2: "ins_ok (ins_h_''_update f s) I (unat (strstart_'' (ins_h_''_update f s))) (epad (ins_h_''_update f s))"
    using h unfolding ins_ok_def p ep by simp
  have t2: "tok_invp p inp off bl (ins_h_''_update f s)"
    using tk lzf(2,3) unfolding tok_invp_def by simp
  have o2: "out_inv bl (ins_h_''_update f s)"
    using o lzf(4,5) unfolding out_inv_def by simp
  show ?thesis
    unfolding dfi0p_def using lzf(1) w2 h2 t2 o2 by blast
qed

lemma clear_head_loop:
  fixes s :: lifted_globals
  assumes v: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
  shows "(whileLoop (\<lambda>(j::32 word) s::lifted_globals. j < (0x8000::32 word))
    (\<lambda>j::32 word. do {
       guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint ((0x8000::32 word) + j)));
       modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>h::16 word ptr \<Rightarrow> 16 word. h(prev_'' s +\<^sub>p uint ((0x8000::32 word) + j) := 0)) s);
       return (j + 1)
     }) 0 :: (32 word, lifted_globals) res_monad) \<bullet> s \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> (\<exists>h. t = s\<lparr>heap_w16 := h\<rparr> \<and>
       (\<forall>i < 32768. h (prev_'' s +\<^sub>p int (32768 + i)) = 0) \<and>
       (\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)) \<longrightarrow> h p = heap_w16 s p))\<rbrace>"
proof -
  define I where "I = (\<lambda>(n :: 32 word) (t :: lifted_globals). \<exists>h. unat n \<le> 32768 \<and> t = s\<lparr>heap_w16 := h\<rparr> \<and>
       (\<forall>i < unat n. h (prev_'' s +\<^sub>p int (32768 + i)) = 0) \<and>
       (\<forall>p. (\<forall>i < unat n. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)) \<longrightarrow> h p = heap_w16 s p))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: 32 word, t :: lifted_globals). 32768 - unat n)"])
    subgoal by simp
    subgoal unfolding I_def by (intro exI[of _ "heap_w16 s"]) simp
    subgoal premises p for n t
    proof -
      obtain h where l: "unat n \<le> 32768" and t: "t = s\<lparr>heap_w16 := h\<rparr>"
        and wr: "\<forall>i < unat n. h (prev_'' s +\<^sub>p int (32768 + i)) = 0"
        and fr: "\<forall>p. (\<forall>i < unat n. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)) \<longrightarrow> h p = heap_w16 s p"
        using p unfolding I_def by blast
      have "unat n = 32768"
        using p l by (simp add: word_less_nat_alt)
      then show ?thesis
        using t wr fr by auto
    qed
    subgoal premises p for n t
    proof -
      obtain h where l: "unat n \<le> 32768" and t: "t = s\<lparr>heap_w16 := h\<rparr>"
        and wr: "\<forall>i < unat n. h (prev_'' s +\<^sub>p int (32768 + i)) = 0"
        and fr: "\<forall>p. (\<forall>i < unat n. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)) \<longrightarrow> h p = heap_w16 s p"
        using p unfolding I_def by blast
      have lt: "unat n < 32768"
        using p by (simp add: word_less_nat_alt)
      have ix: "uint ((0x8000::32 word) + n) = int (32768 + unat n)"
        using uint_add_small[of "0x8000" n] lt by simp
      have vv: "IS_VALID(16 word) s (prev_'' s +\<^sub>p int (32768 + unat n))"
        by (rule v[rule_format]) (use lt in simp)
      have inj: "prev_'' s +\<^sub>p int (32768 + i) \<noteq> prev_'' s +\<^sub>p int (32768 + unat n)" if "i < unat n" for i
        using ptr_add_inj16[of "prev_'' s" "32768 + i" "32768 + unat n"] that lt by auto
      have ul1: "unat (n + 1) = unat n + 1"
        by (rule unat_inc) (use lt in simp)
      show ?thesis
        unfolding t ix
        apply runs_to_vcg
        subgoal using vv by simp
        subgoal
          unfolding I_def
          apply (intro exI[of _ "h(prev_'' s +\<^sub>p int (32768 + unat n) := 0)"] conjI)
          subgoal using lt ul1 by simp
          subgoal by (simp add: comp_def)
          subgoal using wr inj lt ul1 by (auto simp: less_Suc_eq)
          subgoal using fr ul1 by (auto simp: less_Suc_eq)
          done
        subgoal using lt ul1 by simp
        done
    qed
    done
qed


theorem lm_init'_correct:
  fixes s :: lifted_globals and pl :: int
  assumes m: "mem_inv inp s" and sp0: "src_pos_'' s = 0" and b: "blk_st s" and ct: "cur_toks s = []"
    and o: "out_inv [] s" and pl: "1 \<le> pl" "pl \<le> 9" and rd: "rd_ok inp s"
    and rsl: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
  shows "lm_init' pl \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> (\<exists>off I. dfi0 inp off [] I t) \<and> ih t \<and>
    (262 \<le> unat (lookahead_'' t) \<or> eofile_'' t \<noteq> 0) \<and> last_lit_'' t = last_lit_'' s \<and> dstc t = dstc s \<and>
    rsync_chunk_end_'' t = 0xFFFFFFFF\<rbrace>"
proof -
  have v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    using m unfolding mem_inv_def by blast
  have w: "(pl < 1 \<or> 9 < pl) = False" "(pl < 10) = True" "(0 \<le> pl) = True"
    using pl by simp_all
  have rs: "(if word_of_nat (size_of TYPE(32 signed word)) \<le> (2::32 word) then 0x8000 else 0x10000) = (0x10000::32 word)"
    by simp
  show ?thesis
    unfolding lm_init'_def w when_False rs
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF clear_head_loop[OF v16]])
    apply (timed 20 \<open>clarsimp\<close>)
    subgoal premises q for h
    proof -
      have hz: "\<forall>i < 32768. h (prev_'' s +\<^sub>p int (32768 + i)) = 0"
        and hf: "\<forall>p. (\<forall>i < 32768. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)) \<longrightarrow> h p = heap_w16 s p"
        using q by simp_all
      define u1 where "u1 = block_start_''_update (\<lambda>old. 0) (strstart_''_update (\<lambda>old. 0)
        (max_chain_length_''_update (\<lambda>old. UCAST(16 \<rightarrow> 32) (max_chain_C (configuration_table.[nat pl])))
        (nice_match_''_update (\<lambda>old. UCAST(16 \<rightarrow> 32 signed) (nice_length_C (configuration_table.[nat pl])))
        (good_match_''_update (\<lambda>old. UCAST(16 \<rightarrow> 32) (good_length_C (configuration_table.[nat pl])))
        (max_lazy_match_''_update (\<lambda>old. UCAST(16 \<rightarrow> 32) (max_lazy_C (configuration_table.[nat pl])))
        (rsync_sum_''_update (\<lambda>old. 0) (rsync_chunk_end_''_update (\<lambda>old. 0xFFFFFFFF) (s\<lparr>heap_w16 := h\<rparr>))))))))"
      have src: "bytes_at u1 (src_'' u1) inp" "unat (src_len_'' u1) = length inp" "unat (src_pos_'' u1) \<le> length inp"
        and win: "\<forall>j < unat (0::32 word) + unat (0x10000 :: 32 word). IS_VALID(8 word) u1 (window_'' u1 +\<^sub>p int j)"
        and wsz: "unat (0::32 word) + unat (0x10000 :: 32 word) \<le> 65536"
        and dj: "\<forall>j < 65536. \<not> in_buf (src_'' u1) (length inp) (window_'' u1 +\<^sub>p int j)"
        using m sp0 unfolding mem_inv_def u1_def bytes_at_def by simp_all
      have rd1: "rd_ok inp u1" and il: "length inp < 2 ^ 59"
        using rd m unfolding u1_def rd_ok_def mem_inv_def by simp_all
      define k where "k = min (unat (0x10000 :: 32 word)) (length inp - unat (src_pos_'' u1))"
      have kv: "k = min 65536 (length inp)"
        unfolding k_def u1_def using sp0 by simp
      note RB = read_buf'_correct[OF src win wsz dj rd1 il, folded k_def]
      show ?thesis
        apply runs_to_vcg
        apply (fold u1_def)
        apply (rule runs_to_weaken[OF RB])
        apply (timed 20 \<open>clarsimp\<close>)
        subgoal premises r for h8 cv bv
        proof -
          have w8: "\<forall>j < k. h8 (window_'' s +\<^sub>p int j) = inp ! j"
            and f8: "\<forall>p. (\<forall>j < k. p \<noteq> window_'' s +\<^sub>p int j) \<longrightarrow> h8 p = heap_w8 s p"
            using r sp0 unfolding u1_def by simp_all
          have kN: "k \<le> 65536" "k \<le> length inp" "k < 65536 \<Longrightarrow> k = length inp"
            unfolding kv by auto
          have uk: "unat (word_of_nat k :: 32 word) = k"
            using kN by (simp add: unat_of_nat_eq)
          have ukl: "unat (word_of_nat k :: ulg) = k"
            using kN by (simp add: unat_of_nat_eq)
          define X where "X = (\<lambda>e lw. eofile_''_update (\<lambda>old. e) (lookahead_''_update (\<lambda>old. lw)
            (u1\<lparr>heap_w8 := h8, src_pos_'' := src_pos_'' u1 + word_of_nat k, crc_'' := cv, bytes_in_'' := bv\<rparr>)))"
          have rsX: "rsync_'' (X e lw) = rsync_'' s" for e lw
            unfolding X_def u1_def by simp
          have rdX: "rd_ok inp (X e lw)" for e lw
            using r unfolding X_def rd_ok_def by simp
          have lzX: "lzx_erase (X e lw) = lzx_erase s" for e lw
          proof (rule lzx_erase_eqI)
            show "window_'' (X e lw) = window_'' s" "prev_'' (X e lw) = prev_'' s"
              unfolding X_def u1_def by simp_all
            show "heap_w8 (X e lw) p = heap_w8 s p" if a: "\<not> in_win s p" for p
            proof -
              have "\<forall>j < k. p \<noteq> window_'' s +\<^sub>p int j"
              proof (intro allI impI)
                fix j
                assume "j < k"
                then have "j < 65536"
                  using kN by simp
                then show "p \<noteq> window_'' s +\<^sub>p int j"
                  using a unfolding in_win_def by blast
              qed
              then show ?thesis
                unfolding X_def u1_def using f8 by simp
            qed
            show "heap_w16 (X e lw) p = heap_w16 s p" if a: "\<not> in_prev s p" for p
            proof -
              have "\<forall>i < 32768. p \<noteq> prev_'' s +\<^sub>p int (32768 + i)"
              proof (intro allI impI)
                fix i :: nat
                assume "i < 32768"
                then have "32768 + i < 65536"
                  by simp
                then show "p \<noteq> prev_'' s +\<^sub>p int (32768 + i)"
                  using a unfolding in_prev_def by blast
              qed
              then show ?thesis
                unfolding X_def u1_def using hf by simp
            qed
            show "(fr_erase (X e lw))\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
               match_start_'' := 0, ins_h_'' := 0\<rparr> =
               (fr_erase s)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
               match_start_'' := 0, ins_h_'' := 0\<rparr>"
              unfolding X_def u1_def fr_erase_def by simp
          qed
          have dX: "dfi0 inp 0 [] {} (X e (word_of_nat k))" if e: "e = 0" for e
          proof -
            note lzf = lzx_frame[OF lzX m]
            have sel: "unat (strstart_'' (X e (word_of_nat k))) = 0" "unat (lookahead_'' (X e (word_of_nat k))) = k"
              "unat (src_pos_'' (X e (word_of_nat k))) = k" "eofile_'' (X e (word_of_nat k)) = e"
              "sint (block_start_'' (X e (word_of_nat k))) = 0"
              unfolding X_def u1_def using uk ukl sp0 by simp_all
            have wbX: "\<forall>i < k. wb (X e (word_of_nat k)) i = inp ! i"
              unfolding X_def u1_def wb_def using w8 by simp
            have pvX: "\<forall>i < 32768. pv (X e (word_of_nat k)) (32768 + i) = 0"
              unfolding X_def u1_def pv_def using hz by simp
            have wi: "win_inv inp 0 (X e (word_of_nat k))"
              unfolding win_inv_def sel using wbX kN e rdX by auto
            have io: "ins_ok (X e (word_of_nat k)) {} (unat (strstart_'' (X e (word_of_nat k)))) (epad (X e (word_of_nat k)))"
              unfolding ins_ok_def using pvX by simp
            have ti: "tok_inv inp 0 [] (X e (word_of_nat k))"
              unfolding tok_inv_def sel using lzf(2,3) b ct rsl by (simp add: rsX nblk_ok_def)
            have oi: "out_inv [] (X e (word_of_nat k))"
              using o lzf(4,5) unfolding out_inv_def by simp
            show ?thesis
              unfolding dfi0_def using lzf(1) wi io ti oi by blast
          qed
          define Y where "Y = lookahead_''_update (\<lambda>old. 0) (X 1 (word_of_nat k))"
          have dY: "dfi0 inp 0 [] {} Y" if k0: "k = 0"
          proof -
            have "lzx_erase Y = lzx_erase (X 1 (word_of_nat k))"
              by (rule lzx_erase_fr) (simp_all add: Y_def fr_erase_def)
            then have lzY: "lzx_erase Y = lzx_erase s"
              using lzX[of 1 "word_of_nat k"] by simp
            note lzf = lzx_frame[OF lzY m]
            have sel: "unat (strstart_'' Y) = 0" "unat (lookahead_'' Y) = 0"
              "unat (src_pos_'' Y) = 0" "eofile_'' Y = 1" "sint (block_start_'' Y) = 0"
              unfolding Y_def X_def u1_def using uk ukl sp0 k0 by simp_all
            have N0: "length inp = 0"
              using kN(3) k0 by simp
            have "rd_ok inp Y"
              using rdX[of 1 "word_of_nat k"] unfolding Y_def rd_ok_def by simp
            then have wi: "win_inv inp 0 Y"
              unfolding win_inv_def sel using N0 by simp
            have io: "ins_ok Y {} (unat (strstart_'' Y)) (epad Y)"
            proof -
              have "\<forall>i < 32768. pv Y (32768 + i) = 0"
                unfolding Y_def X_def u1_def pv_def using hz by simp
              then show ?thesis
                unfolding ins_ok_def by simp
            qed
            have ti: "tok_inv inp 0 [] Y"
              unfolding tok_inv_def sel using lzf(2,3) b ct rsl by (simp add: Y_def rsX nblk_ok_def)
            have oi: "out_inv [] Y"
              using o lzf(4,5) unfolding out_inv_def by simp
            show ?thesis
              unfolding dfi0_def using lzf(1) wi io ti oi by blast
          qed
          have cond: "(word_of_nat k = (0::32 word) \<or> word_of_nat k = (- 1 :: 32 word)) \<longleftrightarrow> k = 0"
          proof -
            have "word_of_nat k \<noteq> (- 1 :: 32 word)"
            proof
              assume "word_of_nat k = (- 1 :: 32 word)"
              then have "unat (word_of_nat k :: 32 word) = unat (- 1 :: 32 word)"
                by simp
              then show False
                using uk kN unat_minus_one_word[where 'a = 32] by simp
            qed
            moreover have "(word_of_nat k = (0::32 word)) \<longleftrightarrow> k = 0"
            proof
              assume "word_of_nat k = (0::32 word)"
              then have "unat (word_of_nat k :: 32 word) = 0"
                by simp
              then show "k = 0"
                using uk by simp
            qed simp
            ultimately show ?thesis
              by simp
          qed
          have Ye: "u1\<lparr>heap_w8 := h8, src_pos_'' := src_pos_'' u1 + word_of_nat k, crc_'' := cv, bytes_in_'' := bv,
              eofile_'' := 1, lookahead_'' := 0\<rparr> = Y"
            unfolding Y_def X_def by simp
          have Ze: "u1\<lparr>heap_w8 := h8, src_pos_'' := src_pos_'' u1 + word_of_nat k, crc_'' := cv, bytes_in_'' := bv,
              lookahead_'' := word_of_nat k, eofile_'' := 0\<rparr> = X 0 (word_of_nat k)"
            unfolding X_def by simp
          have Yl: "lookahead_'' Y = 0"
            unfolding Y_def by simp
          note FL = fill_loop[OF dX[of 0, OF refl], of False]
          show ?thesis
            apply runs_to_vcg
            subgoal using dY cond unfolding Ye by blast
            subgoal unfolding Ye ih_def Yl by simp
            subgoal unfolding u1_def by simp
            subgoal unfolding u1_def by simp
            subgoal unfolding u1_def by simp
            subgoal unfolding u1_def by simp
            subgoal using cond by simp
            subgoal using cond by simp
            subgoal unfolding u1_def by simp
            subgoal unfolding u1_def by simp
            subgoal unfolding u1_def by simp
            subgoal unfolding u1_def by simp
            unfolding Ze
            apply (rule runs_to_weaken[OF FL])
             apply (timed 20 \<open>clarsimp\<close>)
            subgoal premises q for r t3
            proof -
              obtain off3 I3 where d3: "dfi0 inp off3 [] I3 t3"
                using q by blast
              have r: "r = Result ()" and lc: "262 \<le> unat (lookahead_'' t3) \<or> eofile_'' t3 \<noteq> 0"
                using q by simp_all
              have S0: "unat (strstart_'' t3) = 0"
                using q unfolding X_def u1_def by simp
              have ll3: "last_lit_'' t3 = last_lit_'' s" "dstc t3 = dstc s" "rsync_chunk_end_'' t3 = 0xFFFFFFFF"
                using q unfolding X_def u1_def by simp_all
              have v8: "\<forall>j < 65536. IS_VALID(8 word) t3 (window_'' t3 +\<^sub>p int j)"
                using d3 unfolding dfi0_def mem_inv_def by blast
              define hv where "hv = (\<lambda>n::nat. if n = 0 then (0::32 word) else if n = 1 then upd_h 0 (wb t3 0)
                else upd_h (upd_h 0 (wb t3 0)) (wb t3 1))"
              define JI where "JI = (\<lambda>(j::32 word) (t :: lifted_globals). unat j \<le> 2 \<and> t = ins_h_''_update (\<lambda>_. hv (unat j)) t3)"
              have fin: "(\<exists>off I. dfi0 inp off [] I (ins_h_''_update (\<lambda>_. hv 2) t3)) \<and> ih (ins_h_''_update (\<lambda>_. hv 2) t3) \<and>
                  (262 \<le> unat (lookahead_'' (ins_h_''_update (\<lambda>_. hv 2) t3)) \<or> eofile_'' (ins_h_''_update (\<lambda>_. hv 2) t3) \<noteq> 0) \<and>
                  last_lit_'' (ins_h_''_update (\<lambda>_. hv 2) t3) = last_lit_'' s \<and> dstc (ins_h_''_update (\<lambda>_. hv 2) t3) = dstc s \<and>
                  rsync_chunk_end_'' (ins_h_''_update (\<lambda>_. hv 2) t3) = 0xFFFFFFFF"
              proof -
                have "dfi0 inp off3 [] I3 (ins_h_''_update (\<lambda>_. hv 2) t3)"
                  by (rule dfi0_ins_h[OF d3])
                moreover have "ih (ins_h_''_update (\<lambda>_. hv 2) t3)"
                  unfolding ih_def using S0 by (simp add: hv_def wb_def epad_def) (metis)
                ultimately show ?thesis
                  using lc ll3 by auto
              qed
              show ?thesis
                unfolding r
                apply simp
                apply runs_to_vcg
                apply (rule runs_to_whileLoop_res'[where I = JI and R = "measure (\<lambda>(j :: 32 word, t :: lifted_globals). 2 - unat j)"])
                subgoal by simp
                subgoal unfolding JI_def hv_def by simp
                subgoal premises p for j t
                proof -
                  have "unat j = 2" and t: "t = ins_h_''_update (\<lambda>_. hv (unat j)) t3"
                    using p unfolding JI_def by (auto simp: word_less_nat_alt)
                  then show ?thesis
                    using fin by simp
                qed
                subgoal premises p for j t
                proof -
                  have jl: "unat j < 2" and t: "t = ins_h_''_update (\<lambda>_. hv (unat j)) t3"
                    using p unfolding JI_def by (auto simp: word_less_nat_alt)
                  have vj: "IS_VALID(8 word) t3 (window_'' t3 +\<^sub>p uint j)"
                    unfolding uint_nat by (rule v8[rule_format]) (use jl in simp)
                  have uj1: "unat (j + 1) = unat j + 1"
                    by (rule unat_inc) (use jl in simp)
                  have nx: "((hv (unat j) << 5) xor UCAST(8 \<rightarrow> 32) (heap_w8 t3 (window_'' t3 +\<^sub>p uint j))) && 0x7FFF = hv (unat j + 1)"
                  proof -
                    have j01: "unat j = 0 \<or> unat j = 1"
                      using jl by arith
                    then show ?thesis
                      unfolding hw_wb by (elim disjE) (simp_all add: hv_def upd_h_def)
                  qed
                  show ?thesis
                    unfolding t
                    apply runs_to_vcg
                    subgoal using vj by simp
                    subgoal unfolding JI_def using nx uj1 jl by (simp add: comp_def)
                    subgoal using uj1 jl by simp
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


section \<open>The loop body of \<open>deflate_fast\<close>\<close>

definition ins_post :: "lifted_globals \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ins_post s hh t \<longleftrightarrow> (let S = unat (strstart_'' s); H = hsh s S in
     ins_h_'' t = H \<and> unat hh = pv s (32768 + unat H) \<and>
     (\<forall>i < 65536. pv t i = (if i = 32768 + unat H then S else if i = S mod 32768 then pv s (32768 + unat H) else pv s i)) \<and>
     lz_erase t = lz_erase s \<and> wb t = wb s \<and> strstart_'' t = strstart_'' s \<and> lookahead_'' t = lookahead_'' s \<and>
     eofile_'' t = eofile_'' s \<and> block_start_'' t = block_start_'' s \<and> src_pos_'' t = src_pos_'' s \<and>
     match_start_'' t = match_start_'' s \<and> rsync_chunk_end_'' t = rsync_chunk_end_'' s)"

lemma df_ins_correct:
  fixes s :: lifted_globals
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and S2: "unat (strstart_'' s) + 2 < 65536"
    and ihs: "ins_h_'' s = upd_h (upd_h h (wb s (unat (strstart_'' s)))) (wb s (unat (strstart_'' s) + 1))"
  shows "df_ins \<bullet> s \<lbrace>\<lambda>r t. \<exists>hh. r = Result hh \<and> ins_post s hh t\<rbrace>"
proof -
  define S where "S = unat (strstart_'' s)"
  define H where "H = hsh s S"
  have u2: "uint ((2::32 word) + strstart_'' s) = int (S + 2)"
  proof -
    have "unat (strstart_'' s + 2) = S + 2"
      unfolding S_def by (rule unat_plus_num) (use S2 in \<open>simp add: S_def\<close>)
    then show ?thesis
      by (simp only: uint_nat add.commute)
  qed
  have v2: "IS_VALID(8 word) s (window_'' s +\<^sub>p int (S + 2))"
    by (rule v8[rule_format]) (use S2 in \<open>simp add: S_def\<close>)
  have Hc: "((ins_h_'' s << 5) xor UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p int (S + 2)))) && 0x7FFF = H"
  proof -
    have "((ins_h_'' s << 5) xor UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p int (S + 2)))) && 0x7FFF =
        upd_h (ins_h_'' s) (wb s (S + 2))"
      unfolding upd_h_def wb_def ..
    also have "\<dots> = upd_h (upd_h (upd_h h (wb s S)) (wb s (S + 1))) (wb s (S + 2))"
      unfolding ihs S_def ..
    also have "\<dots> = H"
      unfolding upd3_indep H_def hsh_def ..
    finally show ?thesis .
  qed
  have Hl: "unat H < 32768"
    unfolding H_def hsh_def by (rule hash3_lt)
  have uH: "uint ((0x8000::32 word) + H) = int (32768 + unat H)"
    using uint_add_small[of "0x8000" H] Hl by simp
  have uS: "uint (strstart_'' s && 0x7FFF) = int (S mod 32768)"
    unfolding S_def by (rule uint_and7fff)
  have vh: "IS_VALID(16 word) s (prev_'' s +\<^sub>p int (32768 + unat H))"
    by (rule v16[rule_format]) (use Hl in simp)
  have vp: "IS_VALID(16 word) s (prev_'' s +\<^sub>p int (S mod 32768))"
    by (rule v16[rule_format]) simp
  have ne: "prev_'' s +\<^sub>p int (S mod 32768) \<noteq> prev_'' s +\<^sub>p int (32768 + unat H)"
  proof -
    have "S mod 32768 \<noteq> 32768 + unat H"
    proof -
      have "S mod 32768 < 32768"
        by simp
      then show ?thesis
        by arith
    qed
    show ?thesis
    proof
      assume e: "prev_'' s +\<^sub>p int (S mod 32768) = prev_'' s +\<^sub>p int (32768 + unat H)"
      have "S mod 32768 = 32768 + unat H"
        by (rule ptr_add_inj16[OF e]) (use Hl in simp_all)
      then show False
        using \<open>S mod 32768 \<noteq> 32768 + unat H\<close> by simp
    qed
  qed
  have uSw: "unat (UCAST(32 \<rightarrow> 16) (strstart_'' s)) = S"
    using S2 unfolding S_def by (simp add: unat_ucast)
  show ?thesis
    unfolding df_ins_def
    apply runs_to_vcg
       apply (simp_all only: u2 Hc uH uS)
    subgoal by (rule v2)
    subgoal by (rule vh)
    subgoal by (rule vp)
    subgoal
    proof -
      define T where "T = heap_w16_update ((\<lambda>a. a(prev_'' s +\<^sub>p int (32768 + unat H) := UCAST(32 \<rightarrow> 16) (strstart_'' s))) \<circ>
          (\<lambda>a. a(prev_'' s +\<^sub>p int (S mod 32768) := heap_w16 s (prev_'' s +\<^sub>p int (32768 + unat H)))))
        (ins_h_''_update (\<lambda>a. ((a << 5) xor UCAST(8 \<rightarrow> 32) (heap_w8 s (window_'' s +\<^sub>p int (S + 2)))) && 0x7FFF) s)"
      have hT: "heap_w16 T = (heap_w16 s)(prev_'' s +\<^sub>p int (S mod 32768) := heap_w16 s (prev_'' s +\<^sub>p int (32768 + unat H)),
          prev_'' s +\<^sub>p int (32768 + unat H) := UCAST(32 \<rightarrow> 16) (strstart_'' s))"
        unfolding T_def by (simp add: fun_upd_def)
      have pvT: "\<forall>i < 65536. pv T i = (if i = 32768 + unat H then S else if i = S mod 32768 then pv s (32768 + unat H) else pv s i)"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 65536"
        have pT: "prev_'' T = prev_'' s"
          unfolding T_def by simp
        show "pv T i = (if i = 32768 + unat H then S else if i = S mod 32768 then pv s (32768 + unat H) else pv s i)"
        proof (cases "i = 32768 + unat H")
          case True
          then show ?thesis
            unfolding pv_def pT hT using uSw by simp
        next
          case False
          have n1: "prev_'' s +\<^sub>p int i \<noteq> prev_'' s +\<^sub>p int (32768 + unat H)"
          proof
            assume e: "prev_'' s +\<^sub>p int i = prev_'' s +\<^sub>p int (32768 + unat H)"
            have "i = 32768 + unat H"
              by (rule ptr_add_inj16[OF e]) (use i Hl in simp_all)
            then show False
              using False by simp
          qed
          show ?thesis
          proof (cases "i = S mod 32768")
            case True
            then show ?thesis
              unfolding pv_def pT hT using False n1 by simp
          next
            case F2: False
            have n2: "prev_'' s +\<^sub>p int i \<noteq> prev_'' s +\<^sub>p int (S mod 32768)"
            proof
              assume e: "prev_'' s +\<^sub>p int i = prev_'' s +\<^sub>p int (S mod 32768)"
              have "i = S mod 32768"
                by (rule ptr_add_inj16[OF e]) (use i in simp_all)
              then show False
                using F2 by simp
            qed
            show ?thesis
              unfolding pv_def pT hT using False F2 n1 n2 by simp
          qed
        qed
      qed
      have lzT: "lz_erase T = lz_erase s"
      proof (rule lz_erase_eqI)
        show "window_'' T = window_'' s" "prev_'' T = prev_'' s"
          unfolding T_def by simp_all
        show "\<And>p. \<not> in_win s p \<Longrightarrow> heap_w8 T p = heap_w8 s p"
          unfolding T_def by simp
        show "heap_w16 T p = heap_w16 s p" if "\<not> in_prev s p" for p
        proof -
          have a: "\<forall>j < 65536. p \<noteq> prev_'' s +\<^sub>p int j"
            using that unfolding in_prev_def by blast
          have "p \<noteq> prev_'' s +\<^sub>p int (S mod 32768)"
            by (rule a[rule_format]) simp
          moreover have "p \<noteq> prev_'' s +\<^sub>p int (32768 + unat H)"
            by (rule a[rule_format]) (use Hl in simp)
          ultimately have "p \<noteq> prev_'' s +\<^sub>p int (S mod 32768) \<and> p \<noteq> prev_'' s +\<^sub>p int (32768 + unat H)"
            by blast
          then show ?thesis
            unfolding hT by simp
        qed
        show "(fr_erase T)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
           match_start_'' := 0, ins_h_'' := 0\<rparr> =
           (fr_erase s)\<lparr>heap_w8 := heap_w8 s, heap_w16 := heap_w16 s, strstart_'' := 0, block_start_'' := 0,
           match_start_'' := 0, ins_h_'' := 0\<rparr>"
          unfolding T_def fr_erase_def by simp
        show "crc_'' T = crc_'' s" "bytes_in_'' T = bytes_in_'' s"
          unfolding T_def by simp_all
      qed
      have "ins_post s (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (32768 + unat H)))) T"
        unfolding ins_post_def Let_def S_def[symmetric] H_def[symmetric]
      proof (intro conjI)
        show "ins_h_'' T = H"
          unfolding T_def using Hc by simp
        show "unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (32768 + unat H)))) = pv s (32768 + unat H)"
          unfolding pv_def by (simp add: unat_ucast_up_simp)
      qed (use pvT lzT in \<open>simp_all add: T_def wb_def fun_eq_iff\<close>)
      then show ?thesis
        unfolding T_def .
    qed
    done
qed


definition cand :: "lifted_globals \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cand t I S p \<longleftrightarrow> p \<in> I \<and> 0 < p \<and> p < S \<and> S - p \<le> 32506 \<and> owner (insert S I) p \<and> hsh t p = hsh t S"

lemma cand_next:
  assumes ok: "ins_ok t (insert S I) (S + 1) E" and IS: "I \<subseteq> {..<S}" and S: "S \<le> 65274"
    and p: "cand t I S p"
    and lim: "unat (lm_limit t) < pv t (p mod 32768)" and St: "unat (strstart_'' t) = S"
  shows "cand t I S (pv t (p mod 32768))"
proof -
  have pI: "p \<in> I" and p0: "0 < p" and pS: "p < S" and pd: "S - p \<le> 32506" and ow: "owner (insert S I) p"
    and ph: "hsh t p = hsh t S"
    using p unfolding cand_def by blast+
  define q where "q = pv t (p mod 32768)"
  have J2: "\<forall>x \<in> insert S I. owner (insert S I) x \<longrightarrow> pv t (x mod 32768) \<noteq> 0 \<longrightarrow>
       pv t (x mod 32768) \<in> insert S I \<and> pv t (x mod 32768) < x \<and> hsh t (pv t (x mod 32768)) = hsh t x"
    using ok unfolding ins_ok_def by blast
  have q0: "0 < q"
    using lim unfolding q_def by simp
  have a: "q \<in> insert S I \<and> q < p \<and> hsh t q = hsh t p"
    using J2 pI ow q0 unfolding q_def by simp
  have ul: "unat (lm_limit t) = (if 32506 < S then S - 32506 else 0)"
  proof (cases "32506 < S")
    case True
    then have "(0x7EFA::32 word) < strstart_'' t" "(0x7EFA::32 word) \<le> strstart_'' t"
      using St by (simp_all add: word_less_nat_alt word_le_nat_alt)
    then show ?thesis
      unfolding lm_limit_def using True St by (simp add: unat_sub)
  next
    case False
    then have "\<not> (0x7EFA::32 word) < strstart_'' t"
      using St by (simp add: word_less_nat_alt)
    then show ?thesis
      unfolding lm_limit_def using False by simp
  qed
  have qd: "S - q \<le> 32506"
    using lim ul a pS unfolding q_def[symmetric] by (auto split: if_splits)
  have qI: "q \<in> I"
    using a pS by auto
  have owq: "owner (insert S I) q"
    unfolding owner_def
  proof (intro ballI impI)
    fix z
    assume z: "z \<in> insert S I" "q < z"
    have zS: "z \<le> S"
      using z IS by auto
    show "z mod 32768 \<noteq> q mod 32768"
    proof
      assume e: "z mod 32768 = q mod 32768"
      have "z = q + 32768 * ((z - q) div 32768)"
        using e z(2) by (metis add_diff_inverse_nat less_imp_le_nat mod_eq_dvd_iff_nat not_less dvd_mult_div_cancel)
      moreover have "0 < (z - q) div 32768"
      proof -
        have "32768 dvd (z - q)"
          using e z(2) by (simp add: mod_eq_dvd_iff_nat)
        moreover have "0 < z - q"
          using z(2) by simp
        ultimately show ?thesis
          by (metis dvd_div_eq_0_iff not_gr_zero zero_less_diff)
      qed
      ultimately have "q + 32768 \<le> z"
      proof -
        assume ze: "z = q + 32768 * ((z - q) div 32768)" and kp: "0 < (z - q) div 32768"
        have "32768 * 1 \<le> 32768 * ((z - q) div 32768)"
          using kp by (intro mult_le_mono2) simp
        then show ?thesis
          using ze by linarith
      qed
      then show False
        using zS qd by simp
    qed
  qed
  show ?thesis
    unfolding cand_def q_def[symmetric] using qI q0 a pS qd owq ph by auto
qed


lemma owner_near:
  assumes "\<forall>z \<in> J. z \<le> S" "S - p < 32768" "p \<le> S"
  shows "owner J p"
  unfolding owner_def
proof (intro ballI impI)
  fix z
  assume z: "z \<in> J" "p < z"
  have zS: "z \<le> S"
    using assms(1) z(1) by blast
  show "z mod 32768 \<noteq> p mod 32768"
  proof
    assume e: "z mod 32768 = p mod 32768"
    have d: "32768 dvd (z - p)"
      using e z(2) by (simp add: mod_eq_dvd_iff_nat)
    have "0 < z - p" "z - p < 32768"
      using z(2) zS assms(2,3) by simp_all
    then show False
      using d by (metis dvd_imp_le not_le)
  qed
qed

definition match_ok :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "match_ok t S L ml t' \<longleftrightarrow> (\<exists>ms. t' = match_start_''_update (\<lambda>_. ms) t) \<and>
     (3 \<le> unat ml \<longrightarrow> unat ml \<le> L \<and> unat ml \<le> 258 \<and>
       (let m = unat (match_start_'' t') in 0 < m \<and> m < S \<and> S - m \<le> 32506 \<and>
          (\<forall>k < unat ml. wb t (m + k) = wb t (S + k))))"

lemma df_match_correct:
  fixes t :: lifted_globals and hh ml :: "32 word"
  defines "S \<equiv> unat (strstart_'' t)" and "L \<equiv> unat (lookahead_'' t)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) t (prev_'' t +\<^sub>p int j)"
    and pl: "prev_length_'' t = 2" and ok: "ins_ok t (insert S I) (S + 1) E" and IS: "I \<subseteq> {..<S}"
    and hh: "hh \<noteq> 0 \<Longrightarrow> unat hh \<in> I \<and> hsh t (unat hh) = hsh t S" and ml: "unat ml < 3"
  shows "df_match hh ml \<bullet> t \<lbrace>\<lambda>r t'. \<exists>ml'. r = Result ml' \<and> match_ok t S L ml' t'\<rbrace>"
proof -
  define P where "P = cand t I S"
  have m0: "match_ok t S L ml t"
    unfolding match_ok_def using ml by (intro conjI exI[of _ "match_start_'' t"]) simp_all
  show ?thesis
    unfolding df_match_def
    apply runs_to_vcg
    subgoal premises c
    proof -
      have sS: "S \<le> 65274"
        using c(3) unfolding S_def by (simp add: word_le_nat_alt)
      have hI: "unat hh \<in> I" and hH: "hsh t (unat hh) = hsh t S"
        using hh c(1) by simp_all
      have hS: "unat hh < S"
        using hI IS by auto
      have dS: "S - unat hh \<le> 32506"
      proof -
        have le: "hh \<le> strstart_'' t"
          using hS unfolding S_def by (simp add: word_le_nat_alt)
        have "unat (strstart_'' t - hh) = S - unat hh"
          using unat_sub[OF le] unfolding S_def .
        then show ?thesis
          using c(2) by (simp add: word_le_nat_alt)
      qed
      have P0: "P (unat hh)"
        unfolding P_def cand_def
      proof (intro conjI)
        show "owner (insert S I) (unat hh)"
          by (rule owner_near) (use IS hS dS in auto)
      qed (use hI hS dS hH c(1) in \<open>simp_all add: unat_eq_zero[symmetric]\<close>)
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
        using pl by simp_all
      show ?thesis
        apply (rule runs_to_weaken[OF longest_match'_correct[OF v8 v16 sS' pl2 P0 Pc Pn]])
           apply assumption+
        subgoal premises q for r ta
        proof -
          obtain bl ms where r: "r = Result bl" and b0: "int (unat (prev_length_'' t)) \<le> bl" "bl \<le> 258"
            and ta: "ta = t\<lparr>match_start_'' := ms\<rparr>"
            and M0: "int (unat (prev_length_'' t)) < bl \<longrightarrow> lm_M t P bl ta"
            using q by blast
          have b: "2 \<le> bl" "bl \<le> 258"
            using b0 pl by simp_all
          have M: "lm_M t P bl ta"
            using M0 pl unfolding lm_M_def by auto
          define m where "m = unat (match_start_'' ta)"
          have mf: "0 < m \<and> m < S \<and> S - m \<le> 32506 \<and> (\<forall>k < nat bl. wb t (m + k) = wb t (S + k))" if b3: "3 \<le> bl"
          proof -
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
          have Lt: "lookahead_'' ta = lookahead_'' t" "match_start_'' ta = ms"
            unfolding ta by simp_all
          have mo: "match_ok t S L ml' ta" if ml': "unat ml' \<le> nat bl" "unat ml' \<le> L" for ml'
          proof -
            have "3 \<le> unat ml' \<Longrightarrow> unat ml' \<le> L \<and> unat ml' \<le> 258 \<and>
                (let m = unat (match_start_'' ta) in 0 < m \<and> m < S \<and> S - m \<le> 32506 \<and> (\<forall>k < unat ml'. wb t (m + k) = wb t (S + k)))"
            proof -
              assume m3: "3 \<le> unat ml'"
              then have "3 \<le> bl"
                using ml'(1) by linarith
              then show ?thesis
                using mf ml' b unfolding m_def Let_def by auto
            qed
            then show ?thesis
              unfolding match_ok_def using ta by blast
          qed
          show ?thesis
            unfolding r
            apply simp
            apply runs_to_vcg
            subgoal using mo[of "lookahead_'' ta"] uw Lt unfolding L_def by (simp add: word_less_nat_alt)
            subgoal using mo[of "word_of_int bl"] uw Lt unfolding L_def by (simp add: word_less_nat_alt not_less)
            done
        qed
        done
    qed
    subgoal using m0 .
    done
qed

end

end
