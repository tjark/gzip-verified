theory Zip
  imports Gzip.Zip_Deflate_Lazy Gzip.Gzip_Spec Gzip.Deflate_Size Zip_Rsync_Frame
begin

section \<open>The size of the compressed file\<close>

text \<open>
  The number of blocks that the compressor writes for \<open>n\<close> input bytes is at most \<open>zip_blocks rs n\<close>.
  Without \<open>--rsyncable\<close>, every block but the last holds at least 4096 input bytes. With \<open>--rsyncable\<close>
  (\<open>rs\<close>), a block can end after every input byte and can be followed by an empty block that pads the
  output to a byte boundary.
\<close>

definition zip_blocks :: "bool \<Rightarrow> nat \<Rightarrow> nat" where
  "zip_blocks rs n = (if rs then 2 * n else n div 4096) + 1"

text \<open>
  The gzip file that the compressor writes for \<open>n\<close> input bytes has at most \<open>zip_size rs n m\<close> bytes (\<open>rs\<close>: with \<open>--rsyncable\<close>),
  where \<open>m\<close> is the number of bytes that the file name takes in the header (0 without a name, otherwise
  its length plus 1 for the terminating zero): 10 bytes of header, the name, the DEFLATE stream
  (\<^const>\<open>deflate_bound\<close>: at most 4513 bits for each block and 48 bits for each input byte) and 8 bytes of
  trailer. The bound is far from tight; it only uses what the invariants of the compressor provide.
\<close>

definition zip_size :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "zip_size rs n m = 18 + m + deflate_bound (zip_blocks rs n) n"

text \<open>
  The same bound in terms of the arguments of \<open>zip\<close>: the value \<open>rs\<close> of the \<open>rsync\<close> flag, the input \<open>inp\<close>, and the
  name \<open>name\<close>, which is stored unless \<open>nm\<close> is \<open>NULL\<close>.
\<close>

definition zip_bound :: "'a::zero \<Rightarrow> byte list \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> nat" where
  "zip_bound rs inp nm name = zip_size (rs \<noteq> 0) (length inp) (if nm = NULL then 0 else length name + 1)"

lemma zip_blocks_ge:
  assumes "if rs then k \<le> 2 * n else 4096 * k \<le> n"
  shows "k + 1 \<le> zip_blocks rs n"
proof (cases rs)
  case False
  then have "4096 * k div 4096 \<le> n div 4096"
    using assms by (intro div_le_mono) simp
  then show ?thesis
    using False by (simp add: zip_blocks_def)
qed (use assms in \<open>simp add: zip_blocks_def\<close>)

lemma zip_blocks_mono: "n \<le> n' \<Longrightarrow> zip_blocks rs n \<le> zip_blocks rs n'"
  by (simp add: zip_blocks_def div_le_mono)

lemma zip_size_rs: "zip_size False n m \<le> zip_size rs n m"
proof -
  have "n div 4096 \<le> 2 * n"
    using div_le_dividend[of n 4096] by linarith
  then have "zip_blocks False n \<le> zip_blocks rs n"
    by (simp add: zip_blocks_def)
  then show ?thesis
    unfolding zip_size_def by (intro add_mono deflate_bound_mono order_refl)
qed

lemma zip_size_mono: "n \<le> n' \<Longrightarrow> m \<le> m' \<Longrightarrow> zip_size rs n m \<le> zip_size rs n' m'"
  unfolding zip_size_def by (intro add_mono deflate_bound_mono zip_blocks_mono order_refl)

text \<open>In closed form: without \<open>--rsyncable\<close>, the compressed file has at most 7 bytes for each input byte, plus the
  name and 583 bytes.\<close>

lemma zip_size_no_rsync: "zip_size False n m \<le> 7 * n + m + 583"
proof -
  have "4096 * (n div 4096) \<le> n"
    by simp
  then have "4513 * (n div 4096 + 1) + 48 * n + 7 \<le> 8 * (7 * n + 565) + 7"
    by simp
  then have "(4513 * (n div 4096 + 1) + 48 * n + 7) div 8 \<le> (8 * (7 * n + 565) + 7) div 8"
    by (rule div_le_mono)
  then show ?thesis
    by (simp add: zip_size_def zip_blocks_def deflate_bound_def)
qed

lemma zip_size_rsync: "zip_size True n m \<le> 1135 * n + m + 583"
proof -
  have "(4513 * (2 * n + 1) + 48 * n + 7) div 8 \<le> (8 * (1135 * n + 565) + 7) div 8"
    by (rule div_le_mono) simp
  then show ?thesis
    by (simp add: zip_size_def zip_blocks_def deflate_bound_def)
qed

text \<open>The closed forms for \<^const>\<open>zip_bound\<close>.\<close>

lemma zip_bound_no_rsync: "zip_bound 0 inp nm name \<le> 7 * length inp + length name + 584"
  using zip_size_no_rsync[of "length inp" 0] zip_size_no_rsync[of "length inp" "length name + 1"]
  by (simp add: zip_bound_def)

lemma zip_bound_rsync: "zip_bound rs inp nm name \<le> 1135 * length inp + length name + 584"
proof -
  have "zip_size (rs \<noteq> 0) (length inp) m \<le> 1135 * length inp + m + 583" for m
    using zip_size_rs[of "length inp" m True] zip_size_rsync[of "length inp" m] by (cases "rs = 0") simp_all
  from this[of 0] this[of "length name + 1"] show ?thesis
    by (simp add: zip_bound_def)
qed

context zip_pre
begin

section \<open>\<open>gzip_deflate\<close>: all compression levels\<close>

theorem gzip_deflate'_correct:
  fixes s :: lifted_globals and pl :: int
  assumes m: "mem_inv inp s" and sp0: "src_pos_'' s = 0" and b: "blk_st s" and ct: "cur_toks s = []"
    and o: "out_inv [] s" and pl: "1 \<le> pl" "pl \<le> 9" and rd: "rd_ok inp s"
    and rs: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
  shows "gzip_deflate' pl \<bullet> s \<lbrace>\<lambda>r t. (\<exists>x. r = Result x) \<and> df_res inp t \<and> dstc t = dstc s\<rbrace>"
proof -
  have ll: "unat (last_lit_'' s) = 0"
    using ct by (simp add: length_cur_toks[symmetric])
  show ?thesis
    unfolding gzip_deflate'_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF lm_init'_correct[OF m sp0 b ct o pl rd rs]])
    subgoal premises q for r4 t4
    proof -
      obtain off I where d4: "dfi0 inp off [] I t4" and ih4: "ih t4"
        and lc4: "262 \<le> unat (lookahead_'' t4) \<or> eofile_'' t4 \<noteq> 0" and ll4: "last_lit_'' t4 = last_lit_'' s"
        and do4: "dstc t4 = dstc s" and r4: "r4 = Result ()" and ce4: "rsync_chunk_end_'' t4 = 0xFFFFFFFF"
        using q by blast
      have ll4': "unat (last_lit_'' t4) < 32767" using ll4 ll by simp
      show ?thesis
        unfolding r4
        apply simp
        apply runs_to_vcg
        subgoal
          by (rule runs_to_weaken[OF deflate_fast'_correct[OF d4 ih4 lc4 ll4']]) (use do4 in auto)
        subgoal
          by (rule runs_to_weaken[OF deflate_lazy_correct[OF d4 ih4 lc4 ll4' ce4]]) (use do4 in auto)
        done
    qed
    done
qed

end

context gzip_all_global_addresses
begin

section \<open>The compressor \<open>zip\<close>\<close>

text \<open>Memory layout required by \<open>zip\<close>: the work area buffers, the input and the output are valid
  and pairwise disjoint, and a name to be stored (\<open>nm\<close> is not \<open>NULL\<close>), including its terminating zero,
  does not overlap the two buffers that \<open>zip\<close> writes to while it reads the name.\<close>

definition zip_mem :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow>
    gz_work_C ptr \<Rightarrow> bool" where
  "zip_mem s p inp nm name out cap work \<longleftrightarrow> (let W = heap_gz_work_C s work; ib = inbuf_C W; ob = outbuf_C W; db = d_buf_C W;
      wd = window_C W; pr = prev_C W in IS_VALID(gz_work_C) s work \<and>
     (\<forall>j < 65536. IS_VALID(8 word) s (wd +\<^sub>p int j)) \<and> (\<forall>j < 65536. IS_VALID(16 word) s (pr +\<^sub>p int j)) \<and>
     (\<forall>j < 65536. \<not> in_buf p (length inp) (wd +\<^sub>p int j)) \<and>
     (\<forall>j < 65536. \<not> in_buf ob 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf out (unat cap) (wd +\<^sub>p int j) \<and>
        \<not> in_buf ib 32768 (wd +\<^sub>p int j)) \<and>
     (\<forall>k < length inp. \<not> in_buf ob 32768 (p +\<^sub>p int k) \<and> \<not> in_buf out (unat cap) (p +\<^sub>p int k) \<and>
        \<not> in_buf ib 32768 (p +\<^sub>p int k)) \<and>
     (\<forall>j < 65536. \<forall>k < 32768. pr +\<^sub>p int j \<noteq> db +\<^sub>p int k) \<and>
     valid_buf s ob 32768 \<and> valid_buf s out (unat cap) \<and> (\<forall>j < 32768. \<not> in_buf out (unat cap) (ob +\<^sub>p int j)) \<and>
     (\<forall>k < 32768. IS_VALID(8 word) s (ib +\<^sub>p int k) \<and> \<not> in_buf ob 32768 (ib +\<^sub>p int k) \<and>
        \<not> in_buf out (unat cap) (ib +\<^sub>p int k)) \<and>
     (\<forall>k < 32768. IS_VALID(16 word) s (db +\<^sub>p int k)) \<and>
     (nm \<noteq> NULL \<longrightarrow> (\<forall>k \<le> length name. \<not> in_buf ob 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf out (unat cap) (nm +\<^sub>p int k))))"

text \<open>Without a name, the last condition holds trivially; \<open>zip_mem s p inp NULL []\<close> is the condition on the buffers alone.\<close>

lemma zip_mem_iff:
  "zip_mem s p inp nm name out cap work \<longleftrightarrow> zip_mem s p inp NULL [] out cap work \<and>
     (nm \<noteq> NULL \<longrightarrow> (\<forall>k \<le> length name. \<not> in_buf (outbuf_C (heap_gz_work_C s work)) 32768 (nm +\<^sub>p int k) \<and>
        \<not> in_buf out (unat cap) (nm +\<^sub>p int k)))"
  unfolding zip_mem_def Let_def by (simp only: simp_thms conj_assoc)

text \<open>The name stored in the header: a zero-terminated string at \<open>nm\<close>, whose bytes before the zero are \<open>name\<close>.\<close>

definition name_ok :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> bool" where
  "name_ok s nm name \<longleftrightarrow> (nm \<noteq> NULL \<longrightarrow> bytes_at s nm (name @ [0]) \<and> 0 \<notin> set name \<and>
     Suc (length name) < 2 ^ LENGTH(addr_bitsize))"

text \<open>The extra flags of the header: 4 for the fastest, 2 for the best compression.\<close>

definition xfl_of :: "32 signed word \<Rightarrow> byte" where
  "xfl_of lv = (if lv = 1 then 4 else if lv = 9 then 2 else 0)"

text \<open>The header that \<open>zip\<close> writes (see \<^const>\<open>gz_member\<close>).\<close>

definition zip_hdr :: "8 word ptr \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> byte \<Rightarrow> byte list" where
  "zip_hdr nm name stamp xfl = [0x1F, 0x8B, 8, if nm = NULL then 0 else 8] @ le32 (UCAST(addr_bitsize \<rightarrow> 32) stamp) @
     [xfl, 3] @ (if nm = NULL then [] else name @ [0])"

lemma PB_weak:
  fixes t :: lifted_globals
  assumes ob: "ob_ok ob t" and m: "omem_ok t" and fr: "oframe s0 t"
    and k: "\<And>t'. ob_ok (ob @ [C t]) t' \<Longrightarrow> omem_ok t' \<Longrightarrow> oframe s0 t' \<Longrightarrow> P (Result ()) t'"
  shows "PB C \<bullet> t \<lbrace>P\<rbrace>"
  by (rule runs_to_weaken[OF PB_correct[OF ob m]]) (use k omem_ok_oframe[OF m] oframe_trans[OF fr] in blast)

lemma PS_weak:
  fixes t :: lifted_globals
  assumes ob: "ob_ok ob t" and m: "omem_ok t" and fr: "oframe s0 t"
    and LH: "\<And>t'. oerase t' = oerase t \<Longrightarrow> L t' = L t \<and> H t' = H t"
    and k: "\<And>t'. ob_ok (ob @ [L t, H t]) t' \<Longrightarrow> omem_ok t' \<Longrightarrow> oframe s0 t' \<Longrightarrow> P (Result ()) t'"
  shows "PS L H \<bullet> t \<lbrace>P\<rbrace>"
  apply (rule runs_to_weaken[OF PS_correct[where s = t and ob = ob and L = L and H = H, OF ob m]])
  subgoal using LH by blast
  using k omem_ok_oframe[OF m] oframe_trans[OF fr] by auto

lemma PB_bind_weak:
  fixes t :: lifted_globals
  assumes ob: "ob_ok ob t" and m: "omem_ok t" and fr: "oframe s0 t"
    and k: "\<And>t'. ob_ok (ob @ [C t]) t' \<Longrightarrow> omem_ok t' \<Longrightarrow> oframe s0 t' \<Longrightarrow> g \<bullet> t' \<lbrace>Q\<rbrace>"
  shows "(do { PB C; g }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (rule runs_to_bind, rule PB_weak[OF ob m fr]) (use k in simp)

lemma PS_bind_weak:
  fixes t :: lifted_globals
  assumes ob: "ob_ok ob t" and m: "omem_ok t" and fr: "oframe s0 t"
    and LH: "\<And>t'. oerase t' = oerase t \<Longrightarrow> L t' = L t \<and> H t' = H t"
    and k: "\<And>t'. ob_ok (ob @ [L t, H t]) t' \<Longrightarrow> omem_ok t' \<Longrightarrow> oframe s0 t' \<Longrightarrow> g \<bullet> t' \<lbrace>Q\<rbrace>"
  shows "(do { ret \<leftarrow> PS L H; g }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (rule runs_to_bind, rule PS_weak[where L = L and H = H, OF ob m fr LH]) (use k in auto)

lemma updcrc_null_bind:
  "g \<bullet> (t\<lparr>crc_'' := 0\<rparr>) \<lbrace>Q\<rbrace> \<Longrightarrow> (do { ret \<leftarrow> updcrc' NULL 0; g }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (rule runs_to_bind, rule runs_to_weaken[OF updcrc'_correct[where p = NULL and n = 0 and s = t]]) simp_all

lemma bi_init_bind:
  "g \<bullet> (t\<lparr>bi_buf_'' := 0, bi_valid_'' := 0\<rparr>) \<lbrace>Q\<rbrace> \<Longrightarrow>
   (do { ret \<leftarrow> do { v \<leftarrow> modify (bi_buf_''_update (\<lambda>old. 0)); modify (bi_valid_''_update (\<lambda>old. 0)) }; g }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (simp add: runs_to_iff)

lemma ct_init_bind:
  assumes "etabs_ok t" "descs_ok t" "ct_ready t"
    and "\<And>t'. ct_erase t' = ct_erase t \<Longrightarrow> tables_ok t' \<Longrightarrow> static_ok t' \<Longrightarrow> descs_ok t' \<Longrightarrow> blk_init t' \<Longrightarrow>
      compressed_len_'' t' = 0 \<Longrightarrow> g \<bullet> t' \<lbrace>Q\<rbrace>"
  shows "(do { ret \<leftarrow> ct_init'; g }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (rule runs_to_bind, rule runs_to_weaken[OF ct_init'_correct[OF assms(1-3)]]) (use assms(4) in auto)

lemma gets_bind:
  "g (f t) \<bullet> t \<lbrace>Q\<rbrace> \<Longrightarrow> (do { x \<leftarrow> gets f; g x }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (simp add: runs_to_iff)

lemma flush_bind:
  assumes "obr ob t" "omem_ok t"
    and "\<And>t'. ob_ok ob t' \<Longrightarrow> outcnt_'' t' = 0 \<Longrightarrow> oframe t t' \<Longrightarrow> g \<bullet> t' \<lbrace>Q\<rbrace>"
  shows "(do { ret \<leftarrow> flush_outbuf'; g }) \<bullet> t \<lbrace>Q\<rbrace>"
  by (rule runs_to_bind, rule runs_to_weaken[OF flush_outbuf'_correct[OF assms(1,2)]]) (use assms(3) in auto)

lemma res_cont: "P \<Longrightarrow> (\<forall>v. Result u = Result v \<longrightarrow> P) \<and> (\<forall>e. Result u = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow> Q e)"
  by simp

lemma ob_obr: "ob_ok ob t \<Longrightarrow> obr ob t"
  by (simp add: ob_ok_def)

lemma return_runs: "Q (Result v) t \<Longrightarrow> return v \<bullet> t \<lbrace>Q\<rbrace>"
  by (simp add: runs_to_iff)

text \<open>Fields that producing output leaves unchanged.\<close>

lemma oerase_keep:
  assumes "oerase t = oerase s" "\<And>y. f (oerase y) = f y"
  shows "f t = f s"
  using arg_cong[OF assms(1), of f] assms(2) by simp

lemma oframe_heap:
  "oframe s t \<Longrightarrow> \<not> in_buf (outbuf_'' s) 32768 q \<Longrightarrow> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) q \<Longrightarrow>
   heap_w8 t q = heap_w8 s q"
  unfolding oframe_def by blast

lemma mask_consts: "(0xFF :: 'a::len word) = mask 8" "(0xFFFF :: 'a::len word) = mask 16"
  by (simp_all add: mask_eq_exp_minus_1)

text \<open>The bytes of \<open>put_long\<close>: the low 32 bits, least significant byte first.\<close>

lemma put_long_le32:
  fixes v :: ulg
  shows "[UCAST(addr_bitsize \<rightarrow> 8) ((v && 0xFFFF) && 0xFF),
      SCAST(32 signed \<rightarrow> 8) (UCAST(16 \<rightarrow> 32 signed) (UCAST(addr_bitsize \<rightarrow> 16) (v && 0xFFFF)) >> 8),
      UCAST(addr_bitsize \<rightarrow> 8) ((v >> 16) && 0xFF),
      SCAST(32 signed \<rightarrow> 8) (UCAST(16 \<rightarrow> 32 signed) (UCAST(addr_bitsize \<rightarrow> 16) (v >> 16)) >> 8)] =
    le32 (UCAST(addr_bitsize \<rightarrow> 32) v)"
  unfolding le32_def
  by (simp add: upt_conv_Cons mask_consts; intro conjI; rule bit_word_eqI; auto simp: bit_simps)

text \<open>\<open>put_long (getcrc ())\<close> reads the CRC for each byte (gzip.h's \<open>put_long\<close>).\<close>

lemma gets_crc_inline:
  fixes K :: "('a, lifted_globals) res_monad" and G :: "lifted_globals \<Rightarrow> bool"
    and P :: "lifted_globals \<Rightarrow> 8 word ptr" and f :: "ulg \<Rightarrow> 8 word"
  shows "do { r \<leftarrow> gets getcrc'; guard G; modify (\<lambda>s. heap_w8_update (\<lambda>a. a(P s := f r)) s); K } =
   do { guard G; modify (\<lambda>s. heap_w8_update (\<lambda>a. a(P s := f (getcrc' s))) s); K }"
  by (rule spec_monad_eqI) (simp add: runs_to_iff)

lemma gets_crc_PB:
  fixes K :: "('a, lifted_globals) res_monad" and f :: "ulg \<Rightarrow> 8 word"
  shows "do { r \<leftarrow> gets getcrc'; PB (\<lambda>s. f r); K } = do { PB (\<lambda>s. f (getcrc' s)); K }"
    "do { r \<leftarrow> gets getcrc'; PB (\<lambda>s. f r) } = PB (\<lambda>s. f (getcrc' s))"
  by (rule spec_monad_eqI; simp add: PB_def runs_to_iff)+

text \<open>A guarded \<open>put_byte\<close> of a byte that is read from memory.\<close>

lemma fast_slow: "SCAST(32 signed \<rightarrow> 16) (4 :: 32 signed word) = 4" "SCAST(32 signed \<rightarrow> 16) (2 :: 32 signed word) = 2"
  by (simp_all add: scast_def)

lemma hw8_self: "heap_w8_update (\<lambda>a. a(x := a q)) u = heap_w8_update (\<lambda>a. a(x := heap_w8 u q)) u"
  by (cases u) simp

lemma guard_PB_mem:
  fixes q :: "8 word ptr" and K :: "('a, lifted_globals) res_monad"
  shows "((do { guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s))); guard V;
         modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a q)) s);
         modify (outcnt_''_update (\<lambda>a. a + 1));
         ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
         K }) \<bullet> u \<lbrace>Q\<rbrace>) \<longleftrightarrow> (V u \<and> ((do { PB (\<lambda>s. heap_w8 u q); K }) \<bullet> u \<lbrace>Q\<rbrace>))"
  by (auto simp add: PB_def runs_to_iff bind_assoc hw8_self)

text \<open>Writing the name and its terminating zero: Gzip's
  \<open>do { put_byte (*p); } while (*p++);\<close>\<close>

lemma name_loop:
  fixes t :: lifted_globals and nm :: "8 word ptr"
  assumes bnm: "bn = (nm = NULL)" and ob: "ob_ok ob t" and m: "omem_ok t"
    and nmv: "nm \<noteq> NULL \<Longrightarrow> bytes_at t nm (name @ [0]) \<and> 0 \<notin> set name \<and>
      Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and> (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' t) 32768 (nm +\<^sub>p int k) \<and>
         \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (nm +\<^sub>p int k))"
  shows "unless bn
     (do { guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
           guard (\<lambda>s. IS_VALID(8 word) s nm);
           modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a nm)) s);
           modify (outcnt_''_update (\<lambda>a. a + 1));
           ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
           p \<leftarrow> whileLoop (\<lambda>p s. heap_w8 s p \<noteq> 0)
             (\<lambda>p. do {
                guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
                guard (\<lambda>s. IS_VALID(8 word) s (p +\<^sub>p 1));
                modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a (p +\<^sub>p 1))) s);
                modify (outcnt_''_update (\<lambda>a. a + 1));
                ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
                return (p +\<^sub>p 1)
              })
             nm;
           skip
         }) \<bullet> t
    \<lbrace>\<lambda>r t'. r = Result () \<and> ob_ok (ob @ (if nm = NULL then [] else name @ [0])) t' \<and> omem_ok t' \<and> oframe t t'\<rbrace>"
proof (cases "nm = NULL")
  case True
  then show ?thesis
    using ob m bnm by (simp add: runs_to_iff)
next
  case False
  define nb where "nb = name @ [0]"
  have bt: "bytes_at t nm nb" and z: "0 \<notin> set name"
    and dj: "\<forall>k \<le> length name. \<not> in_buf (outbuf_'' t) 32768 (nm +\<^sub>p int k) \<and>
         \<not> in_buf (dst_'' t) (unat (dst_cap_'' t)) (nm +\<^sub>p int k)"
    using nmv False unfolding nb_def by blast+
  have nbj: "nb ! j = 0 \<longleftrightarrow> j = length name" if "j \<le> length name" for j
    using that z unfolding nb_def by (cases "j = length name") (auto simp: nth_append, metis le_neq_implies_less nth_mem)
  have hv: "IS_VALID(8 word) u (nm +\<^sub>p int j) \<and> heap_w8 u (nm +\<^sub>p int j) = nb ! j"
    if fr: "oframe t u" and j: "j \<le> length name" for u j
  proof -
    have "IS_VALID(8 word) t (nm +\<^sub>p int j) \<and> heap_w8 t (nm +\<^sub>p int j) = nb ! j"
      using bt j unfolding bytes_at_def nb_def by simp
    moreover have "IS_VALID(8 word) u (nm +\<^sub>p int j) = IS_VALID(8 word) t (nm +\<^sub>p int j)"
      using oerase_sel(4)[of u t] fr unfolding oframe_def by blast
    moreover have "heap_w8 u (nm +\<^sub>p int j) = heap_w8 t (nm +\<^sub>p int j)"
      using oframe_heap[OF fr] dj j by blast
    ultimately show ?thesis
      by simp
  qed
  have step: "(do { PB (\<lambda>s. nb ! j); K }) \<bullet> u \<lbrace>Q\<rbrace>"
    if "ob_ok (ob @ take j nb) u" "omem_ok u" "oframe t u" "j < length nb"
      "\<And>u'. ob_ok (ob @ take (Suc j) nb) u' \<Longrightarrow> omem_ok u' \<Longrightarrow> oframe t u' \<Longrightarrow> K \<bullet> u' \<lbrace>Q\<rbrace>" for u j K Q
  proof -
    have tk: "take j nb @ [nb ! j] = take (Suc j) nb"
      using that(4) by (simp add: take_Suc_conv_app_nth)
    show ?thesis
      apply (rule runs_to_bind)
      apply (rule PB_weak[OF that(1-3)])
      using that(5) tk by (simp add: runs_to_iff)
  qed
  have len: "Suc (length name) < 2 ^ LENGTH(addr_bitsize)"
    using nmv False by blast
  have pv: "unat (ptr_val (nm +\<^sub>p int j) - ptr_val nm) = j" if "j \<le> Suc (length name)" for j
  proof -
    have "ptr_val (nm +\<^sub>p int j) - ptr_val nm = word_of_nat j"
      by (simp add: ptr_add_def)
    moreover have "j < 2 ^ LENGTH(addr_bitsize)"
      using that len by linarith
    ultimately show ?thesis
      by (simp add: unat_of_nat_eq)
  qed
  have pa: "nm +\<^sub>p int j +\<^sub>p 1 = nm +\<^sub>p int (Suc j)" for j
    using ptr_add_add8[of nm "int j" 1] by (simp add: add.commute)
  define I where "I = (\<lambda>(q :: 8 word ptr) (u :: lifted_globals). \<exists>j \<le> length name.
    q = nm +\<^sub>p int j \<and> ob_ok (ob @ take (Suc j) nb) u \<and> omem_ok u \<and> oframe t u)"
  define W where "W = whileLoop (\<lambda>p s. heap_w8 s p \<noteq> 0)
             (\<lambda>p. do {
                guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
                guard (\<lambda>s. IS_VALID(8 word) s (p +\<^sub>p 1));
                modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := a (p +\<^sub>p 1))) s);
                modify (outcnt_''_update (\<lambda>a. a + 1));
                ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
                return (p +\<^sub>p 1)
              })"
  have loop: "W nm \<bullet> u \<lbrace>\<lambda>r u'. \<exists>v. r = Result v \<and> ob_ok (ob @ nb) u' \<and> omem_ok u' \<and> oframe t u'\<rbrace>"
    if "ob_ok (ob @ take (Suc 0) nb) u" "omem_ok u" "oframe t u" for u
    unfolding W_def
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>(q, u). Suc (length nb) - unat (ptr_val q - ptr_val nm))"])
    subgoal by simp
    subgoal unfolding I_def using that by (intro exI[of _ 0]) simp
    subgoal for q u'
    proof -
      assume "I q u'" and c0: "\<not> heap_w8 u' q \<noteq> 0"
      then obtain j where j: "j \<le> length name" "q = nm +\<^sub>p int j" "ob_ok (ob @ take (Suc j) nb) u'" "omem_ok u'" "oframe t u'"
        unfolding I_def by blast
      have "j = length name"
        using c0 j(1,2) nbj hv[OF j(5) j(1)] by simp
      then show ?thesis
        using j by (simp add: nb_def)
    qed
    subgoal for q u'
    proof -
      assume "I q u'" and c1: "heap_w8 u' q \<noteq> 0"
      then obtain j where j: "j \<le> length name" "q = nm +\<^sub>p int j"
        "ob_ok (ob @ take (Suc j) nb) u'" "omem_ok u'" "oframe t u'"
        unfolding I_def by blast
      have jl: "j < length name"
        using c1 j(1,2) nbj hv[OF j(5) j(1)] by (cases "j = length name") auto
      note H = hv[OF j(5), of "Suc j"]
      show ?thesis
        apply (subst guard_PB_mem)
        apply (intro conjI)
        subgoal using H jl j(2) pa[of j] by simp
        apply (subgoal_tac "heap_w8 u' (q +\<^sub>p 1) = nb ! Suc j")
         prefer 2 subgoal using H jl j(2) pa[of j] by simp
        apply (simp only:)
        apply (rule step[of "Suc j"])
        subgoal using j(3) by simp
        subgoal by (rule j(4))
        subgoal by (rule j(5))
        subgoal using jl by (simp add: nb_def)
        subgoal premises r for u''
          apply (simp add: runs_to_iff)
          unfolding I_def using r jl j(2) pv[of j] pv[of "Suc j"] pa[of j]
          by (auto intro!: exI[of _ "Suc j"] simp: nb_def)
        done
    qed
    done
  show ?thesis
    unfolding bnm False if_False when_def
    apply (subst runs_to_condition_iff)
    apply (simp only: False simp_thms if_True if_False)
    apply (subst guard_PB_mem)
    apply (intro conjI)
    subgoal using hv[OF oframe_refl, of 0] by simp
    apply (subgoal_tac "heap_w8 t nm = nb ! 0")
     prefer 2 subgoal using hv[OF oframe_refl, of 0] by simp
    apply (simp only:)
    apply (rule step[of 0])
    subgoal using ob by simp
    subgoal by (rule m)
    subgoal by simp
    subgoal by (simp add: nb_def)
    subgoal premises p for u
      apply (fold W_def)
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF loop[OF p(2,3,4)]])
      by (auto simp: runs_to_iff nb_def)
    done
qed

lemma cond3:
  "condition c (return a) (condition d (return b) (return e)) = gets (\<lambda>s. if c s then a else if d s then b else e)"
  by (rule spec_monad_eqI) (simp add: runs_to_iff)

lemma ucast_scast_bytes_in:
  fixes b :: "64 signed word"
  shows "UCAST(addr_bitsize \<rightarrow> 32) (SCAST(64 signed \<rightarrow> addr_bitsize) b) = word_of_int (sint b)"
  by (rule bit_word_eqI) (auto simp: bit_simps)

text \<open>The fields that neither output nor \<open>ct_init\<close> change.\<close>

definition cf :: "lifted_globals \<Rightarrow> _" where
  "cf y = ((window_'' y, prev_'' y, src_'' y, src_len_'' y, src_pos_'' y, inbuf_'' y, d_buf_'' y, outbuf_'' y,
     dst_'' y, dst_cap_'' y, level_'' y, bytes_in_'' y),
     (heap_w16 y, heap_w32 y, \<lambda>p. IS_VALID(8 word) y p, \<lambda>p. IS_VALID(16 word) y p, \<lambda>p. IS_VALID(32 word) y p, rsync_'' y))"

lemma cf_oerase [simp]: "cf (oerase y) = cf y"
  by (simp add: cf_def oerase_def)

lemma cf_ct_erase [simp]: "cf (ct_erase y) = cf y"
  by (simp add: cf_def ct_erase_def)

lemma cf_oframe: "oframe s t \<Longrightarrow> cf t = cf s"
  unfolding oframe_def using oerase_keep[of t s cf] by simp

lemma cf_ct:
  assumes "ct_erase t = ct_erase s"
  shows "cf t = cf s"
proof -
  have "cf (ct_erase t) = cf (ct_erase s)"
    by (simp only: assms)
  then show ?thesis
    by (simp only: cf_ct_erase)
qed

lemma cf_sel:
  assumes "cf t = cf s"
  shows "window_'' t = window_'' s" "prev_'' t = prev_'' s" "src_'' t = src_'' s" "src_len_'' t = src_len_'' s"
    "src_pos_'' t = src_pos_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s"
    "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s" "level_'' t = level_'' s" "bytes_in_'' t = bytes_in_'' s"
    "heap_w16 t = heap_w16 s" "heap_w32 t = heap_w32 s" "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p" "IS_VALID(32 word) t = IS_VALID(32 word) s"
    "rsync_'' t = rsync_'' s"
  using assms by (simp_all add: cf_def fun_eq_iff)

lemma nmv_oframe:
  assumes fr: "oframe a b"
    and nv: "nm \<noteq> NULL \<Longrightarrow> bytes_at a nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
      (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' a) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' a) (unat (dst_cap_'' a)) (nm +\<^sub>p int k))"
  shows "nm \<noteq> NULL \<Longrightarrow> bytes_at b nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
      (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' b) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' b) (unat (dst_cap_'' b)) (nm +\<^sub>p int k))"
proof -
  assume nn: "nm \<noteq> NULL"
  note C = cf_sel[OF cf_oframe[OF fr]]
  have "bytes_at b nm (name @ [0])"
    unfolding bytes_at_def
  proof (intro allI impI)
    fix j assume j: "j < length (name @ [0])"
    have "IS_VALID(8 word) a (nm +\<^sub>p int j) \<and> heap_w8 a (nm +\<^sub>p int j) = (name @ [0]) ! j"
      using nv nn j unfolding bytes_at_def by blast
    moreover have "heap_w8 b (nm +\<^sub>p int j) = heap_w8 a (nm +\<^sub>p int j)"
      using oframe_heap[OF fr] nv nn j by simp
    ultimately show "IS_VALID(8 word) b (nm +\<^sub>p int j) \<and> heap_w8 b (nm +\<^sub>p int j) = (name @ [0]) ! j"
      using C(15) by simp
  qed
  then show ?thesis
    using nv nn C by simp
qed

lemma oframe_ct:
  assumes fr: "oframe s t"
  shows "etabs_ok t = etabs_ok s" "descs_ok t = descs_ok s" "ct_ready t = ct_ready s" "tables_ok t = tables_ok s"
    "static_ok t = static_ok s" "blk_init t = blk_init s" "compressed_len_'' t = compressed_len_'' s"
    "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s" "crc_'' t = crc_'' s" "bytes_in_'' t = bytes_in_'' s"
proof -
  have e: "oerase t = oerase s"
    using fr unfolding oframe_def by blast
  show "etabs_ok t = etabs_ok s"
    using cf_sel(14,17)[OF cf_oframe[OF fr]] by (rule etabs_ok_cong)
  show "descs_ok t = descs_ok s"
    by (rule oerase_keep[OF e]) (simp add: descs_ok_def oerase_def)
  show "ct_ready t = ct_ready s"
    by (rule oerase_keep[OF e]) (simp add: ct_ready_def tables_ok_def static_ok_def blk_init_def oerase_def)
  show "tables_ok t = tables_ok s"
    by (rule oerase_keep[OF e]) (simp add: tables_ok_def oerase_def)
  show "static_ok t = static_ok s"
    by (rule oerase_keep[OF e]) (simp add: static_ok_def oerase_def)
  show "blk_init t = blk_init s"
    by (rule oerase_keep[OF e]) (simp add: blk_init_def oerase_def)
  show "compressed_len_'' t = compressed_len_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s"
    "crc_'' t = crc_'' s" "bytes_in_'' t = bytes_in_'' s"
    by (rule oerase_keep[OF e], simp add: oerase_def)+
qed

lemma oerase_bytes_in: "oerase t' = oerase t \<Longrightarrow> bytes_in_'' t' = bytes_in_'' t"
  by (rule oerase_keep) (simp_all add: oerase_def)

lemma oerase_crc: "oerase t' = oerase t \<Longrightarrow> crc_'' t' = crc_'' t"
  by (rule oerase_keep) (simp_all add: oerase_def)

text \<open>The output fields, which \<open>ct_init\<close> does not change.\<close>

definition gf :: "lifted_globals \<Rightarrow> _" where
  "gf y = (crc_'' y, bi_buf_'' y, bi_valid_'' y, heap_w8 y, outcnt_'' y, gz_dst_len_'' y, gz_dst_overflow_'' y)"

lemma gf_ct:
  assumes "ct_erase t = ct_erase s"
  shows "crc_'' t = crc_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s" "heap_w8 t = heap_w8 s"
    "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
proof -
  have "gf (ct_erase t) = gf (ct_erase s)"
    by (simp only: assms)
  then have "gf t = gf s"
    by (simp add: gf_def ct_erase_def)
  then show "crc_'' t = crc_'' s" "bi_buf_'' t = bi_buf_'' s" "bi_valid_'' t = bi_valid_'' s" "heap_w8 t = heap_w8 s"
    "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s" "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
    by (simp_all add: gf_def)
qed

lemma ob_ok_cong:
  assumes "cf t = cf s" "heap_w8 t = heap_w8 s" "outcnt_'' t = outcnt_'' s" "gz_dst_len_'' t = gz_dst_len_'' s"
    "gz_dst_overflow_'' t = gz_dst_overflow_'' s"
  shows "ob_ok ob t = ob_ok ob s" "omem_ok t = omem_ok s"
  using assms cf_sel[OF assms(1)] by (simp_all add: ob_ok_def obr_def dst_hold_def omem_ok_def valid_buf_def)

end

context zip_pre
begin

lemma mem_inv_frame:
  assumes m: "mem_inv inp s" and c: "cf t = cf s" and om: "omem_ok t"
    and h: "\<forall>k < length inp. heap_w8 t (src_'' s +\<^sub>p int k) = heap_w8 s (src_'' s +\<^sub>p int k)"
  shows "mem_inv inp t"
proof -
  note C = cf_sel[OF c]
  have "bytes_at t (src_'' t) inp"
    using m h C unfolding mem_inv_def bytes_at_def by auto
  moreover have "buf_mem t = buf_mem s"
    using C unfolding buf_mem_def by (simp add: omem_ok_def)
  ultimately show ?thesis
    using m om C unfolding mem_inv_def by (simp add: omem_ok_def)
qed

lemma mem_inv_oframe:
  assumes m: "mem_inv inp s" and fr: "oframe s t"
  shows "mem_inv inp t"
proof (rule mem_inv_frame[OF m cf_oframe[OF fr] omem_ok_oframe[OF _ fr]])
  show "omem_ok s"
    using m unfolding mem_inv_def by blast
  have "\<forall>k < length inp. \<not> in_buf (outbuf_'' s) 32768 (src_'' s +\<^sub>p int k) \<and>
      \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (src_'' s +\<^sub>p int k)"
    using m unfolding mem_inv_def by blast
  then show "\<forall>k < length inp. heap_w8 t (src_'' s +\<^sub>p int k) = heap_w8 s (src_'' s +\<^sub>p int k)"
    using oframe_heap[OF fr] by blast
qed

theorem zip'_correct_pre:
  fixes s :: lifted_globals and p out nm :: "8 word ptr" and n cap stamp :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and rsi: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
    and mem: "zip_mem s p inp nm name out cap work" and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9" and nmo: "name_ok s nm name"
    and hp: "pre = zip_hdr nm name stamp (xfl_of (level_'' s))"
  shows "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>ds c bl pad. bl \<noteq> [] \<and> (\<forall>b\<in>set bl. blk_ok b) \<and>
    bytes_bits ds = blocks_bits 0 bl @ pad \<and> length pad < 8 \<and> lz_decode (concat (map blk_toks bl)) [] = Some inp \<and>
    crc_of c inp \<and>
    outfacts (pre @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) c) @ le32 (word_of_nat (length inp))) out cap t \<and>
    length bl \<le> zip_blocks (rsync_'' t \<noteq> 0) (length inp))\<rbrace>"
proof -
  define W where "W = heap_gz_work_C s work"
  define s1 where "s1 = s\<lparr>inbuf_'' := inbuf_C W, outbuf_'' := outbuf_C W, d_buf_'' := d_buf_C W, window_'' := window_C W,
    prev_'' := prev_C W, src_'' := p, src_len_'' := n, src_pos_'' := 0, dst_'' := out, dst_cap_'' := cap, gz_dst_len_'' := 0,
    gz_dst_overflow_'' := 0, outcnt_'' := 0, bytes_in_'' := 0\<rparr>"
  define flg :: byte where "flg = (if nm \<noteq> NULL then 8 else 0)"
  define xfl where "xfl = xfl_of (level_'' s)"
  define nb where "nb = (if nm = NULL then [] else name @ [0])"
  define H1 where "H1 = [0x1F, 0x8B, 8, flg] @ le32 (UCAST(addr_bitsize \<rightarrow> 32) stamp)"
  have pre: "pre = H1 @ [xfl, 3] @ nb"
    unfolding hp zip_hdr_def H1_def xfl_def nb_def flg_def by simp
  note mem0 = zip_mem_iff[THEN iffD1, OF mem, THEN conjunct1] and nmd = zip_mem_iff[THEN iffD1, OF mem, THEN conjunct2]
  have wv: "IS_VALID(gz_work_C) s work"
    using mem0 unfolding zip_mem_def Let_def by simp
  have m1: "mem_inv inp s1"
    using mem0 src sz unfolding zip_mem_def Let_def W_def[symmetric] mem_inv_def omem_ok_def buf_mem_def s1_def bytes_at_def
      valid_buf_def
    by simp
  have om1: "omem_ok s1"
    using m1 unfolding mem_inv_def by blast
  have ob1: "ob_ok [] s1"
    unfolding ob_ok_def obr_def dst_hold_def s1_def by simp
  have et1: "etabs_ok s1"
    by (rule etabs_ok_cong[THEN iffD2, OF _ _ et]) (simp_all add: s1_def)
  have ds1: "descs_ok s1"
    using ds unfolding descs_ok_def s1_def by simp
  have cr1: "ct_ready s1"
  proof -
    have "tables_ok s1 = tables_ok s" "static_ok s1 = static_ok s" "blk_init s1 = blk_init s"
        "trees_'' s1 = trees_'' s"
      by (simp_all add: tables_ok_def static_ok_def blk_init_def s1_def)
    then show ?thesis
      using cr unfolding ct_ready_def by simp
  qed
  have nm1: "nm \<noteq> NULL \<Longrightarrow> bytes_at s1 nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
      (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' s1) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' s1) (unat (dst_cap_'' s1)) (nm +\<^sub>p int k))"
    using nmo nmd unfolding name_ok_def s1_def W_def bytes_at_def by simp
  show ?thesis
    unfolding zip'_def bi_init'_def cond3
    apply (simp only: gets_crc_inline gets_crc_PB PB_bind PS_bind PB_def[symmetric] PS_def[symmetric] return_bind)
    apply runs_to_vcg
    subgoal by (rule wv)
    apply (fold W_def)
    apply (fold s1_def)
    apply (rule PB_weak[OF ob1 om1 oframe_refl])
    apply (simp only: case_exception_or_result_Result)
    apply (rule PB_bind_weak, assumption+)
    apply (rule PB_bind_weak, assumption+)
    apply (rule PB_bind_weak, assumption+)
    apply (rule PS_bind_weak, assumption+, simp)
    apply (rule PS_bind_weak, assumption+, simp)
    subgoal premises pA for t1 t2 t3 t4 t5 tA
    proof -
      have frA: "oframe s1 tA" and omA: "omem_ok tA"
        using pA by blast+
      have nmc: "nm = NULL \<or> nm \<noteq> NULL"
        by blast
      have obA: "ob_ok H1 tA"
        using pA unfolding H1_def flg_def put_long_le32[symmetric] by simp
      note OA = oframe_ct[OF frA]
      note CA = cf_oframe[OF frA]
      have nmA: "nm \<noteq> NULL \<Longrightarrow> bytes_at tA nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
          (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' tA) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' tA) (unat (dst_cap_'' tA)) (nm +\<^sub>p int k))"
        by (rule nmv_oframe[OF frA nm1])
      have mA: "mem_inv inp tA"
        by (rule mem_inv_oframe[OF m1 frA])
      define tB where "tB = tA\<lparr>crc_'' := 0, bi_buf_'' := 0, bi_valid_'' := 0\<rparr>"
      have cfB: "cf tB = cf s1"
        using CA by (simp add: tB_def cf_def)
      show ?thesis
        apply (rule updcrc_null_bind)
        apply (rule bi_init_bind)
        apply (fold tB_def)
        apply (rule ct_init_bind)
        subgoal using OA(1) et1 etabs_ok_cong[of tB tA] by (simp add: tB_def)
        subgoal
        proof -
          have "descs_ok tB = descs_ok tA"
            unfolding tB_def descs_ok_def by simp
          then show ?thesis
            using OA(2) ds1 by simp
        qed
        subgoal
        proof -
          have "ct_ready tB = ct_ready tA"
            unfolding tB_def ct_ready_def tables_ok_def static_ok_def blk_init_def by simp
          then show ?thesis
            using OA(3) cr1 by simp
        qed
        subgoal premises pC for tC
        proof -
          note G = gf_ct[OF pC(1)]
          have cfC: "cf tC = cf s1"
            using cf_ct[OF pC(1)] cfB by simp
          have cfCA: "cf tC = cf tA"
            using cfC CA by simp
          have hC: "heap_w8 tC = heap_w8 tA"
            using G(4) by (simp add: tB_def)
          have gC: "outcnt_'' tC = outcnt_'' tA" "gz_dst_len_'' tC = gz_dst_len_'' tA"
            "gz_dst_overflow_'' tC = gz_dst_overflow_'' tA"
            using G(5-7) by (simp_all add: tB_def)
          have obC: "ob_ok H1 tC" and omC: "omem_ok tC"
            using ob_ok_cong[OF cfCA hC gC] obA omA by simp_all
          have bzC: "crc_'' tC = 0" "bi_buf_'' tC = 0" "bi_valid_'' tC = 0"
            using G(1-3) by (simp_all add: tB_def)
          have mC: "mem_inv inp tC"
            by (rule mem_inv_frame[OF mA cfCA omC]) (simp add: hC)
          note CC = cf_sel[OF cfC]
          have nmC: "nm \<noteq> NULL \<Longrightarrow> bytes_at tC nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
              (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' tC) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' tC) (unat (dst_cap_'' tC)) (nm +\<^sub>p int k))"
            using nmA cf_sel[OF cfCA] hC unfolding bytes_at_def by simp
          have lvC: "level_'' tC = level_'' s"
            using CC(11) by (simp add: s1_def)
          have xv: "UCAST(16 \<rightarrow> 8) (if level_'' tC = 1 then 4 else if level_'' tC = 9 then 2 else 0) = xfl"
            unfolding xfl_def xfl_of_def lvC by simp
          show ?thesis
            apply (rule gets_bind)
            apply (rule PB_bind_weak[OF obC omC oframe_refl])
            apply (rule PB_bind_weak, assumption+)
            apply (rule runs_to_bind, rule runs_to_weaken[OF name_loop[where name = name]])
            subgoal using pA by simp
            apply assumption
            apply assumption
            subgoal premises pN for u1 u2
            proof -
              have "oframe tC u2"
                using pN oframe_trans by blast
              then show ?thesis
                using nmv_oframe[OF _ nmC] pN by blast
            qed
            subgoal premises pD for u1 u2 r tD
            proof -
              have r: "r = Result ()" and obD0: "ob_ok (((H1 @ [UCAST(16 \<rightarrow> 8) (if level_'' tC = 1 then 4 else if level_'' tC = 9 then 2 else 0)]) @ [3]) @
                  (if nm = NULL then [] else name @ [0])) tD" and omD: "omem_ok tD" and fr2: "oframe u2 tD"
                using pD pA fast_slow unfolding FAST_def SLOW_def by (simp_all split: if_split_asm)
              have frD: "oframe tC tD"
                using pD oframe_trans by blast
              have obD: "ob_ok pre tD"
                using obD0 unfolding pre nb_def xv by (simp only: append_assoc append.simps)
              note OD = oframe_ct[OF frD]
              have cfD: "cf tD = cf s1"
                using cf_oframe[OF frD] cfC by simp
              note CD = cf_sel[OF cfD]
              have mD: "mem_inv inp tD"
                by (rule mem_inv_oframe[OF mC frD])
              have spD: "src_pos_'' tD = 0"
                using CD(5) by (simp add: s1_def)
              have bD: "blk_st tD \<and> cur_toks tD = []"
              proof (rule blk_st_init)
                show "blk_init tD" "tables_ok tD" "static_ok tD" "descs_ok tD"
                  using OD pC by simp_all
                show "buf_mem tD"
                  using mD unfolding mem_inv_def by blast
                show "etabs_ok tD"
                  using OD(1) etabs_ok_cong[of tC tB] cf_sel(14,17)[OF cf_ct[OF pC(1)]] OA(1) et1
                    etabs_ok_cong[of tB tA] by (simp add: tB_def)
              qed
              have oD: "out_inv [] tD"
                unfolding out_inv_def bw_ok_def pend_def
                using obD OD(7-9) pC bzC by (auto intro!: exI[of _ "[]"] simp: toks_len_def bytes_bits_def)
              have lD: "1 \<le> sint (level_'' tD)" "sint (level_'' tD) \<le> 9"
                using CD(11) lv by (simp_all add: s1_def)
              have rsD: "rsync_'' tD \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
                using CD(18) rsi by (simp add: s1_def)
              have rdD: "rd_ok inp tD"
                unfolding rd_ok_def using spD OD(10,11) bzC CD(12) by (simp add: s1_def crc_of_Nil)
              show ?thesis
                unfolding r
                apply (rule res_cont)
                apply (rule gets_bind)
                apply (rule runs_to_bind, rule runs_to_weaken[OF gzip_deflate'_correct[OF mD spD conjunct1[OF bD] conjunct2[OF bD] oD lD rdD rsD]])
                subgoal premises pE for r5 t5
                proof -
                  have pE2: "(\<exists>x. r5 = Result x) \<and> df_res inp t5 \<and> (dst_'' t5, dst_cap_'' t5) = (dst_'' tD, dst_cap_'' tD)"
                    using pE(1) .
                  then obtain x where r5: "r5 = Result x" and df: "df_res inp t5" and dsE: "dst_'' t5 = dst_'' tD" "dst_cap_'' t5 = dst_cap_'' tD"
                    by blast
                  obtain bl pad where bl: "bl \<noteq> []" "\<forall>b \<in> set bl. blk_ok b" and lz: "lz_decode (concat (map blk_toks bl)) [] = Some inp"
                    and bw: "bw_ok (blocks_bits 0 bl @ pad) t5" and pad8: "length pad < 8" and bv: "bi_valid_'' t5 = 0"
                    and om5: "omem_ok t5" and rd5: "rd_ok inp t5" and sp5: "unat (src_pos_'' t5) = length inp"
                    and nb5: "nblk_ok (rsync_'' t5) (length inp) (butlast bl) (length inp)"
                    using df unfolding df_res_def by blast
                  obtain ds where ob5: "ob_ok (pre @ ds) t5" and bb: "blocks_bits 0 bl @ pad = bytes_bits ds @ pend t5"
                    using bw unfolding bw_ok_def by blast
                  have bits: "bytes_bits ds = blocks_bits 0 bl @ pad"
                    using bb bv by (simp add: pend_def)
                  have crc5: "crc_of (crc_'' t5) inp" and bi5: "sint (bytes_in_'' t5) = int (length inp)"
                    using rd5 sp5 unfolding rd_ok_def by simp_all
                  have dst5: "dst_'' t5 = out" "dst_cap_'' t5 = cap"
                    using dsE CD(9,10) by (simp_all add: s1_def)
                  show ?thesis
                    unfolding r5
                    apply (rule res_cont)
                    apply (rule PS_bind_weak[OF ob5 om5 oframe_refl])
                    subgoal by (drule oerase_crc) (simp add: getcrc'_def)
                    apply (rule PS_bind_weak, assumption+)
                    subgoal by (drule oerase_crc) (simp add: getcrc'_def)
                    apply (rule PS_bind_weak, assumption+)
                    subgoal by (drule oerase_bytes_in) simp
                    apply (rule PS_bind_weak, assumption+)
                    subgoal by (drule oerase_bytes_in) simp
                    apply (rule flush_bind)
                      apply (rule ob_obr, assumption)
                     apply assumption
                    apply (rule return_runs)
                    subgoal premises pF for t6 t7 t8 t9 t10
                    proof -
                      have f6: "oframe t5 t6" and f7: "oframe t5 t7" and f8: "oframe t5 t8"
                        using pF oframe_trans by blast+
                      have c6: "crc_'' t6 = crc_'' t5"
                        using oerase_crc f6 unfolding oframe_def by blast
                      have b8: "bytes_in_'' t7 = bytes_in_'' t5" "bytes_in_'' t8 = bytes_in_'' t5"
                        using oframe_ct(11)[OF f7] oframe_ct(11)[OF f8] by simp_all
                      have f10: "oframe t5 t10"
                        using pF oframe_trans by blast
                      have d10: "dst_'' t10 = out" "dst_cap_'' t10 = cap"
                        using cf_sel(9,10)[OF cf_oframe[OF f10]] dst5 by simp_all
                      define G where "G = pre @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) (crc_'' t5)) @ le32 (word_of_nat (length inp))"
                      have bw8: "le32 (UCAST(addr_bitsize \<rightarrow> 32) (SCAST(64 signed \<rightarrow> addr_bitsize) (bytes_in_'' t5))) =
                          le32 (word_of_nat (length inp))"
                        unfolding ucast_scast_bytes_in bi5 by simp
                      have obG: "ob_ok G t10" and z10: "outcnt_'' t10 = 0"
                        using pF b8 bw8 c6 unfolding G_def put_long_le32[symmetric] getcrc'_def by simp_all
                      have o6: "dst_hold G t10"
                        using obG z10 unfolding ob_ok_def obr_def by simp
                      have F: "outfacts G out cap t10"
                        using dst_hold_outfacts[OF o6] d10 by simp
                      have nb: "length bl \<le> zip_blocks (rsync_'' t10 \<noteq> 0) (length inp)"
                      proof -
                        have "if rsync_'' t10 \<noteq> 0 then length (butlast bl) \<le> 2 * length inp
                            else 4096 * length (butlast bl) \<le> length inp"
                          using nb5 cf_sel(18)[OF cf_oframe[OF f10]] unfolding nblk_ok_def by (simp split: if_splits)
                        from zip_blocks_ge[OF this] bl(1) show ?thesis
                          by simp
                      qed
                      show ?thesis
                        using bl lz bits pad8 crc5 F nb unfolding G_def by blast
                    qed
                    done
                qed
                done
            qed
            done
        qed
        done
    qed
    subgoal by (rule wv)
    apply (rule PB_weak[OF ob1 om1 oframe_refl])
    apply (simp only: case_exception_or_result_Result)
    apply (rule PB_bind_weak, assumption+)
    apply (rule PB_bind_weak, assumption+)
    apply (rule PB_bind_weak, assumption+)
    apply (rule PS_bind_weak, assumption+, simp)
    apply (rule PS_bind_weak, assumption+, simp)
    subgoal premises pA for t1 t2 t3 t4 t5 tA
    proof -
      have frA: "oframe s1 tA" and omA: "omem_ok tA"
        using pA by blast+
      have nmc: "nm = NULL \<or> nm \<noteq> NULL"
        by blast
      have obA: "ob_ok H1 tA"
        using pA unfolding H1_def flg_def put_long_le32[symmetric] by simp
      note OA = oframe_ct[OF frA]
      note CA = cf_oframe[OF frA]
      have nmA: "nm \<noteq> NULL \<Longrightarrow> bytes_at tA nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
          (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' tA) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' tA) (unat (dst_cap_'' tA)) (nm +\<^sub>p int k))"
        by (rule nmv_oframe[OF frA nm1])
      have mA: "mem_inv inp tA"
        by (rule mem_inv_oframe[OF m1 frA])
      define tB where "tB = tA\<lparr>crc_'' := 0, bi_buf_'' := 0, bi_valid_'' := 0\<rparr>"
      have cfB: "cf tB = cf s1"
        using CA by (simp add: tB_def cf_def)
      show ?thesis
        apply (rule updcrc_null_bind)
        apply (rule bi_init_bind)
        apply (fold tB_def)
        apply (rule ct_init_bind)
        subgoal using OA(1) et1 etabs_ok_cong[of tB tA] by (simp add: tB_def)
        subgoal
        proof -
          have "descs_ok tB = descs_ok tA"
            unfolding tB_def descs_ok_def by simp
          then show ?thesis
            using OA(2) ds1 by simp
        qed
        subgoal
        proof -
          have "ct_ready tB = ct_ready tA"
            unfolding tB_def ct_ready_def tables_ok_def static_ok_def blk_init_def by simp
          then show ?thesis
            using OA(3) cr1 by simp
        qed
        subgoal premises pC for tC
        proof -
          note G = gf_ct[OF pC(1)]
          have cfC: "cf tC = cf s1"
            using cf_ct[OF pC(1)] cfB by simp
          have cfCA: "cf tC = cf tA"
            using cfC CA by simp
          have hC: "heap_w8 tC = heap_w8 tA"
            using G(4) by (simp add: tB_def)
          have gC: "outcnt_'' tC = outcnt_'' tA" "gz_dst_len_'' tC = gz_dst_len_'' tA"
            "gz_dst_overflow_'' tC = gz_dst_overflow_'' tA"
            using G(5-7) by (simp_all add: tB_def)
          have obC: "ob_ok H1 tC" and omC: "omem_ok tC"
            using ob_ok_cong[OF cfCA hC gC] obA omA by simp_all
          have bzC: "crc_'' tC = 0" "bi_buf_'' tC = 0" "bi_valid_'' tC = 0"
            using G(1-3) by (simp_all add: tB_def)
          have mC: "mem_inv inp tC"
            by (rule mem_inv_frame[OF mA cfCA omC]) (simp add: hC)
          note CC = cf_sel[OF cfC]
          have nmC: "nm \<noteq> NULL \<Longrightarrow> bytes_at tC nm (name @ [0]) \<and> 0 \<notin> set name \<and> Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
              (\<forall>k \<le> length name. \<not> in_buf (outbuf_'' tC) 32768 (nm +\<^sub>p int k) \<and> \<not> in_buf (dst_'' tC) (unat (dst_cap_'' tC)) (nm +\<^sub>p int k))"
            using nmA cf_sel[OF cfCA] hC unfolding bytes_at_def by simp
          have lvC: "level_'' tC = level_'' s"
            using CC(11) by (simp add: s1_def)
          have xv: "UCAST(16 \<rightarrow> 8) (if level_'' tC = 1 then 4 else if level_'' tC = 9 then 2 else 0) = xfl"
            unfolding xfl_def xfl_of_def lvC by simp
          show ?thesis
            apply (rule gets_bind)
            apply (rule PB_bind_weak[OF obC omC oframe_refl])
            apply (rule PB_bind_weak, assumption+)
            apply (rule runs_to_bind, rule runs_to_weaken[OF name_loop[where name = name]])
            subgoal using pA by simp
            apply assumption
            apply assumption
            subgoal premises pN for u1 u2
            proof -
              have "oframe tC u2"
                using pN oframe_trans by blast
              then show ?thesis
                using nmv_oframe[OF _ nmC] pN by blast
            qed
            subgoal premises pD for u1 u2 r tD
            proof -
              have r: "r = Result ()" and obD0: "ob_ok (((H1 @ [UCAST(16 \<rightarrow> 8) (if level_'' tC = 1 then 4 else if level_'' tC = 9 then 2 else 0)]) @ [3]) @
                  (if nm = NULL then [] else name @ [0])) tD" and omD: "omem_ok tD" and fr2: "oframe u2 tD"
                using pD pA fast_slow unfolding FAST_def SLOW_def by (simp_all split: if_split_asm)
              have frD: "oframe tC tD"
                using pD oframe_trans by blast
              have obD: "ob_ok pre tD"
                using obD0 unfolding pre nb_def xv by (simp only: append_assoc append.simps)
              note OD = oframe_ct[OF frD]
              have cfD: "cf tD = cf s1"
                using cf_oframe[OF frD] cfC by simp
              note CD = cf_sel[OF cfD]
              have mD: "mem_inv inp tD"
                by (rule mem_inv_oframe[OF mC frD])
              have spD: "src_pos_'' tD = 0"
                using CD(5) by (simp add: s1_def)
              have bD: "blk_st tD \<and> cur_toks tD = []"
              proof (rule blk_st_init)
                show "blk_init tD" "tables_ok tD" "static_ok tD" "descs_ok tD"
                  using OD pC by simp_all
                show "buf_mem tD"
                  using mD unfolding mem_inv_def by blast
                show "etabs_ok tD"
                  using OD(1) etabs_ok_cong[of tC tB] cf_sel(14,17)[OF cf_ct[OF pC(1)]] OA(1) et1
                    etabs_ok_cong[of tB tA] by (simp add: tB_def)
              qed
              have oD: "out_inv [] tD"
                unfolding out_inv_def bw_ok_def pend_def
                using obD OD(7-9) pC bzC by (auto intro!: exI[of _ "[]"] simp: toks_len_def bytes_bits_def)
              have lD: "1 \<le> sint (level_'' tD)" "sint (level_'' tD) \<le> 9"
                using CD(11) lv by (simp_all add: s1_def)
              have rsD: "rsync_'' tD \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
                using CD(18) rsi by (simp add: s1_def)
              have rdD: "rd_ok inp tD"
                unfolding rd_ok_def using spD OD(10,11) bzC CD(12) by (simp add: s1_def crc_of_Nil)
              show ?thesis
                unfolding r
                apply (rule res_cont)
                apply (rule gets_bind)
                apply (rule runs_to_bind, rule runs_to_weaken[OF gzip_deflate'_correct[OF mD spD conjunct1[OF bD] conjunct2[OF bD] oD lD rdD rsD]])
                subgoal premises pE for r5 t5
                proof -
                  have pE2: "(\<exists>x. r5 = Result x) \<and> df_res inp t5 \<and> (dst_'' t5, dst_cap_'' t5) = (dst_'' tD, dst_cap_'' tD)"
                    using pE(1) .
                  then obtain x where r5: "r5 = Result x" and df: "df_res inp t5" and dsE: "dst_'' t5 = dst_'' tD" "dst_cap_'' t5 = dst_cap_'' tD"
                    by blast
                  obtain bl pad where bl: "bl \<noteq> []" "\<forall>b \<in> set bl. blk_ok b" and lz: "lz_decode (concat (map blk_toks bl)) [] = Some inp"
                    and bw: "bw_ok (blocks_bits 0 bl @ pad) t5" and pad8: "length pad < 8" and bv: "bi_valid_'' t5 = 0"
                    and om5: "omem_ok t5" and rd5: "rd_ok inp t5" and sp5: "unat (src_pos_'' t5) = length inp"
                    and nb5: "nblk_ok (rsync_'' t5) (length inp) (butlast bl) (length inp)"
                    using df unfolding df_res_def by blast
                  obtain ds where ob5: "ob_ok (pre @ ds) t5" and bb: "blocks_bits 0 bl @ pad = bytes_bits ds @ pend t5"
                    using bw unfolding bw_ok_def by blast
                  have bits: "bytes_bits ds = blocks_bits 0 bl @ pad"
                    using bb bv by (simp add: pend_def)
                  have crc5: "crc_of (crc_'' t5) inp" and bi5: "sint (bytes_in_'' t5) = int (length inp)"
                    using rd5 sp5 unfolding rd_ok_def by simp_all
                  have dst5: "dst_'' t5 = out" "dst_cap_'' t5 = cap"
                    using dsE CD(9,10) by (simp_all add: s1_def)
                  show ?thesis
                    unfolding r5
                    apply (rule res_cont)
                    apply (rule PS_bind_weak[OF ob5 om5 oframe_refl])
                    subgoal by (drule oerase_crc) (simp add: getcrc'_def)
                    apply (rule PS_bind_weak, assumption+)
                    subgoal by (drule oerase_crc) (simp add: getcrc'_def)
                    apply (rule PS_bind_weak, assumption+)
                    subgoal by (drule oerase_bytes_in) simp
                    apply (rule PS_bind_weak, assumption+)
                    subgoal by (drule oerase_bytes_in) simp
                    apply (rule flush_bind)
                      apply (rule ob_obr, assumption)
                     apply assumption
                    apply (rule return_runs)
                    subgoal premises pF for t6 t7 t8 t9 t10
                    proof -
                      have f6: "oframe t5 t6" and f7: "oframe t5 t7" and f8: "oframe t5 t8"
                        using pF oframe_trans by blast+
                      have c6: "crc_'' t6 = crc_'' t5"
                        using oerase_crc f6 unfolding oframe_def by blast
                      have b8: "bytes_in_'' t7 = bytes_in_'' t5" "bytes_in_'' t8 = bytes_in_'' t5"
                        using oframe_ct(11)[OF f7] oframe_ct(11)[OF f8] by simp_all
                      have f10: "oframe t5 t10"
                        using pF oframe_trans by blast
                      have d10: "dst_'' t10 = out" "dst_cap_'' t10 = cap"
                        using cf_sel(9,10)[OF cf_oframe[OF f10]] dst5 by simp_all
                      define G where "G = pre @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) (crc_'' t5)) @ le32 (word_of_nat (length inp))"
                      have bw8: "le32 (UCAST(addr_bitsize \<rightarrow> 32) (SCAST(64 signed \<rightarrow> addr_bitsize) (bytes_in_'' t5))) =
                          le32 (word_of_nat (length inp))"
                        unfolding ucast_scast_bytes_in bi5 by simp
                      have obG: "ob_ok G t10" and z10: "outcnt_'' t10 = 0"
                        using pF b8 bw8 c6 unfolding G_def put_long_le32[symmetric] getcrc'_def by simp_all
                      have o6: "dst_hold G t10"
                        using obG z10 unfolding ob_ok_def obr_def by simp
                      have F: "outfacts G out cap t10"
                        using dst_hold_outfacts[OF o6] d10 by simp
                      have nb: "length bl \<le> zip_blocks (rsync_'' t10 \<noteq> 0) (length inp)"
                      proof -
                        have "if rsync_'' t10 \<noteq> 0 then length (butlast bl) \<le> 2 * length inp
                            else 4096 * length (butlast bl) \<le> length inp"
                          using nb5 cf_sel(18)[OF cf_oframe[OF f10]] unfolding nblk_ok_def by (simp split: if_splits)
                        from zip_blocks_ge[OF this] bl(1) show ?thesis
                          by simp
                      qed
                      show ?thesis
                        using bl lz bits pad8 crc5 F nb unfolding G_def by blast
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

context gzip_all_global_addresses
begin

theorem zip'_correct:
  fixes s :: lifted_globals and p out nm :: "8 word ptr" and n cap stamp :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and rsi: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
    and mem: "zip_mem s p inp nm name out cap work" and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9" and nmo: "name_ok s nm name"
  defines "H \<equiv> zip_hdr nm name stamp (xfl_of (level_'' s))"
  shows "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>ds c bl pad. bl \<noteq> [] \<and> (\<forall>b\<in>set bl. blk_ok b) \<and>
    bytes_bits ds = blocks_bits 0 bl @ pad \<and> length pad < 8 \<and> lz_decode (concat (map blk_toks bl)) [] = Some inp \<and>
    crc_of c inp \<and>
    outfacts (H @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) c) @ le32 (word_of_nat (length inp))) out cap t \<and>
    length bl \<le> zip_blocks (rsync_'' s \<noteq> 0) (length inp))\<rbrace>"
proof -
  interpret Z: zip_pre where pre = H
    by unfold_locales
  have "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>ds c bl pad. bl \<noteq> [] \<and> (\<forall>b\<in>set bl. blk_ok b) \<and>
      bytes_bits ds = blocks_bits 0 bl @ pad \<and> length pad < 8 \<and> lz_decode (concat (map blk_toks bl)) [] = Some inp \<and>
      crc_of c inp \<and>
      outfacts (H @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) c) @ le32 (word_of_nat (length inp))) out cap t \<and>
      length bl \<le> zip_blocks (rsync_'' t \<noteq> 0) (length inp))\<rbrace>"
    using Z.zip'_correct_pre[OF src sz rsi mem et ds cr lv nmo] unfolding H_def by simp
  from zip_keeps_rsync[OF this] show ?thesis
    by (rule runs_to_weaken) (elim conjE exE, simp, blast)
qed

end

end
