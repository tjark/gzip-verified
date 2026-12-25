theory Zip_Rsync_Frame
  imports Gzip.Gzip_C "HOL-Eisbach.Eisbach"
begin

section \<open>The compressor does not change \<open>rsync\<close>\<close>

text \<open>
  No function of the compressor assigns to the global variable \<open>rsync\<close>. This is a syntactic property
  of the code; it is shown here for every final state, without any precondition.
\<close>

text \<open>A property of all final states may be added to a postcondition.\<close>

lemma runs_to_partial_conj_add:
  "f \<bullet> s \<lbrace>P\<rbrace> \<Longrightarrow> f \<bullet> s ?\<lbrace>R\<rbrace> \<Longrightarrow> f \<bullet> s \<lbrace>\<lambda>r t. P r t \<and> R r t\<rbrace>"
  by (rule runs_to_of_runs_to_partial_runs_to') (auto intro: runs_to_partial_conj runs_to_partial_of_runs_to)

context gzip_all_global_addresses
begin

text \<open>\<open>rsk r f\<close>: from a state in which \<open>rsync\<close> is \<open>r\<close>, every final state of \<open>f\<close> has \<open>rsync = r\<close>.\<close>

definition rsk :: "32 signed word \<Rightarrow> ('e::default, 'a, lifted_globals) spec_monad \<Rightarrow> bool" where
  "rsk r f \<longleftrightarrow> (\<forall>s. rsync_'' s = r \<longrightarrow> f \<bullet> s ?\<lbrace>\<lambda>_ t. rsync_'' t = r\<rbrace>)"

lemma rsk_bind_handle:
  assumes f: "rsk r f" and g: "\<And>v. rsk r (g v)" and h: "\<And>e. rsk r (h e)"
  shows "rsk r (bind_handle f g h)"
  unfolding rsk_def
proof (intro allI impI)
  fix s :: lifted_globals
  assume "rsync_'' s = r"
  then have f2: "f \<bullet> s ?\<lbrace>\<lambda>_ t. rsync_'' t = r\<rbrace>"
    using f unfolding rsk_def by blast
  show "bind_handle f g h \<bullet> s ?\<lbrace>\<lambda>_ t. rsync_'' t = r\<rbrace>"
    apply (rule Spec_Monad.runs_to_partial_bind_handle)
    apply (rule runs_to_partial_weaken[OF f2])
    using g h by (auto simp: rsk_def)
qed

lemma rsk_yield: "rsk r (yield x)"
  by (simp add: rsk_def runs_to_partial_yield_iff)

lemma rsk_bind: "rsk r f \<Longrightarrow> (\<And>v. rsk r (g v)) \<Longrightarrow> rsk r (bind f g)"
  unfolding bind_def by (intro rsk_bind_handle rsk_yield)

lemma rsk_map_value: "rsk r f \<Longrightarrow> rsk r (map_value g f)"
  by (auto simp: rsk_def runs_to_partial_map_value_iff)

lemma rsk_return: "rsk r (return x)"
  by (rule rsk_yield)

lemma rsk_guard: "rsk r (guard g)"
  by (auto simp: rsk_def runs_to_partial.rep_eq run_guard)

lemma rsk_gets: "rsk r (gets f)"
  by (simp add: rsk_def runs_to_partial.rep_eq)

lemma rsk_gets_the: "rsk r (gets_the f)"
  unfolding rsk_def
proof (intro allI impI)
  fix s :: lifted_globals
  assume "rsync_'' s = r"
  then show "gets_the f \<bullet> s ?\<lbrace>\<lambda>_ t. rsync_'' t = r\<rbrace>"
    by (cases "f s") (simp_all add: runs_to_partial.rep_eq run_gets_the)
qed

lemma rsk_unknown: "rsk r Spec_Monad.unknown"
  by (simp add: rsk_def runs_to_partial.rep_eq)

lemma rsk_modify: "(\<And>s. rsync_'' (f s) = rsync_'' s) \<Longrightarrow> rsk r (modify f)"
  by (simp add: rsk_def runs_to_partial.rep_eq)

lemma rsk_condition: "rsk r f \<Longrightarrow> rsk r g \<Longrightarrow> rsk r (condition c f g)"
  by (auto simp: rsk_def runs_to_partial.rep_eq run_condition)

lemma rsk_whileLoop:
  assumes "\<And>a. rsk r (B a)"
  shows "rsk r (whileLoop C B i)"
  unfolding rsk_def
proof (intro allI impI)
  fix s :: lifted_globals
  assume "rsync_'' s = r"
  then show "whileLoop C B i \<bullet> s ?\<lbrace>\<lambda>_ t. rsync_'' t = r\<rbrace>"
    by (intro runs_to_partial_whileLoop[where I = "\<lambda>_ t. rsync_'' t = r"]) (use assms in \<open>auto simp: rsk_def\<close>)
qed

lemma rsk_split: "(\<And>x y. v = (x, y) \<Longrightarrow> rsk r (f x y)) \<Longrightarrow> rsk r (case v of (x, y) \<Rightarrow> f x y)"
  by (cases v) simp

lemma rsk_when: "rsk r f \<Longrightarrow> rsk r (when c f)"
  unfolding when_def by (intro rsk_condition rsk_return)

lemma rsk_if: "rsk r f \<Longrightarrow> rsk r g \<Longrightarrow> rsk r (if c then f else g)"
  by simp

lemma rsk_liftE: "rsk r f \<Longrightarrow> rsk r (liftE f)"
  unfolding liftE_def by (rule rsk_map_value)

lemma rsk_try: "rsk r f \<Longrightarrow> rsk r (try f)"
  unfolding try_def by (rule rsk_map_value)

lemma rsk_finally: "rsk r f \<Longrightarrow> rsk r (finally f)"
  unfolding finally_def by (rule rsk_map_value)

named_theorems rskI

method_setup rsk_determ = \<open>Method.text_closure >> (fn text => fn ctxt => fn using => fn st =>
  Seq.DETERM (Method.evaluate_runtime text ctxt using) st)\<close>

method rsk0 = (rule rsk_return rsk_yield rsk_guard rsk_gets rsk_gets_the rsk_unknown rsk_modify rsk_liftE rsk_try
  rsk_finally rsk_when rsk_condition rsk_if rsk_split rsk_whileLoop rskI rsk_bind)

method rsk = ((rsk_determ \<open>rsk0 | solves \<open>simp\<close>\<close>)+)

lemma updcrc_rsk [rskI]: "rsk r (updcrc' a0 a1)"
  unfolding updcrc'_def by rsk

lemma read_buf_rsk [rskI]: "rsk r (read_buf' a0 a1)"
  unfolding read_buf'_def by rsk

lemma fill_window_rsk [rskI]: "rsk r (fill_window' )"
  unfolding fill_window'_def by rsk

lemma write_dst_rsk [rskI]: "rsk r (write_dst' a0)"
  unfolding write_dst'_def by rsk

lemma flush_outbuf_rsk [rskI]: "rsk r (flush_outbuf' )"
  unfolding flush_outbuf'_def by rsk

lemma bi_windup_rsk [rskI]: "rsk r (bi_windup' )"
  unfolding bi_windup'_def by rsk

lemma init_block_rsk [rskI]: "rsk r (init_block' )"
  unfolding init_block'_def by rsk

lemma send_bits_rsk [rskI]: "rsk r (send_bits' a0 a1)"
  unfolding send_bits'_def by rsk

lemma send_tree_rsk [rskI]: "rsk r (send_tree' a0 a1)"
  unfolding send_tree'_def by rsk

lemma send_all_trees_rsk [rskI]: "rsk r (send_all_trees' a0 a1 a2)"
  unfolding send_all_trees'_def by rsk

lemma compress_block_rsk [rskI]: "rsk r (compress_block' a0 a1)"
  unfolding compress_block'_def by rsk

lemma copy_block_rsk [rskI]: "rsk r (copy_block' a0 a1 a2)"
  unfolding copy_block'_def by rsk

lemma gen_codes_rsk [rskI]: "rsk r (gen_codes' a0 a1)"
  unfolding gen_codes'_def by rsk

lemma gen_bitlen_rsk [rskI]: "rsk r (gen_bitlen' a0)"
  unfolding gen_bitlen'_def by rsk

lemma pqdownheap_rsk [rskI]: "rsk r (pqdownheap' a0 a1)"
  unfolding pqdownheap'_def by rsk

lemma build_tree_rsk [rskI]: "rsk r (build_tree' a0)"
  unfolding build_tree'_def by rsk

lemma scan_tree_rsk [rskI]: "rsk r (scan_tree' a0 a1)"
  unfolding scan_tree'_def by rsk

lemma build_bl_tree_rsk [rskI]: "rsk r (build_bl_tree' )"
  unfolding build_bl_tree'_def by rsk

lemma flush_block_rsk [rskI]: "rsk r (flush_block' a0 a1 a2 a3)"
  unfolding flush_block'_def by rsk

lemma rsync_roll_rsk [rskI]: "rsk r (rsync_roll' a0 a1)"
  unfolding rsync_roll'_def by rsk

lemma ct_tally_rsk [rskI]: "rsk r (ct_tally' a0 a1)"
  unfolding ct_tally'_def by rsk

lemma longest_match_aligned_rsk [rskI]: "rsk r (longest_match_aligned' a0)"
  unfolding longest_match_aligned'_def by rsk

lemma longest_match_unaligned_rsk [rskI]: "rsk r (longest_match_unaligned' a0)"
  unfolding longest_match_unaligned'_def by rsk

lemma longest_match_rsk [rskI]: "rsk r (longest_match' a0)"
  unfolding longest_match'_def by rsk

lemma deflate_fast_rsk [rskI]: "rsk r (deflate_fast' )"
  unfolding deflate_fast'_def by rsk

lemma lm_init_rsk [rskI]: "rsk r (lm_init' a0)"
  unfolding lm_init'_def by rsk

lemma bi_init_rsk [rskI]: "rsk r (bi_init' )"
  unfolding bi_init'_def by rsk

lemma ct_init_rsk [rskI]: "rsk r (ct_init' )"
  unfolding ct_init'_def by rsk

lemma gzip_deflate_rsk [rskI]: "rsk r (gzip_deflate' a0)"
  unfolding gzip_deflate'_def by rsk

lemma zip_rsk [rskI]: "rsk r (zip' a0 a1 a2 a3 a4 a5 a6)"
  unfolding zip'_def by rsk

text \<open>Hence \<open>rsync\<close> has the same value before and after \<open>zip\<close>.\<close>

theorem zip_rsync:
  "zip' p n out cap work nm stamp \<bullet> s ?\<lbrace>\<lambda>_ t. rsync_'' t = rsync_'' s\<rbrace>"
  using zip_rsk[of "rsync_'' s" p n out cap work nm stamp] unfolding rsk_def by blast

lemma zip_keeps_rsync:
  assumes "zip' p n out cap work nm stamp \<bullet> s \<lbrace>P\<rbrace>"
  shows "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. P r t \<and> rsync_'' t = rsync_'' s\<rbrace>"
  by (rule runs_to_partial_conj_add[OF assms zip_rsync])

end

end
