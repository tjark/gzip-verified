theory Gzip_Returns
  imports Gzip_Roundtrip "HOL-Eisbach.Eisbach"
begin

text \<open>
  A statement \<open>f \<bullet> s \<lbrace>Q\<rbrace>\<close> says that \<open>f\<close> does not fail, which includes termination, and that all its
  outcomes satisfy \<open>Q\<close>. It does not say that \<open>f\<close> has an outcome. This theory shows that the compressor
  always has one, and that the decompressor has one whenever five words of stack are free.
\<close>

section \<open>The compressor returns\<close>

context gzip_all_global_addresses
begin

lemma updcrc_progress [always_progress_intros]: "always_progress (updcrc' a0 a1)"
  unfolding updcrc'_def by (intro always_progress_intros allI impI)

lemma read_buf_progress [always_progress_intros]: "always_progress (read_buf' a0 a1)"
  unfolding read_buf'_def by (intro always_progress_intros allI impI)

lemma fill_window_progress [always_progress_intros]: "always_progress (fill_window')"
  unfolding fill_window'_def by (intro always_progress_intros allI impI)

lemma write_dst_progress [always_progress_intros]: "always_progress (write_dst' a0)"
  unfolding write_dst'_def by (intro always_progress_intros allI impI)

lemma flush_outbuf_progress [always_progress_intros]: "always_progress (flush_outbuf')"
  unfolding flush_outbuf'_def by (intro always_progress_intros allI impI)

lemma bi_windup_progress [always_progress_intros]: "always_progress (bi_windup')"
  unfolding bi_windup'_def by (intro always_progress_intros allI impI)

lemma init_block_progress [always_progress_intros]: "always_progress (init_block')"
  unfolding init_block'_def by (intro always_progress_intros allI impI)

lemma send_bits_progress [always_progress_intros]: "always_progress (send_bits' a0 a1)"
  unfolding send_bits'_def by (intro always_progress_intros allI impI)

lemma send_tree_progress [always_progress_intros]: "always_progress (send_tree' a0 a1)"
  unfolding send_tree'_def by (intro always_progress_intros allI impI)

lemma send_all_trees_progress [always_progress_intros]: "always_progress (send_all_trees' a0 a1 a2)"
  unfolding send_all_trees'_def by (intro always_progress_intros allI impI)

lemma compress_block_progress [always_progress_intros]: "always_progress (compress_block' a0 a1)"
  unfolding compress_block'_def by (intro always_progress_intros allI impI)

lemma copy_block_progress [always_progress_intros]: "always_progress (copy_block' a0 a1 a2)"
  unfolding copy_block'_def by (intro always_progress_intros allI impI)

lemma gen_codes_progress [always_progress_intros]: "always_progress (gen_codes' a0 a1)"
  unfolding gen_codes'_def by (intro always_progress_intros allI impI)

lemma gen_bitlen_progress [always_progress_intros]: "always_progress (gen_bitlen' a0)"
  unfolding gen_bitlen'_def by (intro always_progress_intros allI impI)

lemma pqdownheap_progress [always_progress_intros]: "always_progress (pqdownheap' a0 a1)"
  unfolding pqdownheap'_def by (intro always_progress_intros allI impI)

lemma build_tree_progress [always_progress_intros]: "always_progress (build_tree' a0)"
  unfolding build_tree'_def by (intro always_progress_intros allI impI)

lemma scan_tree_progress [always_progress_intros]: "always_progress (scan_tree' a0 a1)"
  unfolding scan_tree'_def by (intro always_progress_intros allI impI)

lemma build_bl_tree_progress [always_progress_intros]: "always_progress (build_bl_tree')"
  unfolding build_bl_tree'_def by (intro always_progress_intros allI impI)

lemma flush_block_progress [always_progress_intros]: "always_progress (flush_block' a0 a1 a2 a3)"
  unfolding flush_block'_def by (intro always_progress_intros allI impI)

lemma rsync_roll_progress [always_progress_intros]: "always_progress (rsync_roll' a0 a1)"
  unfolding rsync_roll'_def by (intro always_progress_intros allI impI)

lemma ct_tally_progress [always_progress_intros]: "always_progress (ct_tally' a0 a1)"
  unfolding ct_tally'_def by (intro always_progress_intros allI impI)

lemma longest_match_aligned_progress [always_progress_intros]: "always_progress (longest_match_aligned' a0)"
  unfolding longest_match_aligned'_def by (intro always_progress_intros allI impI)

lemma longest_match_unaligned_progress [always_progress_intros]: "always_progress (longest_match_unaligned' a0)"
  unfolding longest_match_unaligned'_def by (intro always_progress_intros allI impI)

lemma longest_match_progress [always_progress_intros]: "always_progress (longest_match' a0)"
  unfolding longest_match'_def by (intro always_progress_intros allI impI)

lemma deflate_fast_progress [always_progress_intros]: "always_progress (deflate_fast')"
  unfolding deflate_fast'_def by (intro always_progress_intros allI impI)

lemma lm_init_progress [always_progress_intros]: "always_progress (lm_init' a0)"
  unfolding lm_init'_def by (intro always_progress_intros allI impI)

lemma bi_init_progress [always_progress_intros]: "always_progress (bi_init')"
  unfolding bi_init'_def by (intro always_progress_intros allI impI)

lemma ct_init_progress [always_progress_intros]: "always_progress (ct_init')"
  unfolding ct_init'_def by (intro always_progress_intros allI impI)

lemma gzip_deflate_progress [always_progress_intros]: "always_progress (gzip_deflate' a0)"
  unfolding gzip_deflate'_def by (intro always_progress_intros allI impI)

lemma zip_progress [always_progress_intros]: "always_progress (zip' a0 a1 a2 a3 a4 a5 a6)"
  unfolding zip'_def by (intro always_progress_intros allI impI)

end

section \<open>One-slot stack frames\<close>

lemma runs_to_partial_conj_add:
  "f \<bullet> s \<lbrace>P\<rbrace> \<Longrightarrow> f \<bullet> s ?\<lbrace>R\<rbrace> \<Longrightarrow> f \<bullet> s \<lbrace>\<lambda>r t. P r t \<and> R r t\<rbrace>"
  by (rule runs_to_of_runs_to_partial_runs_to') (auto intro: runs_to_partial_conj runs_to_partial_of_runs_to)

lemma hps_partial_weaken:
  assumes "f \<bullet> s \<lbrace>P\<rbrace>" "f \<bullet> s ?\<lbrace>Q\<rbrace>" "\<And>r t. P r t \<Longrightarrow> Q r t \<Longrightarrow> R r t"
  shows "f \<bullet> s \<lbrace>R\<rbrace>"
  by (rule runs_to_weaken[OF runs_to_partial_conj_add[OF assms(1,2)]]) (use assms(3) in blast)

context typ_heap_typing
begin

lemma with1_iff:
  "assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s \<lbrace>Q\<rbrace> \<longleftrightarrow>
     (\<forall>p d v. (p, d) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s) \<and> r s p = ZERO('a) \<longrightarrow>
        f p \<bullet> (stack_ptr_acquire 1 [v] p d s) \<lbrace>\<lambda>x u. root_ptr_valid (heap_typing u) p \<longrightarrow> Q x (stack_ptr_release 1 p u)\<rbrace>)"
  unfolding assume_with_fresh_stack_ptr_def assume_stack_alloc_def
  by (auto simp: runs_to_iff length_Suc_conv) blast

lemma with1_partial:
  assumes "\<And>p d v. (p, d) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s) \<Longrightarrow>
        f p \<bullet> (stack_ptr_acquire 1 [v] p d s) ?\<lbrace>\<lambda>x u. root_ptr_valid (heap_typing u) p \<longrightarrow> Q x (stack_ptr_release 1 p u)\<rbrace>"
  shows "assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s ?\<lbrace>Q\<rbrace>"
  unfolding assume_with_fresh_stack_ptr_def assume_stack_alloc_def
  apply runs_to_vcg
  apply (clarsimp simp: length_Suc_conv)
  apply (rule runs_to_partial_weaken[OF assms[simplified]], assumption)
  apply (auto simp: runs_to_partial.rep_eq run_bind run_assuming run_assert_result_and_state)
  done

lemma with1_progress:
  assumes ex: "(q, dq) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s)" "r s q = ZERO('a)"
    and acq: "\<And>p d v. (p, d) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s) \<Longrightarrow> J p d (stack_ptr_acquire 1 [v] p d s)"
    and body: "\<And>p d t. (p, d) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s) \<Longrightarrow> J p d t \<Longrightarrow>
      \<not> (f p \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>) \<and> (f p \<bullet> t ?\<lbrace>\<lambda>_ u. J p d u\<rbrace>)"
    and rel: "\<And>p d t. (p, d) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s) \<Longrightarrow> J p d t \<Longrightarrow>
      heap_typing t = d \<and> I (stack_ptr_release 1 p t)"
  shows "\<not> (assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>) \<and>
    (assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s ?\<lbrace>\<lambda>_ t. I t\<rbrace>)"
proof
  show "assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s ?\<lbrace>\<lambda>_ t. I t\<rbrace>"
  proof (rule with1_partial)
    fix p d v assume a: "(p, d) \<in> stack_allocs 1 \<S> TYPE('a) (heap_typing s)"
    show "f p \<bullet> (stack_ptr_acquire 1 [v] p d s) ?\<lbrace>\<lambda>x u. root_ptr_valid (heap_typing u) p \<longrightarrow> I (stack_ptr_release 1 p u)\<rbrace>"
      by (rule runs_to_partial_weaken[OF body[OF a acq[OF a], THEN conjunct2]]) (use rel[OF a] in blast)
  qed
  show "\<not> (assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>)"
  proof
    fix v
    assume w: "assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>"
    have rt: "root_ptr_valid (heap_typing u) q" if "J q dq u" for u
      using rel[OF ex(1) that] ex(1) by (auto elim: stack_allocs_cases)
    have n: "f q \<bullet> (stack_ptr_acquire 1 [v] q dq s) \<lbrace>\<lambda>x u. root_ptr_valid (heap_typing u) q \<longrightarrow> False\<rbrace>"
      using w[unfolded with1_iff] ex by blast
    have "f q \<bullet> (stack_ptr_acquire 1 [v] q dq s) \<lbrace>\<lambda>_ _. False\<rbrace>"
      by (rule hps_partial_weaken[OF n body[OF ex(1) acq[OF ex(1)], THEN conjunct2]]) (use rt in blast)
    then show False
      using body[OF ex(1) acq[OF ex(1)]] by blast
  qed
qed

end

section \<open>The stack condition\<close>

context gzip_all_global_addresses
begin

text \<open>\<open>slots k d\<close>: the heap typing \<open>d\<close> has at least \<open>k\<close> free aligned words (4 bytes each) in the stack
  segment \<open>\<S>\<close>. They need not be adjacent.\<close>

definition slots :: "nat \<Rightarrow> heap_typ_desc \<Rightarrow> bool" where
  "slots k d \<longleftrightarrow> (\<exists>P :: 32 word ptr set. finite P \<and> k \<le> card P \<and>
     (\<forall>p \<in> P. ptr_aligned p \<and> ptr_span p \<subseteq> \<S> \<inter> stack_free d))"

text \<open>Memory in \<open>F\<close> that is not allocated reads as 0. AutoCorres2 demands this of a fresh stack slot; it holds in
  every abstract heap that is lifted from a concrete one.\<close>

definition zeroed :: "addr set \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "zeroed F s \<longleftrightarrow>
     (\<forall>p :: 32 word ptr. ptr_span p \<subseteq> F \<and> \<not> IS_VALID(32 word) s p \<longrightarrow> heap_w32 s p = 0) \<and>
     (\<forall>p :: 8 word ptr. ptr_span p \<subseteq> F \<and> \<not> IS_VALID(8 word) s p \<longrightarrow> heap_w8 s p = 0)"

definition stack_ok :: "nat \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "stack_ok k s \<longleftrightarrow> slots k (heap_typing s) \<and>
     (\<forall>p :: 32 word ptr. ptr_span p \<subseteq> \<S> \<inter> stack_free (heap_typing s) \<longrightarrow> heap_w32 s p = 0) \<and>
     (\<forall>p :: 8 word ptr. ptr_span p \<subseteq> \<S> \<inter> stack_free (heap_typing s) \<longrightarrow> heap_w8 s p = 0)"

lemma zero32: "ZERO(32 word) = 0"
  by (simp add: zero_def from_bytes_def typ_info_word word_tag_def size_of_def word_rcat_def)

text \<open>The two conditions on the contents hold in every abstract heap that is lifted from a concrete one.\<close>

lemma lifted_zero:
  "\<not> IS_VALID(32 word) (lift_global_heap g) p \<Longrightarrow> heap_w32 (lift_global_heap g) p = 0"
  "\<not> IS_VALID(8 word) (lift_global_heap g) q \<Longrightarrow> heap_w8 (lift_global_heap g) q = 0"
  by (auto simp: lift_global_heap_def read_dedicated_heap_def plift_None_iff[THEN iffD2] zero32 zero8)

lemma slots_mono: "slots k d \<Longrightarrow> j \<le> k \<Longrightarrow> slots j d"
  unfolding slots_def by (meson order_trans)

lemma aligned_div:
  fixes p :: "32 word ptr"
  assumes "ptr_aligned p" "a \<in> ptr_span p"
  shows "unat (ptr_val p) = 4 * (unat a div 4)"
proof -
  obtain m where m: "unat (ptr_val p) = 4 * m"
    using assms(1) by (auto simp: ptr_aligned_def elim: dvdE)
  obtain j where j: "a = ptr_val p + word_of_nat j" "j < 4"
    using intvlD[OF assms(2)] by auto
  have "4 * m + j < 2 ^ LENGTH(addr_bitsize)"
    using unat_lt2p[of "ptr_val p"] m j(2) by simp
  moreover have "a = word_of_nat (4 * m + j)"
    using j(1) m by (metis of_nat_add word_unat.Rep_inverse)
  ultimately have "unat a = 4 * m + j"
    by (simp add: unat_of_nat del: of_nat_add of_nat_mult)
  then show ?thesis
    using m j(2) by simp
qed

text \<open>An allocation of at most one word uses up at most one slot.\<close>

lemma slots_alloc:
  fixes q :: "'a::mem_type ptr"
  assumes s: "slots (Suc k) d" and a: "(q, d') \<in> stack_allocs 1 \<S> TYPE('a) d"
    and c: "\<And>a. a \<in> ptr_span q \<Longrightarrow> unat a div 4 = c"
  shows "slots k d'"
proof -
  obtain P :: "32 word ptr set" where P: "finite P" "Suc k \<le> card P"
      "\<And>p. p \<in> P \<Longrightarrow> ptr_aligned p \<and> ptr_span p \<subseteq> \<S> \<inter> stack_free d"
    using s unfolding slots_def by blast
  define Q where "Q = {p \<in> P. ptr_span p \<inter> ptr_span q = {}}"
  have e: "p = PTR(32 word) (word_of_nat (4 * c))" if p: "p \<in> P" "p \<notin> Q" for p
  proof -
    obtain a where a: "a \<in> ptr_span p" "a \<in> ptr_span q"
      using p unfolding Q_def by blast
    have "unat (ptr_val p) = 4 * c"
      using aligned_div[OF _ a(1)] P(3)[OF p(1)] c[OF a(2)] by simp
    then show ?thesis
      by (metis ptr_val.ptr_val_def ptr.exhaust word_unat.Rep_inverse)
  qed
  then have "P \<subseteq> insert (PTR(32 word) (word_of_nat (4 * c))) Q"
    by blast
  moreover have fQ: "finite Q"
    using P(1) unfolding Q_def by simp
  ultimately have "card P \<le> card (insert (PTR(32 word) (word_of_nat (4 * c))) Q)"
    by (intro card_mono) simp_all
  then have "k \<le> card Q"
    using P(2) fQ by (simp add: card_insert_if split: if_splits)
  moreover have "stack_free d' = stack_free d - ptr_span q"
    using stack_free_stack_allocs[OF a] by simp
  then have "ptr_aligned p \<and> ptr_span p \<subseteq> \<S> \<inter> stack_free d'" if "p \<in> Q" for p
    using P(3)[of p] that unfolding Q_def by blast
  ultimately show ?thesis
    using fQ unfolding slots_def by blast
qed

section \<open>Progress relative to the stack condition\<close>

definition SI :: "nat \<Rightarrow> addr set \<Rightarrow> heap_typ_desc \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "SI k F d s \<longleftrightarrow> heap_typing s = d \<and> slots k d \<and> \<S> \<inter> stack_free d \<subseteq> F \<and> zeroed F s"

text \<open>\<open>hps k F d s f\<close>: from \<open>s\<close>, if there are \<open>k\<close> free slots, then \<open>f\<close> has a result or fails, and it restores the
  heap typing and keeps free memory zero. (\<open>f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>\<close> says that \<open>f\<close> has no results and does not fail.)\<close>

definition hps :: "nat \<Rightarrow> addr set \<Rightarrow> heap_typ_desc \<Rightarrow> lifted_globals \<Rightarrow> ('e::default, 'a, lifted_globals) spec_monad \<Rightarrow> bool" where
  "hps k F d s f \<longleftrightarrow> (SI k F d s \<longrightarrow> \<not> (f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>) \<and> (f \<bullet> s ?\<lbrace>\<lambda>_ t. SI k F d t\<rbrace>))"

lemma hps_bind_handle:
  assumes f: "hps k F d s f" and g: "\<And>v t. hps k F d t (g v)" and h: "\<And>e t. hps k F d t (h e)"
  shows "hps k F d s (bind_handle f g h)"
  unfolding hps_def
proof (intro impI conjI notI)
  assume S: "SI k F d s"
  have f1: "\<not> (f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>)" and f2: "f \<bullet> s ?\<lbrace>\<lambda>_ t. SI k F d t\<rbrace>"
    using f S unfolding hps_def by blast+
  show "bind_handle f g h \<bullet> s ?\<lbrace>\<lambda>_ t. SI k F d t\<rbrace>"
    apply (rule Spec_Monad.runs_to_partial_bind_handle)
    apply (rule runs_to_partial_weaken[OF f2])
    using g h by (auto simp: hps_def)
  assume "bind_handle f g h \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>"
  then have "f \<bullet> s \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> (g v \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>)) \<and> (\<forall>e. r = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow> (h e \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>))\<rbrace>"
    by (simp add: runs_to_bind_handle_iff)
  from hps_partial_weaken[OF this f2, of "\<lambda>_ _. False"] f1 g h show False
    unfolding hps_def by (metis exception_or_result_cases)
qed

lemma hps_yield: "hps k F d s (yield r)"
  by (simp add: hps_def runs_to_iff runs_to_partial_yield_iff)

lemma hps_bind: "hps k F d s f \<Longrightarrow> (\<And>v t. hps k F d t (g v)) \<Longrightarrow> hps k F d s (bind f g)"
  unfolding bind_def by (intro hps_bind_handle hps_yield)

lemma hps_map_value: "hps k F d s f \<Longrightarrow> hps k F d s (map_value g f)"
  by (auto simp: hps_def runs_to_map_value_iff runs_to_partial_map_value_iff)

lemma hps_return: "hps k F d s (return x)"
  by (rule hps_yield)

lemma hps_guard: "hps k F d s (guard g)"
  by (auto simp: hps_def runs_to_iff runs_to_partial.rep_eq run_guard)

lemma hps_bind_guard:
  assumes "\<lbrakk>heap_typing s = d; g s\<rbrakk> \<Longrightarrow> hps k F d s (c ())"
  shows "hps k F d s (bind (guard g) c)"
  using assms by (cases "g s") (auto simp: hps_def SI_def runs_to_iff runs_to_partial.rep_eq run_bind run_guard)

lemma hps_bind_guard_valid:
  fixes p :: "lifted_globals \<Rightarrow> 'b::mem_type ptr"
  assumes "ptr_valid d (p s) \<Longrightarrow> hps k F d s (c ())"
  shows "hps k F d s (bind (guard (\<lambda>s. ptr_valid (heap_typing s) (p s))) c)"
  by (rule hps_bind_guard) (use assms in simp)

lemma hps_bind_gets: "hps k F d s (c (f s)) \<Longrightarrow> hps k F d s (bind (gets f) c)"
  by (simp add: hps_def runs_to.rep_eq runs_to_partial.rep_eq run_bind)

lemma hps_bind_return: "hps k F d s (c x) \<Longrightarrow> hps k F d s (bind (return x) c)"
  by simp

lemma hps_gets: "hps k F d s (gets f)"
  by (simp add: hps_def runs_to.rep_eq runs_to_partial.rep_eq)

lemma hps_gets_the: "hps k F d s (gets_the f)"
  by (cases "f s") (simp_all add: hps_def runs_to.rep_eq runs_to_partial.rep_eq run_gets_the)

lemma hps_unknown: "hps k F d s Spec_Monad.unknown"
  by (simp add: hps_def runs_to_iff runs_to_partial.rep_eq)

lemma hps_modify: "(SI k F d s \<Longrightarrow> SI k F d (f s)) \<Longrightarrow> hps k F d s (modify f)"
  by (simp add: hps_def runs_to.rep_eq runs_to_partial.rep_eq)

lemma hps_condition:
  assumes "hps k F d s f" "hps k F d s g"
  shows "hps k F d s (condition c f g)"
  using assms by (cases "c s") (simp_all add: hps_def runs_to.rep_eq runs_to_partial.rep_eq run_condition)

lemma hps_whileLoop:
  assumes B: "\<And>a t. hps k F d t (B a)"
  shows "hps k F d s (whileLoop C B i)"
  unfolding hps_def
proof (intro impI conjI notI)
  assume S: "SI k F d s"
  show "whileLoop C B i \<bullet> s ?\<lbrace>\<lambda>_ t. SI k F d t\<rbrace>"
    by (rule runs_to_partial_whileLoop[where I = "\<lambda>_ t. SI k F d t"]) (use S B in \<open>auto simp: hps_def\<close>)
  assume w: "whileLoop C B i \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>"
  then have "run (whileLoop C B i) s \<noteq> \<top>"
    by (auto simp: runs_to.rep_eq top_post_state_def)
  then have "SI k F d s \<longrightarrow> \<not> (whileLoop C B i \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>)"
  proof (induction rule: whileLoop_ne_top_induct)
    case (step a s)
    show ?case
    proof (intro impI notI)
      assume S: "SI k F d s" and w: "whileLoop C B a \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>"
      show False
      proof (cases "C a s")
        case False
        then show False
          using w by (subst (asm) whileLoop_unroll) (simp add: runs_to_iff)
      next
        case True
        have "B a \<bullet> s \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> (whileLoop C B v \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>)) \<and> (\<forall>e. r = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow> False)\<rbrace>"
          using w True by (subst (asm) whileLoop_unroll) (simp add: runs_to_iff)
        from runs_to_conj[THEN iffD2, OF conjI, OF this step[OF True]]
        have "B a \<bullet> s \<lbrace>\<lambda>r t. \<not> SI k F d t\<rbrace>"
          by (rule runs_to_weaken) (metis exception_or_result_cases)
        from hps_partial_weaken[OF this, of "\<lambda>_ t. SI k F d t" "\<lambda>_ _. False"] B S
        show False
          unfolding hps_def by blast
      qed
    qed
  qed
  then show False
    using S w by blast
qed

subsection \<open>Locals on the stack\<close>

lemma free_not_valid:
  assumes a: "(p, d') \<in> stack_allocs 1 \<S> TYPE('a::mem_type) d"
    and nb: "typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  shows "\<not> ptr_valid d (p :: 'a ptr)"
  using acq_new_ne[OF a nb] by blast

lemma alloc_at:
  fixes p :: "'a::mem_type ptr"
  assumes "ptr_aligned p" "ptr_span p \<subseteq> \<S> \<inter> stack_free d" "typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  shows "(p, ptr_force_type p d) \<in> stack_allocs 1 \<S> TYPE('a) d"
  using assms by (auto simp: stack_allocs_def stack_free_def)

lemma free_invalid:
  fixes p :: "'a::mem_type ptr"
  assumes "ptr_span p \<subseteq> \<S> \<inter> stack_free d" "typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  shows "\<not> ptr_valid d p"
proof
  assume v: "ptr_valid d p"
  then have "ptr_aligned p"
    using ptr_valid_c_guard unfolding c_guard_def by blast
  from free_not_valid[OF alloc_at[OF this assms] assms(2)] v show False ..
qed

text \<open>In a state lifted from a concrete one, the stack condition is just that there are \<open>k\<close> free slots.\<close>

lemma stack_ok_lifted: "stack_ok k (lift_global_heap g) \<longleftrightarrow> slots k (heap_typing (lift_global_heap g))"
  unfolding stack_ok_def using lifted_zero[of g] free_invalid[OF _ typ_ne_sb(2)] free_invalid[OF _ typ_ne_sb8] by blast

lemma slots_ex:
  assumes "slots (Suc k) d"
  obtains p :: "32 word ptr" where "ptr_aligned p" "ptr_span p \<subseteq> \<S> \<inter> stack_free d"
proof -
  obtain P :: "32 word ptr set" where P: "finite P" "Suc k \<le> card P"
      "\<forall>p \<in> P. ptr_aligned p \<and> ptr_span p \<subseteq> \<S> \<inter> stack_free d"
    using assms unfolding slots_def by blast
  then have "P \<noteq> {}" by auto
  then show thesis
    using that P(3) by blast
qed

lemma same_word:
  assumes "ptr_aligned (p :: 32 word ptr)" "a \<in> ptr_span p"
  shows "unat a div 4 = unat (ptr_val p) div 4"
  using aligned_div[OF assms] by simp

lemma zeros32: "ZERO(32 signed word) = 0"
  by (simp add: zero_def from_bytes_def typ_info_word word_tag_def size_of_def word_rcat_def)

lemma typ_ne_sbs: "typ_uinfo_t TYPE(32 signed word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  using typ_ne_sb(2) by (simp add: typ_s32)

lemma ptr_aligned_mptr: "ptr_aligned (mptr p) = ptr_aligned p"
  by (simp add: ptr_aligned_def)

lemma hps_stack_w32:
  assumes B: "\<And>p d' t. ptr_valid d' p \<Longrightarrow> (\<forall>q :: 32 word ptr. ptr_valid d q \<longrightarrow> ptr_valid d' q) \<Longrightarrow> hps k F d' t (body p)"
  shows "hps (Suc k) F d s (heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body)"
proof (cases "SI (Suc k) F d s")
  case S: True
  note nb = typ_ne_sb(2)
  have h: "heap_typing s = d" and sl: "slots (Suc k) d" and fF: "\<S> \<inter> stack_free d \<subseteq> F" and z: "zeroed F s"
    using S unfolding SI_def by blast+
  obtain w :: "32 word ptr" where w: "ptr_aligned w" "ptr_span w \<subseteq> \<S> \<inter> stack_free d"
    using slots_ex[OF sl] .
  note q0 = alloc_at[OF w nb]
  have qz: "heap_w32 s w = ZERO(32 word)"
    using z w(2) fF free_not_valid[OF q0 nb] h unfolding zeroed_def zero32 by blast
  have "\<not> (heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>) \<and>
    (heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body \<bullet> s ?\<lbrace>\<lambda>_ t. SI (Suc k) F d t\<rbrace>)"
  proof (rule heap_w32.with1_progress[where J = "\<lambda>p d' t. SI k F d' t" and s = s, unfolded h, OF q0 qz])
    fix p d' v assume a: "(p, d') \<in> stack_allocs 1 \<S> TYPE(32 word) d"
    have "ptr_aligned p"
      using a by (auto simp: stack_allocs_def)
    note sw = same_word[OF this]
    from slots_alloc[OF sl a sw] have "slots k d'" .
    moreover have "stack_free d' \<subseteq> stack_free d"
      using stack_free_stack_allocs[OF a] by blast
    ultimately show "SI k F d' (heap_w32.stack_ptr_acquire 1 [v] p d' s)"
      using z fF acq_valid_new[OF a nb] acq_valid_old[OF a typ_ne_sb(2)] acq_valid_old[OF a typ_ne_sb8] h
      unfolding SI_def zeroed_def by auto
  next
    fix p d' t assume a: "(p, d') \<in> stack_allocs 1 \<S> TYPE(32 word) d" and T: "SI k F d' t"
    show "\<not> (body p \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>) \<and> (body p \<bullet> t ?\<lbrace>\<lambda>_ t. SI k F d' t\<rbrace>)"
      using B[OF acq_valid_new[OF a nb]] T acq_valid_old[OF a typ_ne_sb(2)] unfolding hps_def by blast
    have o: "\<forall>q :: 32 word ptr. ptr_valid d' q \<longrightarrow> q = p \<or> ptr_valid d q"
      using stack_allocs_ptr_valid_cases1[OF a nb] by (auto dest: af_word32)
    have b: "\<forall>q :: 8 word ptr. ptr_valid d' q = ptr_valid d q"
      by (intro allI acq_valid_other[OF a _ typ_ne_sb8 typ_ne(1)] af_word32)
    show "heap_typing t = d' \<and> SI (Suc k) F d (heap_w32.stack_ptr_release 1 p t)"
      using T sl fF rel_typing[OF a] o b unfolding SI_def zeroed_def by (simp add: zero32 zero8 zeros32) blast
  qed
  then show ?thesis
    unfolding hps_def by blast
qed (simp add: hps_def)

lemma hps_stack_s32:
  assumes B: "\<And>p d' t. ptr_valid d' (mptr p) \<Longrightarrow> (\<forall>q :: 32 word ptr. ptr_valid d q \<longrightarrow> ptr_valid d' q) \<Longrightarrow> hps k F d' t (body p)"
  shows "hps (Suc k) F d s (heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body)"
proof (cases "SI (Suc k) F d s")
  case S: True
  note nb = typ_ne_sbs
  have h: "heap_typing s = d" and sl: "slots (Suc k) d" and fF: "\<S> \<inter> stack_free d \<subseteq> F" and z: "zeroed F s"
    using S unfolding SI_def by blast+
  obtain w :: "32 word ptr" where w: "ptr_aligned w" "ptr_span w \<subseteq> \<S> \<inter> stack_free d"
    using slots_ex[OF sl] .
  define q where "q = PTR_COERCE(32 word \<rightarrow> 32 signed word) w"
  have q1: "ptr_aligned q" "ptr_span q \<subseteq> \<S> \<inter> stack_free d" "mptr q = w"
    using w unfolding q_def by (simp_all add: ptr_aligned_def)
  note q0 = alloc_at[OF q1(1,2) nb]
  have "heap_w32 s w = 0"
    using z w(2) fF free_not_valid[OF q0 nb] h unfolding zeroed_def q_def valid_coerce_s32 by blast
  then have qz: "UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (mptr q)) = ZERO(32 signed word)"
    by (simp add: q1(3) zeros32)
  have "\<not> (heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>) \<and>
    (heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body \<bullet> s ?\<lbrace>\<lambda>_ t. SI (Suc k) F d t\<rbrace>)"
  proof (rule heap_s32.with1_progress[where J = "\<lambda>p d' t. SI k F d' t" and s = s, unfolded h, OF q0 qz])
    fix p d' v assume a: "(p, d') \<in> stack_allocs 1 \<S> TYPE(32 signed word) d"
    have "ptr_aligned p"
      using a by (auto simp: stack_allocs_def)
    then have sw: "unat a div 4 = unat (ptr_val p) div 4" if "a \<in> ptr_span p" for a
      using same_word[of "mptr p" a] that by (simp add: ptr_aligned_mptr)
    have v32: "\<forall>q :: 32 word ptr. ptr_valid d q \<longrightarrow> ptr_valid d' q"
      using acq_valid_old[OF a typ_ne_sb(2)] by blast
    have v8: "\<forall>q :: 8 word ptr. ptr_valid d q \<longrightarrow> ptr_valid d' q"
      using acq_valid_old[OF a typ_ne_sb8] by blast
    have v: "ptr_valid d' (mptr p)"
      using acq_valid_new[OF a nb] unfolding valid_mptr .
    from slots_alloc[OF sl a sw] have "slots k d'" .
    moreover have "stack_free d' \<subseteq> stack_free d"
      using stack_free_stack_allocs[OF a] by blast
    ultimately show "SI k F d' (heap_s32.stack_ptr_acquire 1 [v] p d' s)"
      using z fF v32 v8 v h unfolding SI_def zeroed_def by simp blast
  next
    fix p d' t assume a: "(p, d') \<in> stack_allocs 1 \<S> TYPE(32 signed word) d" and T: "SI k F d' t"
    show "\<not> (body p \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>) \<and> (body p \<bullet> t ?\<lbrace>\<lambda>_ t. SI k F d' t\<rbrace>)"
      using B[OF acq_valid_new[OF a nb, folded valid_mptr]] T acq_valid_old[OF a typ_ne_sb(2)] unfolding hps_def by blast
    have o: "\<forall>q :: 32 word ptr. ptr_valid d' q \<longrightarrow> q = mptr p \<or> ptr_valid d q"
    proof (intro allI impI)
      fix q :: "32 word ptr"
      define r where "r = PTR_COERCE(32 word \<rightarrow> 32 signed word) q"
      assume "ptr_valid d' q"
      then have "ptr_valid d' r"
        unfolding r_def valid_coerce_s32 .
      from stack_allocs_ptr_valid_cases1[OF a nb this] have "r = p \<or> ptr_valid d r"
        by (auto dest: af_s32)
      then show "q = mptr p \<or> ptr_valid d q"
        unfolding r_def valid_coerce_s32 by auto
    qed

    have b: "\<forall>q :: 8 word ptr. ptr_valid d' q = ptr_valid d q"
      by (intro allI acq_valid_other[OF a _ typ_ne_sb8] af_s32) (simp_all add: typ_s32 typ_ne)
    show "heap_typing t = d' \<and> SI (Suc k) F d (heap_s32.stack_ptr_release 1 p t)"
      using T sl fF rel_typing[OF a] o b unfolding SI_def zeroed_def by (simp add: zero32 zero8 zeros32) blast
  qed
  then show ?thesis
    unfolding hps_def by blast
qed (simp add: hps_def)

lemma hps_stack_w8:
  assumes B: "\<And>p d' t. ptr_valid d' p \<Longrightarrow> hps k F d' t (body p)"
  shows "hps (Suc k) F d s (heap_w8.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body)"
proof (cases "SI (Suc k) F d s")
  case S: True
  note nb = typ_ne_sb8
  have h: "heap_typing s = d" and sl: "slots (Suc k) d" and fF: "\<S> \<inter> stack_free d \<subseteq> F" and z: "zeroed F s"
    using S unfolding SI_def by blast+
  obtain w :: "32 word ptr" where w: "ptr_aligned w" "ptr_span w \<subseteq> \<S> \<inter> stack_free d"
    using slots_ex[OF sl] .
  define q where "q = PTR_COERCE(32 word \<rightarrow> 8 word) w"
  have "ptr_span q \<subseteq> ptr_span w"
    unfolding q_def by (simp add: intvl_start_le)
  then have q1: "ptr_aligned q" "ptr_span q \<subseteq> \<S> \<inter> stack_free d"
    using w unfolding q_def by (auto simp: ptr_aligned_def align_of_def typ_info_word align_td_def)
  note q0 = alloc_at[OF q1 nb]
  have qz: "heap_w8 s q = ZERO(8 word)"
    using z q1(2) fF free_not_valid[OF q0 nb] h unfolding zeroed_def zero8 by blast
  have "\<not> (heap_w8.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>) \<and>
    (heap_w8.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV) body \<bullet> s ?\<lbrace>\<lambda>_ t. SI (Suc k) F d t\<rbrace>)"
  proof (rule heap_w8.with1_progress[where J = "\<lambda>p d' t. SI k F d' t" and s = s, unfolded h, OF q0 qz])
    fix p d' v assume a: "(p, d') \<in> stack_allocs 1 \<S> TYPE(8 word) d"
    have sw: "unat a div 4 = unat (ptr_val p) div 4" if "a \<in> ptr_span p" for a
      using intvlD[OF that] by auto
    from slots_alloc[OF sl a sw] have "slots k d'" .
    moreover have "stack_free d' \<subseteq> stack_free d"
      using stack_free_stack_allocs[OF a] by blast
    ultimately show "SI k F d' (heap_w8.stack_ptr_acquire 1 [v] p d' s)"
      using z fF acq_valid_new[OF a nb] acq_valid_old[OF a typ_ne_sb(2)] acq_valid_old[OF a typ_ne_sb8] h
      unfolding SI_def zeroed_def by auto
  next
    fix p d' t assume a: "(p, d') \<in> stack_allocs 1 \<S> TYPE(8 word) d" and T: "SI k F d' t"
    show "\<not> (body p \<bullet> t \<lbrace>\<lambda>_ _. False\<rbrace>) \<and> (body p \<bullet> t ?\<lbrace>\<lambda>_ t. SI k F d' t\<rbrace>)"
      using B[OF acq_valid_new[OF a nb]] T unfolding hps_def by blast
    have o: "\<forall>q :: 8 word ptr. ptr_valid d' q \<longrightarrow> q = p \<or> ptr_valid d q"
      using stack_allocs_ptr_valid_cases1[OF a nb] by (auto dest: af_word8)
    have b: "\<forall>q :: 32 word ptr. ptr_valid d' q = ptr_valid d q"
      by (intro allI acq_valid_other[OF a _ typ_ne_sb(2) typ_ne(4)] af_word8)
    show "heap_typing t = d' \<and> SI (Suc k) F d (heap_w8.stack_ptr_release 1 p t)"
      using T sl fF rel_typing[OF a] o b unfolding SI_def zeroed_def by (simp add: zero32 zero8 zeros32) blast
  qed
  then show ?thesis
    unfolding hps_def by blast
qed (simp add: hps_def)

section \<open>Progress of the functions of \<open>unzip'\<close>\<close>

lemma hps_split: "(\<And>x y. v = (x, y) \<Longrightarrow> hps k F d s (f x y)) \<Longrightarrow> hps k F d s (case v of (x, y) \<Rightarrow> f x y)"
  by (cases v) simp

lemma hps_when: "hps k F d s f \<Longrightarrow> hps k F d s (when c f)"
  unfolding when_def by (intro hps_condition hps_return)

lemma hps_when_bind: "hps k F d s f \<Longrightarrow> (\<And>v t. hps k F d t (g v)) \<Longrightarrow> hps k F d s (bind (when c f) g)"
  by (intro hps_bind hps_when)

lemma hps_if: "hps k F d s f \<Longrightarrow> hps k F d s g \<Longrightarrow> hps k F d s (if c then f else g)"
  by simp

lemma hps_liftE: "hps k F d s f \<Longrightarrow> hps k F d s (liftE f)"
  unfolding liftE_def by (rule hps_map_value)

lemma hps_try: "hps k F d s f \<Longrightarrow> hps k F d s (try f)"
  unfolding try_def by (rule hps_map_value)

lemma hps_finally: "hps k F d s f \<Longrightarrow> hps k F d s (finally f)"
  unfolding finally_def by (rule hps_map_value)

text \<open>A guard survives a call only if it speaks about the (fixed) heap typing.\<close>

lemma hps_bind_modify:
  assumes "SI k F d s \<Longrightarrow> SI k F d (f s)" "\<And>t. hps k F d t (c ())"
  shows "hps k F d s (bind (modify f) c)"
  by (rule hps_bind[OF hps_modify]) (use assms in auto)

named_theorems hpI

method_setup determ = \<open>Method.text_closure >> (fn text => fn ctxt => fn using => fn st =>
  Seq.DETERM (Method.evaluate_runtime text ctxt using) st)\<close>

method hp0 = (rule hps_bind_guard_valid hps_bind_return hps_bind_gets hps_bind_modify hps_return hps_yield hps_guard hps_gets hps_gets_the hps_unknown
  hps_modify hps_liftE hps_try hps_finally hps_when hps_condition hps_if hps_split hps_whileLoop hpI hps_bind)

method si = (solves \<open>clarsimp simp: SI_def zeroed_def\<close>)

method hp = ((determ \<open>hp0 | si\<close>)+)

lemma write_dst_hps [hpI]: "hps k F d s (write_dst' a)"
  unfolding write_dst'_def by hp

lemma updcrc_hps [hpI]: "hps k F d s (updcrc' a b)"
  unfolding updcrc'_def by hp

lemma flush_window_hps [hpI]: "hps k F d s flush_window'"
  unfolding flush_window'_def by hp

lemma fill_inbuf_hps [hpI]: "hps k F d s (fill_inbuf' e)"
  unfolding fill_inbuf'_def by hp

lemma get_byte_hps [hpI]: "hps k F d s get_byte'"
  unfolding get_byte'_def by hp

lemma try_byte_hps [hpI]: "hps k F d s try_byte'"
  unfolding try_byte'_def by hp

lemma input_eof_hps [hpI]: "hps k F d s input_eof'"
  unfolding input_eof'_def by hp

lemma discard_input_bytes_hps [hpI]: "hps (Suc k) F d s (discard_input_bytes' n f)"
  unfolding discard_input_bytes'_def by (determ \<open>rule hps_stack_w8 | hp0 | si\<close>)+

lemma get_method_hps [hpI]: "hps (Suc k) F d s (get_method' e)"
  unfolding get_method'_def by hp

lemma huft_alloc_hps [hpI]: "hps k F d s (huft_alloc' n)"
  unfolding huft_alloc'_def by hp

lemma huft_sort_hps [hpI]: "hps k F d s (huft_sort' a b c)"
  unfolding huft_sort'_def by hp

lemma huft_entry_hps [hpI]: "hps k F d s huft_entry'"
  unfolding huft_entry'_def by hp

lemma huft_tables_hps [hpI]: "hps k F d s (huft_tables' a)"
  unfolding huft_tables'_def by hp

lemma huft_build_hps [hpI]: "hps k F d s (huft_build' b n sa d' e t m)"
  unfolding huft_build'_def
  by hp

lemma inflate_codes_hps [hpI]: "hps k F d s (inflate_codes' (t1 :: 32 word) t2 b1 b2)"
  unfolding inflate_codes'_def by hp

lemma inflate_stored_hps [hpI]: "hps k F d s inflate_stored'"
  unfolding inflate_stored'_def by hp

lemma inflate_fixed_hps [hpI]: "hps (Suc (Suc (Suc (Suc k)))) F d s inflate_fixed'"
  unfolding inflate_fixed'_def by (determ \<open>rule hps_stack_w32 hps_stack_s32 | hp0 | si\<close>)+

lemma inflate_dynamic_hps [hpI]: "hps (Suc (Suc (Suc (Suc k)))) F d s inflate_dynamic'"
  unfolding inflate_dynamic'_def by (determ \<open>rule hps_stack_w32 hps_stack_s32 | hp0 | si\<close>)+

lemma inflate_block_hps [hpI]: "hps (Suc (Suc (Suc (Suc k)))) F d s (inflate_block' e)"
  unfolding inflate_block'_def by hp

lemma gzip_inflate_hps [hpI]: "hps (Suc (Suc (Suc (Suc (Suc k))))) F d s gzip_inflate'"
  unfolding gzip_inflate'_def by (determ \<open>rule hps_stack_w32 hps_stack_s32 | hp0 | si\<close>)+

lemma unzip_member_hps [hpI]: "hps (Suc (Suc (Suc (Suc (Suc k))))) F d s unzip_member'"
  unfolding unzip_member'_def by hp

lemma unzip_hps: "hps (Suc (Suc (Suc (Suc (Suc k))))) F d s (unzip' p n outp cap work)"
  unfolding unzip'_def by hp

section \<open>\<open>unzip'\<close> returns\<close>

lemma progress_returns:
  assumes f: "\<And>k F d s. hps (Suc (Suc (Suc (Suc (Suc k))))) F d s f" and st: "stack_ok 5 s" and P: "f \<bullet> s \<lbrace>P\<rbrace>"
  shows "\<exists>r t. reaches f s r t \<and> P r t"
proof -
  define d where "d = heap_typing s"
  have "SI (Suc (Suc (Suc (Suc (Suc 0))))) (\<S> \<inter> stack_free d) d s"
    using st unfolding SI_def zeroed_def stack_ok_def d_def by (simp add: eval_nat_numeral)
  then have "\<not> (f \<bullet> s \<lbrace>\<lambda>_ _. False\<rbrace>)"
    using f unfolding hps_def by blast
  then show ?thesis
    using P unfolding runs_to_def_old by blast
qed

text \<open>Whatever is proved about all outcomes of \<open>unzip'\<close> holds for at least one, given 5 free stack words (20 bytes).\<close>

theorem unzip_progress:
  assumes "stack_ok 5 s" "unzip' p n outp cap work \<bullet> s \<lbrace>P\<rbrace>"
  shows "\<exists>r t. reaches (unzip' p n outp cap work) s r t \<and> P r t"
  by (rule progress_returns[OF unzip_hps assms])

text \<open>Any input: \<open>unzip\<close> reaches a final state, and there it has returned 0 exactly if the specification accepts the input.\<close>

theorem unzip_iff_returns:
  fixes s :: lifted_globals and q outp :: "8 word ptr" and n cap :: ulg and work :: "gz_work_C ptr"
  assumes pre: "unzip_pre s q cs n outp cap work" and st: "stack_ok 5 s"
    and sz: "258 * (8 * length cs + 2 ^ 20) < 2 ^ 63"
  shows "\<exists>r t. reaches (unzip' q n outp cap work) s r t \<and> (r = Result 0 \<longleftrightarrow> gunzip_all cs \<noteq> None) \<and>
    (\<forall>out. gunzip_all cs = Some out \<longrightarrow> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
       (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
       (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j))"
  by (rule unzip_progress[OF st])
    (use pre in \<open>unfold unzip_pre_def Let_def, intro unzip'_iff[OF _ _ _ _ _ _ _ _ _ _ _ sz], auto\<close>)

text \<open>Valid input: \<open>unzip\<close> reaches a final state with result 0 and the decompressed data in the output buffer.\<close>

theorem unzip_correct_returns:
  fixes s :: lifted_globals and q outp :: "8 word ptr" and n cap :: ulg and work :: "gz_work_C ptr"
  assumes pre: "unzip_pre s q cs n outp cap work" and st: "stack_ok 5 s"
    and sp: "gunzip_all cs = Some out" and sz: "length out < 2 ^ 63"
  shows "\<exists>t. reaches (unzip' q n outp cap work) s (Result 0) t \<and> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
     (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j)"
proof -
  have "unzip' q n outp cap work \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
     (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j)\<rbrace>"
    using pre unfolding unzip_pre_def Let_def
    by (intro unzip'_correct[OF _ _ _ _ _ _ _ _ _ _ _ sp sz]) auto
  from unzip_progress[OF st this] show ?thesis
    by blast
qed

text \<open>The round trip in which the decompressor returns.\<close>

theorem zip_round_trip_unzip_returns:
  fixes s :: lifted_globals and p out nm :: "8 word ptr" and n cap stamp :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and rsi: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and mem: "zip_mem s p inp out cap work"
    and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9" and nmo: "name_ok s nm name out cap work"
  shows "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some (inp, length cs) \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_pre s' q cs n' outp cap' work' \<and> stack_ok 5 s' \<longrightarrow>
       (\<exists>t'. reaches (unzip' q n' outp cap' work') s' (Result 0) t' \<and>
         unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and>
         (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
         (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (outp +\<^sub>p int j) = inp ! j))))\<rbrace>"
proof -
  have sz': "length inp < 2 ^ 63"
    using sz by simp
  show ?thesis
    apply (rule runs_to_weaken[OF zip_round_trip[OF assms]])
    apply (elim conjE exE)
    subgoal for r t cs
      using unzip_correct_returns[OF _ _ gunzip_all_single sz', of _ _ cs] by (intro conjI exI[of _ cs]) auto
    done
qed

text \<open>The round trip with both halves returning. That \<open>zip'\<close> returns needs no stack: it has no locals whose
  address is taken.\<close>

theorem zip_round_trip_returns:
  fixes s :: lifted_globals and p out nm :: "8 word ptr" and n cap stamp :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and rsi: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and mem: "zip_mem s p inp out cap work"
    and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9" and nmo: "name_ok s nm name out cap work"
  shows "\<exists>t cs. reaches (zip' p n out cap work nm stamp) s (Result 0) t \<and>
    gunzip cs = Some (inp, length cs) \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_pre s' q cs n' outp cap' work' \<and> stack_ok 5 s' \<longrightarrow>
       (\<exists>t'. reaches (unzip' q n' outp cap' work') s' (Result 0) t' \<and>
         unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and>
         (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
         (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (outp +\<^sub>p int j) = inp ! j)))"
proof -
  note r = zip_round_trip_unzip_returns[OF assms]
  obtain x t where x: "reaches (zip' p n out cap work nm stamp) s x t"
    using Ex_reaches[OF r zip_progress] by blast
  show ?thesis
    using r[unfolded runs_to_def_old, THEN conjunct2, rule_format, OF x] x by blast
qed

end

end
