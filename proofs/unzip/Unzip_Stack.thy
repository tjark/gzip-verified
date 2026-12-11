theory Unzip_Stack
  imports Unzip_Output
begin

section \<open>Locals on the stack\<close>

text \<open>
  AutoCorres2 puts a local variable whose address is taken (\<open>&c\<close>, \<open>&tl\<close>, \<open>&e\<close>) on a stack in
  its heap model: \<^const>\<open>heap_w32.assume_with_fresh_stack_ptr\<close> types fresh stack bytes as the
  local's type and releases them after the block.  Pointers of other types stay valid or invalid,
  and the release restores the heap typing.
\<close>

context gzip_all_global_addresses
begin

lemma typ_ne: "typ_uinfo_t TYPE(8 word) \<noteq> typ_uinfo_t TYPE(32 word)"
  "typ_uinfo_t TYPE(16 word) \<noteq> typ_uinfo_t TYPE(32 word)"
  "typ_uinfo_t TYPE(huft_C) \<noteq> typ_uinfo_t TYPE(32 word)"
  "typ_uinfo_t TYPE(32 word) \<noteq> typ_uinfo_t TYPE(8 word)"
  "typ_uinfo_t TYPE(16 word) \<noteq> typ_uinfo_t TYPE(8 word)"
  "typ_uinfo_t TYPE(huft_C) \<noteq> typ_uinfo_t TYPE(8 word)"
  by (simp_all add: typ_uinfo_t_def)

lemma typ_ne_sb8: "typ_uinfo_t TYPE(8 word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  by (simp add: typ_uinfo_t_def typ_info_stack_byte typ_info_word word_tag_def stack_byte_name_def)

lemma typ_ne_sb: "typ_uinfo_t TYPE(16 word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  "typ_uinfo_t TYPE(32 word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  "typ_uinfo_t TYPE(huft_C) \<noteq> typ_uinfo_t TYPE(stack_byte)"
proof -
  have "size_td (typ_uinfo_t TYPE(16 word)) = 2" "size_td (typ_uinfo_t TYPE(32 word)) = 4"
    "size_td (typ_uinfo_t TYPE(huft_C)) = 8"
    by (simp_all add: typ_uinfo_size)
  then show "typ_uinfo_t TYPE(16 word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    "typ_uinfo_t TYPE(32 word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    "typ_uinfo_t TYPE(huft_C) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    by auto
qed

lemma typ_s32: "typ_uinfo_t TYPE(32 signed word) = typ_uinfo_t TYPE(32 word)"
  by (rule typ_uinfo_t_signed_word_word_conv)

lemma valid_mptr: "ptr_valid d (mptr m) = ptr_valid d m"
  by (simp add: ptr_valid_def typ_s32)

lemma af_word32: "addressable_field (typ_uinfo_t TYPE(32 word)) path u \<Longrightarrow> u = typ_uinfo_t TYPE(32 word)"
  by (drule addressable_field_domain) auto

lemma af_word8: "addressable_field (typ_uinfo_t TYPE(8 word)) path u \<Longrightarrow> u = typ_uinfo_t TYPE(8 word)"
  by (drule addressable_field_domain) auto

lemma af_s32: "addressable_field (typ_uinfo_t TYPE(32 signed word)) path u \<Longrightarrow> u = typ_uinfo_t TYPE(32 signed word)"
  unfolding typ_s32 by (rule af_word32)

lemma acq_valid_other:
  fixes p :: "'a::mem_type ptr" and q :: "'b::mem_type ptr"
  assumes a: "(p, d) \<in> stack_allocs n \<S> TYPE('a) h"
    and af: "\<And>path u. addressable_field (typ_uinfo_t TYPE('a)) path u \<Longrightarrow> u = typ_uinfo_t TYPE('a)"
    and nb: "typ_uinfo_t TYPE('b) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    and nw: "typ_uinfo_t TYPE('b) \<noteq> typ_uinfo_t TYPE('a)"
  shows "ptr_valid d q = ptr_valid h q"
  using stack_allocs_ptr_valid_cases1[OF a nb, of q] stack_allocs_ptr_valid_cases2[OF a nb, of q] af nw
  by blast

lemma acq_valid_old:
  fixes p :: "'a::mem_type ptr" and q :: "'b::mem_type ptr"
  assumes a: "(p, d) \<in> stack_allocs n \<S> TYPE('a) h"
    and nb: "typ_uinfo_t TYPE('b) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    and v: "ptr_valid h q"
  shows "ptr_valid d q"
  by (rule stack_allocs_ptr_valid_cases2[OF a nb v])

lemma acq_valid_new:
  fixes p :: "'a::mem_type ptr"
  assumes a: "(p, d) \<in> stack_allocs 1 \<S> TYPE('a) h"
    and nb: "typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(stack_byte)"
  shows "ptr_valid d p"
  using stack_allocs_ptr_valid_cases3[OF a nb, of 0 "[]" p] by simp

lemma acq_new_ne:
  fixes p q :: "'a::mem_type ptr"
  assumes a: "(p, d) \<in> stack_allocs 1 \<S> TYPE('a) h"
    and nb: "typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    and v: "ptr_valid h q"
  shows "q \<noteq> p"
proof
  assume qp: "q = p"
  have "ptr_valid d q"
    by (rule acq_valid_old[OF a nb v])
  from stack_allocs_ptr_valid_cases1[OF a nb this] v
  have "{ptr_val p ..+ 1 * size_of TYPE('a)} \<inter> ptr_span q = {}"
    by blast
  moreover have "ptr_val q \<in> ptr_span q" "ptr_val p \<in> {ptr_val p ..+ 1 * size_of TYPE('a)}"
    by (simp_all add: intvl_self)
  ultimately show False
    using qp by blast
qed

lemma runs_to_partial_all:
  "(\<And>q. P q \<Longrightarrow> f \<bullet> s ?\<lbrace>R q\<rbrace>) \<Longrightarrow> f \<bullet> s ?\<lbrace>\<lambda>r t. \<forall>q. P q \<longrightarrow> R q r t\<rbrace>"
  by (cases "run f s") (auto simp: runs_to_partial.rep_eq)

lemma runs_to_partial_add:
  "f \<bullet> s \<lbrace>P\<rbrace> \<Longrightarrow> f \<bullet> s ?\<lbrace>R\<rbrace> \<Longrightarrow> f \<bullet> s \<lbrace>\<lambda>r t. P r t \<and> R r t\<rbrace>"
  by (rule runs_to_of_runs_to_partial_runs_to') (auto intro: runs_to_partial_conj runs_to_partial_of_runs_to)

lemma rel_typing: "(p, d) \<in> stack_allocs n \<S> T h \<Longrightarrow> stack_releases n p d = h"
  by (rule stack_releases_stack_allocs_inverse)

text \<open>Acquiring and releasing one slot.\<close>

lemma acq_w32 [simp]: "heap_w32.stack_ptr_acquire (Suc 0) vs p d s = heap_w32_update (\<lambda>h. h(p := vs ! 0)) (s\<lparr>heap_typing := d\<rparr>)"
  by (simp add: heap_w32.stack_ptr_acquire_def)

lemma rel_w32 [simp]: "heap_w32.stack_ptr_release (Suc 0) p u =
    heap_typing_update (stack_releases (Suc 0) p) (heap_w32_update (\<lambda>h. h(p := ZERO(32 word))) u)"
  by (simp add: heap_w32.stack_ptr_release_def)

lemma acq_s32 [simp]: "heap_s32.stack_ptr_acquire (Suc 0) vs p d s =
    heap_w32_update (\<lambda>h. h(mptr p := UCAST(32 signed \<rightarrow> 32) (vs ! 0))) (s\<lparr>heap_typing := d\<rparr>)"
  by (simp add: heap_s32.stack_ptr_acquire_def)

lemma rel_s32 [simp]: "heap_s32.stack_ptr_release (Suc 0) p u =
    heap_typing_update (stack_releases (Suc 0) p) (heap_w32_update (\<lambda>h. h(mptr p := UCAST(32 signed \<rightarrow> 32) ZERO(32 signed word))) u)"
  by (simp add: heap_s32.stack_ptr_release_def)

lemma acq_w8 [simp]: "heap_w8.stack_ptr_acquire (Suc 0) vs p d s = heap_w8_update (\<lambda>h. h(p := vs ! 0)) (s\<lparr>heap_typing := d\<rparr>)"
  by (simp add: heap_w8.stack_ptr_acquire_def)

lemma rel_w8 [simp]: "heap_w8.stack_ptr_release (Suc 0) p u =
    heap_typing_update (stack_releases (Suc 0) p) (heap_w8_update (\<lambda>h. h(p := ZERO(8 word))) u)"
  by (simp add: heap_w8.stack_ptr_release_def)

lemma hm_sint: "slv y m = of_nat k \<Longrightarrow> k < 2 ^ 31 \<Longrightarrow> sint (heap_w32 y (mptr m)) = int k"
proof -
  assume h: "slv y m = of_nat k" and k: "k < 2 ^ 31"
  have "heap_w32 y (mptr m) = of_nat k"
    using h by simp
  moreover have "sint (of_nat k :: 32 word) = int k"
  proof -
    have "uint (of_nat k :: 32 word) = int k"
      using k by (simp add: uint_nat unat_of_nat_eq)
    then show ?thesis
      using k by (simp add: sint_uint signed_take_bit_int_eq_self)
  qed
  ultimately show ?thesis
    by simp
qed

text \<open>Heap typings that agree on the validity of the decoder's pointers (bytes, 16-bit table entries
  and Huffman table entries).\<close>

definition same_valid :: "heap_typ_desc \<Rightarrow> heap_typ_desc \<Rightarrow> bool" where
  "same_valid h h' \<longleftrightarrow> (ptr_valid h :: 8 word ptr \<Rightarrow> bool) = ptr_valid h' \<and>
     (ptr_valid h :: 16 word ptr \<Rightarrow> bool) = ptr_valid h' \<and> (ptr_valid h :: huft_C ptr \<Rightarrow> bool) = ptr_valid h'"

lemma same_valid_refl [simp]: "same_valid h h"
  by (simp add: same_valid_def)

lemma same_valid_sym: "same_valid h h' \<Longrightarrow> same_valid h' h"
  by (simp add: same_valid_def)

lemma same_valid_trans: "same_valid h h' \<Longrightarrow> same_valid h' h'' \<Longrightarrow> same_valid h h''"
  by (simp add: same_valid_def)

lemma acq32_sv:
  fixes p :: "32 word ptr"
  assumes a: "(p, d) \<in> stack_allocs n \<S> TYPE(32 word) h"
  shows "same_valid d h"
  unfolding same_valid_def
  using acq_valid_other[OF a af_word32 typ_ne_sb8 typ_ne(1)] acq_valid_other[OF a af_word32 typ_ne_sb(1) typ_ne(2)]
    acq_valid_other[OF a af_word32 typ_ne_sb(3) typ_ne(3)]
  by (simp add: fun_eq_iff)

lemma acqs32_sv:
  fixes p :: "32 signed word ptr"
  assumes a: "(p, d) \<in> stack_allocs n \<S> TYPE(32 signed word) h"
  shows "same_valid d h"
proof -
  have ne: "typ_uinfo_t TYPE(8 word) \<noteq> typ_uinfo_t TYPE(32 signed word)"
    "typ_uinfo_t TYPE(16 word) \<noteq> typ_uinfo_t TYPE(32 signed word)"
    "typ_uinfo_t TYPE(huft_C) \<noteq> typ_uinfo_t TYPE(32 signed word)"
    using typ_ne(1-3) by (simp_all add: typ_s32)
  show ?thesis
    unfolding same_valid_def
    using acq_valid_other[OF a af_s32 typ_ne_sb8 ne(1)] acq_valid_other[OF a af_s32 typ_ne_sb(1) ne(2)]
      acq_valid_other[OF a af_s32 typ_ne_sb(3) ne(3)]
    by (simp add: fun_eq_iff)
qed

lemma acq8_sv8:
  fixes p :: "8 word ptr"
  assumes a: "(p, d) \<in> stack_allocs n \<S> TYPE(8 word) h"
  shows "(ptr_valid d :: 16 word ptr \<Rightarrow> bool) = ptr_valid h" "(ptr_valid d :: huft_C ptr \<Rightarrow> bool) = ptr_valid h"
    "(ptr_valid d :: 32 word ptr \<Rightarrow> bool) = ptr_valid h"
  using acq_valid_other[OF a af_word8 typ_ne_sb(1) typ_ne(5)] acq_valid_other[OF a af_word8 typ_ne_sb(3) typ_ne(6)]
    acq_valid_other[OF a af_word8 typ_ne_sb(2) typ_ne(4)]
  by (simp_all add: fun_eq_iff)

text \<open>Two stack slots of 32 bits are distinct as pointers of either signedness.\<close>

lemma valid_coerce_s32: "ptr_valid d (PTR_COERCE(32 word \<rightarrow> 32 signed word) p) = ptr_valid d p"
  by (simp add: ptr_valid_def typ_s32)

lemma acqs32_ne32:
  fixes p :: "32 signed word ptr" and q :: "32 word ptr"
  assumes a: "(p, d) \<in> stack_allocs 1 \<S> TYPE(32 signed word) h" and v: "ptr_valid h q"
  shows "q \<noteq> mptr p"
proof
  assume e: "q = mptr p"
  have nb: "typ_uinfo_t TYPE(32 signed word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    using typ_ne_sb(2) by (simp add: typ_s32)
  have "PTR_COERCE(32 word \<rightarrow> 32 signed word) q \<noteq> p"
    by (rule acq_new_ne[OF a nb]) (use v in \<open>simp only: valid_coerce_s32\<close>)
  then show False
    using e by simp
qed

lemma acqs32_nes32:
  fixes p q :: "32 signed word ptr"
  assumes a: "(p, d) \<in> stack_allocs 1 \<S> TYPE(32 signed word) h" and v: "ptr_valid h q"
  shows "mptr q \<noteq> mptr p"
proof -
  have nb: "typ_uinfo_t TYPE(32 signed word) \<noteq> typ_uinfo_t TYPE(stack_byte)"
    using typ_ne_sb(2) by (simp add: typ_s32)
  have "q \<noteq> p"
    by (rule acq_new_ne[OF a nb v])
  then show ?thesis
    by (simp add: ptr_coerce_eq)
qed

end

end
