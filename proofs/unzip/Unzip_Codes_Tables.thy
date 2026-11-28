theory Unzip_Codes_Tables
  imports Unzip_Huft_Link
begin

section \<open>The length and distance tables of \<open>inflate\<close>\<close>

lemma lz_copy_append: "\<exists>ys. lz_copy n d out = out @ ys \<and> length ys = n"
proof (induction n arbitrary: out)
  case (Suc n)
  obtain ys where "lz_copy n d (out @ [out ! (length out - d)]) = (out @ [out ! (length out - d)]) @ ys"
    "length ys = n"
    using Suc.IH by blast
  then show ?case
    by (intro exI[of _ "[out ! (length out - d)] @ ys"]) simp
qed simp

lemma length_lz_copy [simp]: "length (lz_copy n d out) = length out + n"
  using lz_copy_append[of n d out] by auto

lemma lz_copy_Suc':
  "lz_copy (Suc n) d out = lz_copy n d out @ [lz_copy n d out ! (length (lz_copy n d out) - d)]"
proof (induction n arbitrary: out)
  case 0
  then show ?case by simp
next
  case (Suc n)
  show ?case
    using Suc.IH[of "out @ [out ! (length out - d)]"] by simp
qed

context gzip_core_global_addresses
begin

lemma upt29: "[0..<29] = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] :: nat list)"
  by (simp add: upt_rec)

text \<open>
  The tables \<open>cplens\<close>, \<open>cplext\<close>, \<open>cpdist\<close>, \<open>cpdext\<close> are initialised global arrays whose
  addresses are passed to \<open>huft_build\<close>, so they live in the heap.  \<open>ctabs_ok s\<close>: they hold their
  initial values (which they keep: nothing writes 16-bit words in the decoder).
\<close>

definition cplens_v :: "nat list" where
  "cplens_v = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
     35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 0, 0]"
definition cplext_v :: "nat list" where
  "cplext_v = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
     3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 99, 99]"
definition cpdist_v :: "nat list" where
  "cpdist_v = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
     257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]"
definition cpdext_v :: "nat list" where
  "cpdext_v = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
     7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]"

abbreviation "LBp \<equiv> PTR_COERCE(16 word[31] \<rightarrow> 16 word) cplens_'"
abbreviation "LEp \<equiv> PTR_COERCE(16 word[31] \<rightarrow> 16 word) cplext_'"
abbreviation "DBp \<equiv> PTR_COERCE(16 word[30] \<rightarrow> 16 word) cpdist_'"
abbreviation "DEp \<equiv> PTR_COERCE(16 word[30] \<rightarrow> 16 word) cpdext_'"

definition tab16 :: "lifted_globals \<Rightarrow> 16 word ptr \<Rightarrow> nat list \<Rightarrow> bool" where
  "tab16 s p xs \<longleftrightarrow> (\<forall>i < length xs. IS_VALID(16 word) s (p +\<^sub>p int i) \<and> unat (heap_w16 s (p +\<^sub>p int i)) = xs ! i)"

definition ctabs_ok :: "lifted_globals \<Rightarrow> bool" where
  "ctabs_ok s \<longleftrightarrow> tab16 s LBp cplens_v \<and> tab16 s LEp cplext_v \<and> tab16 s DBp cpdist_v \<and> tab16 s DEp cpdext_v"

lemma ctabs_ok_cong:
  "heap_w16 t = heap_w16 s \<Longrightarrow> IS_VALID(16 word) t = IS_VALID(16 word) s \<Longrightarrow> ctabs_ok t = ctabs_ok s"
  by (simp add: ctabs_ok_def tab16_def)

lemma tab16_valid:
  "tab16 s p xs \<Longrightarrow> Ball (set (array_addrs p (length xs))) (IS_VALID(16 word) s)"
  by (auto simp: tab16_def set_array_addrs)

lemma length_ctabs [simp]:
  "length cplens_v = 31" "length cplext_v = 31" "length cpdist_v = 30" "length cpdext_v = 30"
  by (simp_all add: cplens_v_def cplext_v_def cpdist_v_def cpdext_v_def)

lemma cplens_list: "map (\<lambda>i. cplens_v ! i) [0..<29] = len_base"
  unfolding upt29 by (simp add: cplens_v_def len_base_def)

lemma cplens_val: "i < 29 \<Longrightarrow> cplens_v ! i = len_base ! i"
  using arg_cong[OF cplens_list, of "\<lambda>xs. xs ! i"] by simp

lemma upt30: "[0..<30] = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] :: nat list)"
  by (simp add: upt_rec)

lemma cplext_list: "map (\<lambda>i. cplext_v ! i) [0..<29] = len_extra"
  unfolding upt29 by (simp add: cplext_v_def len_extra_def)

lemma cpdist_list: "map (\<lambda>i. cpdist_v ! i) [0..<30] = dist_base"
  unfolding upt30 by (simp add: cpdist_v_def dist_base_def)

lemma cpdext_list: "map (\<lambda>i. cpdext_v ! i) [0..<30] = dist_extra"
  unfolding upt30 by (simp add: cpdext_v_def dist_extra_def)

lemma cplext_val: "i < 29 \<Longrightarrow> cplext_v ! i = len_extra ! i"
  using arg_cong[OF cplext_list, of "\<lambda>xs. xs ! i"] by simp

lemma cpdist_val: "i < 30 \<Longrightarrow> cpdist_v ! i = dist_base ! i"
  using arg_cong[OF cpdist_list, of "\<lambda>xs. xs ! i"] by simp

lemma cpdext_val: "i < 30 \<Longrightarrow> cpdext_v ! i = dist_extra ! i"
  using arg_cong[OF cpdext_list, of "\<lambda>xs. xs ! i"] by simp

lemma tab16_at:
  assumes "tab16 s p xs" "i < length xs"
  shows "unat (heap_w16 s (p +\<^sub>p int i)) = xs ! i" "IS_VALID(16 word) s (p +\<^sub>p int i)"
  using assms by (simp_all add: tab16_def)

lemma len_extra_le: "i < 29 \<Longrightarrow> len_extra ! i \<le> 5"
  by (simp add: len_extra_def upt29[symmetric] less_Suc_eq numeral_eq_Suc) (elim disjE; simp)

lemma symv_lit:
  assumes ct: "ctabs_ok s" and v: "v < 286"
  shows "symv (heap_w16 s) 257 LBp LEp v = (if v < 256 then (16, v) else if v = 256 then (15, 256)
    else (len_extra ! (v - 257), len_base ! (v - 257)))"
proof -
  have uv: "unat (of_nat v :: 32 word) = v"
    using v by (simp add: unat_of_nat_eq)
  have lt: "(of_nat v :: 32 word) < 257 \<longleftrightarrow> v < 257" "(of_nat v :: 32 word) < 0x100 \<longleftrightarrow> v < 256"
    using uv by (simp_all add: word_less_nat_alt)
  have u16: "unat (UCAST(32 \<rightarrow> 16) (of_nat v :: 32 word)) = v"
    using v by (simp add: unat_ucast unat_of_nat_eq)
  show ?thesis
  proof (cases "v < 257")
    case True
    then show ?thesis
      using lt u16 by (simp add: symv_def Let_def)
  next
    case False
    have ud: "uint ((of_nat v :: 32 word) - 257) = int (v - 257)"
    proof -
      have "unat ((of_nat v :: 32 word) - 257) = v - 257"
        using False uv by (simp add: unat_sub word_le_nat_alt)
      then show ?thesis
        unfolding uint_nat by simp
    qed
    have i: "v - 257 < 29"
      using v False by simp
    have i31: "v - 257 < 31"
      using i by simp
    have tl: "tab16 s LBp cplens_v" "tab16 s LEp cplext_v"
      using ct by (simp_all add: ctabs_ok_def)
    have ue: "unat (UCAST(16 \<rightarrow> 8) (heap_w16 s (LEp +\<^sub>p int (v - 257)))) = len_extra ! (v - 257)"
      using tab16_at(1)[OF tl(2), of "v - 257"] i31 cplext_val[OF i] len_extra_le[OF i] by (simp add: unat_ucast)
    have un: "unat (heap_w16 s (LBp +\<^sub>p int (v - 257))) = len_base ! (v - 257)"
      using tab16_at(1)[OF tl(1), of "v - 257"] i31 cplens_val[OF i] by simp
    show ?thesis
      using False lt ud ue un by (simp add: symv_def Let_def)
  qed
qed

lemma symv_dist:
  assumes ct: "ctabs_ok s" and v: "v < 30"
  shows "symv (heap_w16 s) 0 DBp DEp v = (dist_extra ! v, dist_base ! v)"
proof -
  have uv: "uint (of_nat v :: 32 word) = int v"
    using v by (simp add: uint_nat unat_of_nat_eq)
  have de: "dist_extra ! v \<le> 13"
    using v by (simp add: dist_extra_def upt30[symmetric] less_Suc_eq numeral_eq_Suc) (elim disjE; simp)
  have tl: "tab16 s DBp cpdist_v" "tab16 s DEp cpdext_v"
    using ct by (simp_all add: ctabs_ok_def)
  have ue: "unat (UCAST(16 \<rightarrow> 8) (heap_w16 s (DEp +\<^sub>p int v))) = dist_extra ! v"
    using tab16_at(1)[OF tl(2), of v] v cpdext_val[OF v] de by (simp add: unat_ucast)
  have un: "unat (heap_w16 s (DBp +\<^sub>p int v)) = dist_base ! v"
    using tab16_at(1)[OF tl(1), of v] v cpdist_val[OF v] by simp
  show ?thesis
    using uv ue un by (simp add: symv_def Let_def)
qed

end

end
