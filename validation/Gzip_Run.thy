theory Gzip_Run
  imports Gzip_Witness "HOL-Eisbach.Eisbach"
begin

text \<open>
  For the decompressor, the existence of a state with \<open>unzip_pre\<close> does not show that \<open>unzip\<close> returns from it:
  AutoCorres2 models a local variable whose address is taken by \<^emph>\<open>assuming\<close> that a free stack slot in \<open>\<S>\<close>
  exists, and without one the program has no results.
  The stack condition \<open>stack_ok\<close> and the proof that \<open>unzip'\<close> returns under it are in \<open>Gzip_Returns\<close>
  of the main development. This theory gives a state that satisfies the condition, so that \<open>unzip\<close> runs from
  start to finish (\<open>unzip_returns\<close>, \<open>unzip_returns_instance\<close>), also on the output of \<open>zip\<close> (\<open>zip_unzip_returns\<close>,
  \<open>zip_unzip_returns_bound\<close>, \<open>zip_unzip_instance\<close>).
  Like \<open>Gzip_Witness\<close>, it is the same for all five architectures.
\<close>

subsection \<open>A contiguous stack region\<close>

lemma s20: "size_td (typ_uinfo_t TYPE(32 word[5])) = 20"
  using pobj_size[of "undefined :: (32 word[5]) ptr"] by (simp add: pobj_def)

text \<open>20 consecutive aligned free bytes suffice.\<close>

lemma slots_region:
  fixes stk :: "(32 word[5]) ptr"
  assumes g: "c_guard stk" and s: "ptr_span stk \<subseteq> S \<inter> stack_free d"
  shows "\<exists>P :: 32 word ptr set. finite P \<and> 5 \<le> card P \<and> (\<forall>p \<in> P. ptr_aligned p \<and> ptr_span p \<subseteq> S \<inter> stack_free d)"
proof -
  define m where "m = unat (ptr_val stk)"
  define f where "f = (\<lambda>i. PTR(32 word) (word_of_nat (m + 4 * i)))"
  have m: "m + 20 \<le> addr_card" "4 dvd m"
    using c_guard_obj[OF g, unfolded s20] g unfolding m_def by (simp_all add: c_guard_def ptr_aligned_def)
  have v: "ptr_val stk = word_of_nat m"
    unfolding m_def by simp
  have "inj_on f {..<5}"
    unfolding f_def using m(1) by (intro inj_onI) (subst (asm) nat_ptr_eq, auto)
  then have c: "card (f ` {..<5}) = 5"
    by (simp add: card_image)
  have "ptr_aligned (f i) \<and> ptr_span (f i) \<subseteq> S \<inter> stack_free d" if i: "i < 5" for i
  proof
    show "ptr_aligned (f i)"
      using i m unfolding f_def ptr_aligned_def by (simp add: unat_addr del: of_nat_add of_nat_mult)
    have "ptr_span (f i) \<subseteq> ptr_span stk"
    proof
      fix a
      assume "a \<in> ptr_span (f i)"
      then obtain j where j: "a = word_of_nat (m + 4 * i) + word_of_nat j" "j < 4"
        using intvlD unfolding f_def by fastforce
      then have "a = ptr_val stk + word_of_nat (4 * i + j)" "4 * i + j < size_of TYPE(32 word[5])"
        using i unfolding v by simp_all
      then show "a \<in> ptr_span stk"
        by (simp only: intvlI)
    qed
    then show "ptr_span (f i) \<subseteq> S \<inter> stack_free d"
      using s by blast
  qed
  then show ?thesis
    using c by (intro exI[of _ "f ` {..<5}"]) auto
qed

section \<open>A state from which \<open>unzip'\<close> returns\<close>

text \<open>
  \<open>\<S>\<close> is an unspecified set of addresses, possibly empty. The following locale adds that it has room for
  20 bytes: at some non-null, aligned address \<open>stk\<close> there is a region of the size of five words in \<open>\<S>\<close>
  that does not overlap the seven constant tables.
\<close>

locale gzip_stack = gzip_placed +
  fixes stk :: "(32 word[5]) ptr"
  assumes guard_s: "c_guard stk" and stk_S: "ptr_span stk \<subseteq> \<S>"
    and disj_s: "ptr_span stk \<inter> (ptr_span extra_lbits_' \<union> ptr_span extra_dbits_' \<union> ptr_span extra_blbits_' \<union>
      ptr_span cplens_' \<union> ptr_span cplext_' \<union> ptr_span cpdist_' \<union> ptr_span cpdext_') = {}"
begin

definition sbytes :: "obj set" where
  "sbytes = (\<lambda>i. (typ_uinfo_t TYPE(stack_byte), unat (ptr_val stk) + i)) ` {..<20}"

definition utabs :: "obj set" where "utabs = tabs \<union> sbytes"
definition ubase :: nat where "ubase = base (insert (pobj stk) tabs)"

lemma stk_nat: "0 < unat (ptr_val stk)" "unat (ptr_val stk) + 20 \<le> addr_card"
proof -
  have "ptr_val stk \<in> ptr_span stk"
    by (rule intvl_self) simp
  then have "ptr_val stk \<noteq> 0"
    using guard_s unfolding c_guard_def c_null_guard_def by metis
  then show "0 < unat (ptr_val stk)"
    by (simp add: unat_gt_0)
  show "unat (ptr_val stk) + 20 \<le> addr_card"
    by (rule c_guard_obj[OF guard_s, unfolded s20])
qed

lemma stk_tabs: "\<forall>ob \<in> tabs. ospan (pobj stk) \<inter> ospan ob = {}"
  using disj_s unfolding Int_Un_distrib Un_empty tabs_def ztabs_def
  by (elim conjE) (simp add: pobj_disj)

lemma sbytes_span: "ob \<in> sbytes \<Longrightarrow> ospan ob \<subseteq> ospan (pobj stk)"
  unfolding sbytes_def ospan_def pobj_def fst_conv snd_conv s20 by (elim imageE) (auto simp: typ_uinfo_size)

lemma utabs_good: "good_objs utabs"
proof -
  have s: "wf_size_desc (fst ob)" "size_td (fst ob) < addr_card" "snd ob + size_td (fst ob) \<le> addr_card" if "ob \<in> sbytes" for ob
    using that stk_nat by (auto simp: sbytes_def typ_uinfo_size)
  have d: "ospan ob \<inter> ospan ob' = {}" if "ob \<in> sbytes" "ob' \<in> sbytes" "ob \<noteq> ob'" for ob ob'
    using that by (auto simp: sbytes_def ospan_def typ_uinfo_size)
  have x: "ospan ob \<inter> ospan ob' = {}" if "ob \<in> sbytes" "ob' \<in> tabs" for ob ob'
    using sbytes_span[OF that(1)] stk_tabs that(2) by blast
  show ?thesis
    using tabs_good s d x unfolding utabs_def good_objs_def by (simp add: ball_Un) (metis Int_commute)
qed

lemma ubase_free: "is_free (insert (pobj stk) tabs) (LEAST k. is_free (insert (pobj stk) tabs) k)"
proof (rule base_free)
  have "card tabs \<le> 7"
  proof -
    have "tabs = set [pobj extra_lbits_', pobj extra_dbits_', pobj extra_blbits_', pobj cplens_', pobj cplext_', pobj cpdist_', pobj cpdext_']"
      by (auto simp: tabs_def ztabs_def)
    then show ?thesis
      using card_length[of "[pobj extra_lbits_', pobj extra_dbits_', pobj extra_blbits_', pobj cplens_', pobj cplext_', pobj cpdist_', pobj cpdext_']"]
      by simp
  qed
  then show "card (insert (pobj stk) tabs) \<le> 8"
    using card_insert_le_m1[of 8 tabs "pobj stk"] by simp
qed (use tabs_small name_off_ge in \<open>simp_all add: pobj_size\<close>)

lemma utabs_block: "block utabs ubase (LEAST k. is_free (insert (pobj stk) tabs) k)"
proof
  show "\<forall>ob \<in> utabs. ospan ob \<inter> {ubase ..< ubase + 2 * in_off} = {}"
    using ubase_free sbytes_span unfolding is_free_def utabs_def ubase_def base_def by blast
qed (use utabs_good ubase_free in \<open>auto simp: is_free_def ubase_def base_def\<close>)

sublocale U: block utabs ubase "LEAST k. is_free (insert (pobj stk) tabs) k"
  by (rule utabs_block)

lemma utabs_alloc: "tables_alloc (wstate utabs ubase inp name s)"
  unfolding tables_alloc_def wstate_sel
  by (intro conjI root_ptr_valid_ptr_valid pobj_valid[OF U.good] guard_l guard_d guard_b guard_c
      ptr_neq[OF disj_c(1)] ptr_neq[OF disj_c(6)])
    (simp_all add: utabs_def tabs_def ztabs_def)

text \<open>The state after \<open>init'globals\<close>, with the compressed file \<open>cs\<close> in the input buffer and free, zeroed stack bytes at \<open>stk\<close>.\<close>

definition sstate :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "sstate cs s = ginit (wstate utabs ubase cs [] (s\<lparr>heap_w32 := \<lambda>_. 0\<rparr>))"

abbreviation "u_in \<equiv> PTR(8 word) (word_of_nat (ubase + in_off))"
abbreviation "u_out \<equiv> PTR(8 word) (word_of_nat (ubase + out_off))"
abbreviation "u_work \<equiv> PTR(gz_work_C) (word_of_nat ubase)"

theorem unzip_pre_sstate:
  fixes cap :: ulg
  assumes "length cs < in_off" "unat cap \<le> out_off"
  shows "unzip_pre (sstate cs s) u_in cs (word_of_nat (length cs)) u_out cap u_work"
proof -
  have "unat (word_of_nat (length cs) :: ulg) = length cs"
    using assms(1) by (simp add: unat_addr card_off)
  then show ?thesis
    unfolding sstate_def by (intro unzip_main_pre utabs_alloc U.unzip_mem_wstate assms)
qed

lemma stk_free: "ptr_span stk \<subseteq> stack_free (typing_of (utabs \<union> robjs ubase))"
proof
  fix a
  assume "a \<in> ptr_span stk"
  then obtain j where j: "a = ptr_val stk + word_of_nat j" "j < 20"
    using intvlD by fastforce
  have a: "a = word_of_nat (unat (ptr_val stk) + j)"
    unfolding j(1) by simp
  have "root_ptr_valid (typing_of (utabs \<union> robjs ubase)) (PTR(stack_byte) (word_of_nat (unat (ptr_val stk) + j)))"
  proof (rule typing_of_ptr[OF U.good])
    show "(typ_uinfo_t TYPE(stack_byte), unat (ptr_val stk) + j) \<in> utabs \<union> robjs ubase"
      using j(2) unfolding utabs_def sbytes_def by blast
    show "c_guard (PTR(stack_byte) (word_of_nat (unat (ptr_val stk) + j)))"
      by (rule c_guard_nat) (use stk_nat j(2) in \<open>simp_all add: align_of_stack_byte\<close>)
  qed
  then show "a \<in> stack_free (typing_of (utabs \<union> robjs ubase))"
    unfolding stack_free_def a by simp
qed

theorem stack_ok_sstate:
  assumes l: "length cs < in_off"
  shows "stack_ok 5 (sstate cs s)"
proof -
  let ?w = "wstate utabs ubase cs [] (s\<lparr>heap_w32 := \<lambda>_. 0\<rparr>)" and ?d = "typing_of (utabs \<union> robjs ubase)"
  have gv: "ginit_valid ?w"
    by (rule tables_alloc_valid[OF utabs_alloc])
  have w32: "heap_w32 (sstate cs s) p = 0" if "\<not> ptr_valid ?d p" for p
  proof -
    have n: "\<forall>i < 29. p \<noteq> xw ELP i" "\<forall>i < 30. p \<noteq> xw EDP i" "\<forall>i < 19. p \<noteq> xw EBP i"
      using gv that unfolding ginit_valid_def wstate_sel by blast+
    have "heap_w32 ?w p = 0"
      by (simp add: wstate_def)
    then show ?thesis
      unfolding sstate_def ginit_w32 using n by (simp add: map_xw_other)
  qed
  have w8: "heap_w8 (sstate cs s) p = 0" if v: "\<not> ptr_valid ?d p" for p
  proof (rule ccontr)
    assume "heap_w8 (sstate cs s) p \<noteq> 0"
    then have r: "ubase + in_off \<le> unat (ptr_val p)" "unat (ptr_val p) < ubase + in_off + length cs"
      unfolding sstate_def ginit_frame wstate_sel wbytes_def Let_def by (auto split: if_splits)
    then obtain i where i: "unat (ptr_val p) = ubase + (in_off + i)" "i < length cs"
      by (auto simp: le_iff_add)
    then have "p = PTR(8 word) (word_of_nat (ubase + (in_off + i)))"
      by (metis ptr_val.ptr_val_def ptr.exhaust word_unat.Rep_inverse)
    moreover have "ptr_valid ?d (PTR(8 word) (word_of_nat (ubase + (in_off + i))))"
      by (rule U.v8) (use i(2) l in \<open>simp add: bytes_off_def\<close>)
    ultimately show False
      using v by simp
  qed
  have h: "heap_typing (sstate cs s) = ?d"
    unfolding sstate_def by simp
  have "slots 5 ?d"
    unfolding slots_def by (rule slots_region[OF guard_s]) (use stk_S stk_free in blast)
  then show ?thesis
    unfolding stack_ok_def h using w32 w8 free_invalid[OF _ typ_ne_sb(2)] free_invalid[OF _ typ_ne_sb8] by blast
qed

text \<open>So \<open>unzip\<close> really returns on every file \<open>cs\<close> (up to the size bound of \<open>unzip'_iff\<close>, and shorter than
  \<open>in_off\<close> bytes, which the former bound implies with 64-bit addresses), with 0 exactly if the specification accepts it.\<close>

theorem unzip_returns:
  fixes cap :: ulg
  assumes "length cs < in_off" "258 * (8 * length cs + 2 ^ 20) < 2 ^ 63" "unat cap \<le> out_off"
  shows "\<exists>r t. reaches (unzip' u_in (word_of_nat (length cs)) u_out cap u_work) (sstate cs s) r t \<and>
    (r = Result 0 \<longleftrightarrow> gunzip_all cs \<noteq> None) \<and>
    (\<forall>out. gunzip_all cs = Some out \<longrightarrow> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
       (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
       (\<forall>j < min (length out) (unat cap). heap_w8 t (u_out +\<^sub>p int j) = out ! j))"
proof -
  show ?thesis
    by (rule unzip_iff_returns[OF unzip_pre_sstate[OF assms(1,3)] stack_ok_sstate[OF assms(1)] assms(2)])
qed

text \<open>A closed instance: a gzip file with one stored block that contains \<open>[1, 2, 3]\<close>.\<close>

definition ex_gz :: "byte list" where
  "ex_gz = [0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 3, 1, 3, 0, 0xFC, 0xFF, 1, 2, 3, 0x1D, 0x80, 0xBC, 0x55, 3, 0, 0, 0]"

lemma ex_gz: "gunzip_all ex_gz = Some [1, 2, 3]"
  unfolding ex_gz_def by eval

theorem unzip_returns_instance:
  "\<exists>t. reaches (unzip' u_in 26 u_out 1000 u_work) (sstate ex_gz s) (Result 0) t \<and>
     unat (gz_dst_len_'' t) = 3 \<and> gz_dst_overflow_'' t = 0 \<and> (\<forall>j < 3. heap_w8 t (u_out +\<^sub>p int j) = [1, 2, 3] ! j)"
proof -
  have l: "length ex_gz = 26"
    by (simp add: ex_gz_def)
  have b: "length ex_gz < in_off" "unat (1000 :: ulg) \<le> out_off" "length [1, 2, 3 :: byte] < 2 ^ 63"
    unfolding l using name_off_ge by simp_all
  have n: "word_of_nat 26 = (26 :: ulg)" "min (length [1, 2, 3 :: byte]) (unat (1000 :: ulg)) = 3"
      "(unat (1000 :: ulg) < length [1, 2, 3 :: byte]) = False"
    by simp_all
  from unzip_correct_returns[OF unzip_pre_sstate[OF b(1,2)] stack_ok_sstate[OF b(1)] ex_gz b(3), of s, unfolded l n]
  show ?thesis
    by (simp only: not_False_eq_True simp_thms not_not)
qed

text \<open>
  Compression followed by decompression, both returning: if the compressed file fits into the output buffer of
  \<open>zip\<close> (the overflow flag is 0), then \<open>unzip\<close>, run on it, returns 0 and the original input.
\<close>

lemma zip_unzip_aux:
  fixes cap cap' stamp :: ulg
  assumes i: "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and lv: "sint lv \<in> {1..9}"
    and c: "unat cap \<le> out_off" "unat cap' \<le> out_off" and nm: "length name < name_off" "0 \<notin> set name"
    and nmp: "nm = NULL \<or> nm = PTR(8 word) (word_of_nat (base ztabs + name_off))"
  defines "out \<equiv> PTR(8 word) (word_of_nat (base ztabs + out_off))"
  shows "\<exists>t cs. reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) (Result 0) t \<and>
    gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound rs inp nm name \<and> (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (gz_dst_overflow_'' t = 0 \<longrightarrow> cs = map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)] \<and>
      (\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out cap' u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and> (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
        (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (u_out +\<^sub>p int j) = inp ! j)))"
proof -
  obtain t cs where z: "reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) (Result 0) t"
      "gunzip cs = Some (inp, length cs)" "unat (gz_dst_len_'' t) = min (length cs) (unat cap)"
      "gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs"
      "\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j"
      "length cs \<le> zip_bound rs inp nm name"
    using zip_returns[OF i lv c(1) nm nmp, of stamp s] unfolding out_def by blast
  have "cs = map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)] \<and>
      (\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out cap' u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and> (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
        (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (u_out +\<^sub>p int j) = inp ! j))" if "gz_dst_overflow_'' t = 0"
  proof
    have l: "length cs \<le> unat cap"
      using z(4) that by simp
    then have n: "unat (gz_dst_len_'' t) = length cs"
      using z(3) by simp
    show "cs = map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)]"
      using z(5) l unfolding n by (intro nth_equalityI) simp_all
    have l': "length cs < in_off"
      using l c(1) name_off_ge by simp
    have n': "gz_dst_len_'' t = word_of_nat (length cs)"
      using n by (metis word_unat.Rep_inverse)
    have "length inp < 2 ^ 63"
      using i(1) in_off_le by simp
    from unzip_correct_returns[OF unzip_pre_sstate[OF l' c(2)] stack_ok_sstate[OF l'] gunzip_all_single[OF z(2)] this]
    show "\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out cap' u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and> (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
        (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (u_out +\<^sub>p int j) = inp ! j)"
      unfolding n' .
  qed
  then show ?thesis
    using z(1,2,4,6) by blast
qed

theorem zip_unzip_returns:
  fixes cap cap' stamp :: ulg
  assumes i: "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and lv: "sint lv \<in> {1..9}"
    and c: "unat cap \<le> out_off" "unat cap' \<le> out_off" and nm: "length name < name_off" "0 \<notin> set name"
    and nmp: "nm = NULL \<or> nm = PTR(8 word) (word_of_nat (base ztabs + name_off))"
  defines "out \<equiv> PTR(8 word) (word_of_nat (base ztabs + out_off))"
  shows "\<exists>t cs. reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) (Result 0) t \<and>
    gunzip cs = Some (inp, length cs) \<and> (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (gz_dst_overflow_'' t = 0 \<longrightarrow> cs = map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)] \<and>
      (\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out cap' u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and> (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
        (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (u_out +\<^sub>p int j) = inp ! j)))"
  using zip_unzip_aux[OF assms(1-8), of stamp s s'] unfolding out_def by blast

text \<open>
  The overflow flag is 0 whenever the output buffer has at least \<^const>\<open>zip_bound\<close> bytes: then \<open>zip\<close>
  writes the whole compressed file, and \<open>unzip\<close>, run on the bytes that \<open>zip\<close> wrote, returns 0 and the original input.
\<close>

theorem zip_unzip_returns_bound:
  fixes cap cap' stamp :: ulg
  assumes i: "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and lv: "sint lv \<in> {1..9}"
    and c: "unat cap \<le> out_off" "unat cap' \<le> out_off" and nm: "length name < name_off" "0 \<notin> set name"
    and nmp: "nm = NULL \<or> nm = PTR(8 word) (word_of_nat (base ztabs + name_off))"
    and b: "zip_bound rs inp nm name \<le> unat cap"
  defines "out \<equiv> PTR(8 word) (word_of_nat (base ztabs + out_off))"
  shows "\<exists>t cs. reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) (Result 0) t \<and>
    gunzip cs = Some (inp, length cs) \<and> gz_dst_overflow_'' t = 0 \<and>
    cs = map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)] \<and>
    (\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out cap' u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and> (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
        (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (u_out +\<^sub>p int j) = inp ! j))"
proof -
  obtain t cs where z: "reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) (Result 0) t"
      "gunzip cs = Some (inp, length cs)" "length cs \<le> zip_bound rs inp nm name"
      "gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs"
      "gz_dst_overflow_'' t = 0 \<longrightarrow> cs = map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)] \<and>
      (\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out cap' u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and> (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
        (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (u_out +\<^sub>p int j) = inp ! j))"
    using zip_unzip_aux[OF i lv c nm nmp, of stamp s s'] unfolding out_def by blast
  have "gz_dst_overflow_'' t = 0"
    using z(3,4) b by simp
  then show ?thesis
    using z(1,2,5) by blast
qed

text \<open>
  A closed instance, without any assumption: \<open>zip\<close>, run on the input \<open>[1, 2, 3]\<close> at level 6 with the name \<open>a\<close> and an
  output buffer of 1000 bytes, returns 0 without overflow (the bound \<open>zip_size False 3 2\<close> is 603), and
  \<open>unzip\<close>, run on the bytes that \<open>zip\<close> wrote, returns 0 and \<open>[1, 2, 3]\<close>.
\<close>

theorem zip_unzip_instance:
  "\<exists>t cs. reaches (zip' ex_src 3 ex_out 1000 ex_work ex_name stamp) ex_state (Result 0) t \<and>
     gz_dst_overflow_'' t = 0 \<and> cs = map (\<lambda>j. heap_w8 t (ex_out +\<^sub>p int j)) [0 ..< unat (gz_dst_len_'' t)] \<and>
     (\<exists>t'. reaches (unzip' u_in (gz_dst_len_'' t) u_out 1000 u_work) (sstate cs s') (Result 0) t' \<and>
        unat (gz_dst_len_'' t') = 3 \<and> gz_dst_overflow_'' t' = 0 \<and> (\<forall>j < 3. heap_w8 t' (u_out +\<^sub>p int j) = [1, 2, 3] ! j))"
proof -
  have b: "zip_bound (0 :: 32 signed word) [1, 2, 3 :: byte] ex_name [0x61 :: byte] \<le> unat (1000 :: ulg)"
    using name_ptr_nz by (simp add: zip_bound_def zip_size_def zip_blocks_def deflate_bound_def)
  have a: "length [1, 2, 3 :: byte] < in_off" "(0 :: 32 signed word) \<noteq> 0 \<longrightarrow> length [1, 2, 3 :: byte] < 2 ^ 54"
      "sint (6 :: 32 signed word) \<in> {1..9}" "unat (1000 :: ulg) \<le> out_off" "length [0x61 :: byte] < name_off" "0 \<notin> set [0x61 :: byte]"
    using name_off_ge by simp_all
  from zip_unzip_returns_bound[OF a(1-4,4,5,6) disjI2[OF refl] b, of stamp undefined s'] show ?thesis
    by (simp add: numeral_3_eq_3) blast
qed

end

end
