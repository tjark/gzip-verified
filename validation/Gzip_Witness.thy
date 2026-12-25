theory Gzip_Witness
  imports Gzip.Gzip_Start Gzip.Gzip_Returns
begin

text \<open>
  The main theorems of the development have many assumptions about the memory layout and the state. This
  theory shows that they can be met: it constructs a heap typing and a state in which all assumptions of
  \<open>zip_round_trip\<close> hold (\<open>zip_assms_witness\<close>, \<open>zip_assms_satisfiable\<close>, \<open>zip_round_trip_instance\<close>), and one in
  which the precondition of \<open>unzip\<close> holds (\<open>unzip_pre_witness\<close>, \<open>unzip_pre_satisfiable\<close>), and it shows that
  \<open>zip\<close> reaches a final state from the former (\<open>zip_returns\<close>). The theory is the same for all five
  architectures; sizes are fractions of the address space.
\<close>

section \<open>Heap typings with given objects\<close>

text \<open>An object is a C type together with its (natural number) start address.\<close>

type_synonym obj = "typ_uinfo \<times> nat"

definition ospan :: "obj \<Rightarrow> nat set" where
  "ospan ob = {snd ob ..< snd ob + size_td (fst ob)}"

definition good_objs :: "obj set \<Rightarrow> bool" where
  "good_objs Obs \<longleftrightarrow> (\<forall>ob \<in> Obs. wf_size_desc (fst ob) \<and> size_td (fst ob) < addr_card \<and>
     snd ob + size_td (fst ob) \<le> addr_card) \<and> (\<forall>ob \<in> Obs. \<forall>ob' \<in> Obs. ob \<noteq> ob' \<longrightarrow> ospan ob \<inter> ospan ob' = {})"

definition no_typing :: heap_typ_desc where
  "no_typing = (\<lambda>_. (False, Map.empty))"

text \<open>
  The buffers of the witness lie at offsets that are fractions of the address space: the name at
  \<open>name_off\<close>, the output buffer at \<open>out_off\<close> and the input at \<open>in_off\<close>, which are \<open>1/128\<close>, \<open>1/64\<close> and
  \<open>1/32\<close> of the address space. With 64-bit addresses these are \<open>2 ^ 57\<close>, \<open>2 ^ 58\<close> and \<open>2 ^ 59\<close>, with
  32-bit addresses \<open>2 ^ 25\<close>, \<open>2 ^ 26\<close> and \<open>2 ^ 27\<close>.

  The results below hold for inputs shorter than \<open>in_off\<close> bytes, output buffers of at most \<open>out_off\<close> bytes and
  names shorter than \<open>name_off\<close> bytes. With 64-bit addresses, \<open>in_off = 2 ^ 59\<close> is the bound of the main theorem
  \<open>zip_round_trip\<close>, so every input that the theorem covers is covered here. With 32-bit addresses, only
  inputs shorter than \<open>2 ^ 27\<close> bytes (128 MB) are covered, although the main theorem allows any input that
  fits into a buffer. Some such restriction is unavoidable there: the input, the output buffer, the work area
  and the constant tables must all fit into the \<open>2 ^ 32\<close> bytes of the address space without overlapping,
  wherever the tables are.
\<close>

definition name_off :: nat where
  "name_off = 2 ^ (LENGTH(addr_bitsize) - 7)"

abbreviation out_off :: nat where "out_off \<equiv> 2 * name_off"
abbreviation in_off :: nat where "in_off \<equiv> 4 * name_off"

lemma off_values: "out_off = 2 ^ (LENGTH(addr_bitsize) - 6)" "in_off = 2 ^ (LENGTH(addr_bitsize) - 5)"
  by (simp_all add: name_off_def)

lemma off_values_64: "name_off = 2 ^ 57" "out_off = 2 ^ 58" "in_off = 2 ^ 59"
  if_architecture_by (ARM64, RISCV64, X64) (simp_all add: name_off_def)

lemma off_values_32: "name_off = 2 ^ 25" "out_off = 2 ^ 26" "in_off = 2 ^ 27"
  if_architecture_by (ARM, ARM_HYP) (simp_all add: name_off_def)

lemma card_off: "addr_card = 128 * name_off"
  by (simp add: addr_card_def card_word name_off_def)

text \<open>The fixed work area of the witness (below offset \<open>0x1200000\<close>) fits below the name.\<close>

lemma name_off_ge: "0x2000000 \<le> name_off"
  by (simp add: name_off_def)

lemma in_off_le: "in_off \<le> 2 ^ 59"
  by (simp add: name_off_def)

lemma in_off_dvd: "8 dvd in_off"
  by (simp add: name_off_def)

lemma unat_addr: "m < addr_card \<Longrightarrow> unat (word_of_nat m :: addr) = m"
  by (simp add: addr_card_def card_word unat_of_nat_eq)

definition typing_of :: "obj set \<Rightarrow> heap_typ_desc" where
  "typing_of Obs = (\<lambda>a. if \<exists>ob \<in> Obs. unat a \<in> ospan ob
     then (let ob = (SOME ob. ob \<in> Obs \<and> unat a \<in> ospan ob) in
       ptr_force_type_u (fst ob) (word_of_nat (snd ob)) no_typing a)
     else no_typing a)"

lemma typing_of_valid:
  assumes g: "good_objs Obs" and m: "(t, m) \<in> Obs"
  shows "valid_root_footprint (typing_of Obs) (word_of_nat m) t"
proof -
  have w: "wf_size_desc t" "size_td t < addr_card" "m + size_td t \<le> addr_card"
    using g m by (auto simp: good_objs_def)
  have "typing_of Obs a = ptr_force_type_u t (word_of_nat m) no_typing a" if a: "a \<in> {word_of_nat m ..+ size_td t}" for a
  proof -
    obtain k where k: "a = word_of_nat m + word_of_nat k" "k < size_td t"
      using intvlD[OF a] by blast
    then have "a = word_of_nat (m + k)"
      by simp
    moreover have "m + k < addr_card"
      using k(2) w(3) by linarith
    ultimately have "unat a = m + k"
      by (simp only: unat_addr)
    then have i: "unat a \<in> ospan (t, m)"
      using k by (simp add: ospan_def)
    have "(SOME ob. ob \<in> Obs \<and> unat a \<in> ospan ob) = (t, m)"
    proof (rule some_equality)
      fix ob
      assume ob: "ob \<in> Obs \<and> unat a \<in> ospan ob"
      show "ob = (t, m)"
      proof (rule ccontr)
        assume "ob \<noteq> (t, m)"
        then have "ospan ob \<inter> ospan (t, m) = {}"
          using g m ob by (simp add: good_objs_def)
        then show False
          using ob i by blast
      qed
    qed (use i m in simp)
    then show ?thesis
      using i m unfolding typing_of_def by (auto simp: Let_def)
  qed
  then show ?thesis
    using valid_root_footprint_cong_state[OF w(1)] valid_root_footprint_ptr_force_type_u[OF w(1,2)] by metis
qed

lemma typing_of_ptr:
  assumes "good_objs Obs" "(typ_uinfo_t TYPE('a::mem_type), m) \<in> Obs" "c_guard (PTR('a) (word_of_nat m))"
  shows "root_ptr_valid (typing_of Obs) (PTR('a) (word_of_nat m))"
  using typing_of_valid[OF assms(1,2)] assms(3) by (simp add: root_ptr_valid_def)

lemma c_guard_nat:
  assumes "0 < m" "m + size_of TYPE('a::mem_type) \<le> addr_card" "align_of TYPE('a) dvd m"
  shows "c_guard (PTR('a) (word_of_nat m))"
proof -
  have s: "0 < size_of TYPE('a)"
    by simp
  have u: "unat (word_of_nat m :: addr) = m"
    by (rule unat_addr) (use assms(2) s in linarith)
  have "0 \<notin> {word_of_nat m :: addr ..+ size_of TYPE('a)}"
  proof
    assume "0 \<in> {word_of_nat m :: addr ..+ size_of TYPE('a)}"
    then obtain k where k: "0 = (word_of_nat m + word_of_nat k :: addr)" "k < size_of TYPE('a)"
      using intvlD by blast
    then have "unat (word_of_nat (m + k) :: addr) = 0"
      by simp
    moreover have "unat (word_of_nat (m + k) :: addr) = m + k"
      by (rule unat_addr) (use k(2) assms(2) in linarith)
    ultimately show False
      using assms(1) by simp
  qed
  then show ?thesis
    using assms(3) u by (simp add: c_guard_def c_null_guard_def ptr_aligned_def)
qed

lemma ospan_ptr:
  fixes p :: "'a::mem_type ptr"
  assumes "x \<in> ospan (typ_uinfo_t TYPE('a), unat (ptr_val p))"
  shows "word_of_nat x \<in> ptr_span p"
proof -
  obtain k where "x = unat (ptr_val p) + k" "k < size_of TYPE('a)"
    using assms by (auto simp: ospan_def size_of_def le_iff_add)
  then show ?thesis
    by (simp add: intvlI)
qed

lemma ospan_disj:
  fixes p :: "'a::mem_type ptr" and q :: "'b::mem_type ptr"
  assumes "ptr_span p \<inter> ptr_span q = {}"
  shows "ospan (typ_uinfo_t TYPE('a), unat (ptr_val p)) \<inter> ospan (typ_uinfo_t TYPE('b), unat (ptr_val q)) = {}"
proof (rule equals0I)
  fix x
  assume x: "x \<in> ospan (typ_uinfo_t TYPE('a), unat (ptr_val p)) \<inter> ospan (typ_uinfo_t TYPE('b), unat (ptr_val q))"
  have "word_of_nat x \<in> ptr_span p \<inter> ptr_span q"
    using ospan_ptr[OF IntD1[OF x]] ospan_ptr[OF IntD2[OF x]] by (rule IntI)
  then show False
    unfolding assms by (rule emptyE)
qed

lemma c_guard_obj:
  fixes p :: "'a::mem_type ptr"
  assumes "c_guard p"
  shows "unat (ptr_val p) + size_td (typ_uinfo_t TYPE('a)) \<le> addr_card"
  using c_guard_no_wrap'[OF assms] by (simp add: size_of_def)

section \<open>A free block of \<open>2 * D\<close> bytes\<close>

text \<open>At most eight objects of at most \<open>D\<close> bytes cannot meet all of the 30 blocks of \<open>2 * D\<close> bytes that start at
  \<open>D, 2 * D, \<dots>, 30 * D\<close>: each object meets at most three of them. Below, \<open>D\<close> is \<^term>\<open>in_off\<close>, so that the
  blocks have 1/16 of the address space and the last one ends where the address space ends.\<close>

lemma block_div:
  fixes a :: nat
  assumes "a \<le> x" "x < a + s" "k * D \<le> x" "x < k * D + 2 * D" "s \<le> D" "0 < D"
  shows "k \<in> {a div D - 1, a div D, a div D + 1}"
proof -
  have a: "a div D * D \<le> a" "a < (a div D + 1) * D"
    using dividend_less_div_times[OF assms(6), of a] by (simp_all add: algebra_simps)
  have "k * D < (a div D + 2) * D"
    using a assms by (simp add: algebra_simps)
  then have "k < a div D + 2"
    unfolding mult_less_cancel2 by blast
  moreover have "a div D * D < (k + 2) * D"
    by (rule le_less_trans[OF order_trans[OF a(1) assms(1)]]) (use assms(4) in \<open>simp add: algebra_simps\<close>)
  then have "a div D < k + 2"
    unfolding mult_less_cancel2 by blast
  ultimately show ?thesis
    by auto
qed

lemma free_block:
  fixes T :: "obj set"
  assumes f: "finite T" and c: "card T \<le> 8" and s: "\<forall>ob \<in> T. size_td (fst ob) \<le> D" and D: "0 < D"
  shows "\<exists>k. 1 \<le> k \<and> k \<le> 30 \<and> (\<forall>ob \<in> T. ospan ob \<inter> {k * D ..< k * D + 2 * D} = {})"
proof -
  define A where "A = (\<Union>ob \<in> T. {snd ob div D - 1, snd ob div D, snd ob div D + 1 :: nat})"
  have "card A \<le> (\<Sum>ob \<in> T. card {snd ob div D - 1, snd ob div D, snd ob div D + 1 :: nat})"
    unfolding A_def by (rule card_UN_le[OF f])
  also have "\<dots> \<le> (\<Sum>ob \<in> T. 3)"
    by (rule sum_mono) (simp add: card_insert_if)
  also have "\<dots> < card {1..30 :: nat}"
    using c by simp
  finally have "card A < card {1..30 :: nat}" .
  moreover have "finite A"
    unfolding A_def using f by simp
  ultimately have "\<not> {1..30} \<subseteq> A"
    using card_mono by (metis not_less)
  then obtain k where "k \<in> {1..30}" and A: "k \<notin> A"
    by blast
  then have k: "1 \<le> k" "k \<le> 30"
    by simp_all
  have "ospan ob \<inter> {k * D ..< k * D + 2 * D} = {}" if o: "ob \<in> T" for ob
  proof (rule ccontr)
    assume "ospan ob \<inter> {k * D ..< k * D + 2 * D} \<noteq> {}"
    then obtain x where "x \<in> ospan ob \<inter> {k * D ..< k * D + 2 * D}"
      by blast
    then have x: "snd ob \<le> x" "x < snd ob + size_td (fst ob)" "k * D \<le> x" "x < k * D + 2 * D"
      by (simp_all add: ospan_def)
    have "size_td (fst ob) \<le> D"
      using s o by blast
    from block_div[OF x this D] A o show False
      unfolding A_def by auto
  qed
  then show ?thesis
    using k by blast
qed

section \<open>The objects of the caller\<close>

text \<open>
  All buffers lie in one block of \<open>2 * in_off\<close> bytes (1/16 of the address space) at \<open>B\<close>, at these offsets: the \<open>gz_work\<close> object
  at 0, \<open>window\<close> at \<open>0x10000\<close>, \<open>prev\<close> at \<open>0x20000\<close>, \<open>outbuf\<close> at \<open>0x40000\<close>, \<open>inbuf\<close> at \<open>0x48000\<close>, \<open>d_buf\<close>
  at \<open>0x50000\<close>, \<open>hdr\<close> at \<open>0x60000\<close>, \<open>huft_pool\<close> at \<open>0x1000000\<close>, the name at \<open>name_off\<close>, the output buffer at
  \<open>out_off\<close> and the input at \<open>in_off\<close>.
\<close>

abbreviation (input) at8 :: "nat \<Rightarrow> 8 word ptr" where "at8 m \<equiv> PTR(8 word) (word_of_nat m)"
abbreviation (input) at16 :: "nat \<Rightarrow> 16 word ptr" where "at16 m \<equiv> PTR(16 word) (word_of_nat m)"

definition bytes_off :: "nat set" where
  "bytes_off = {0x10000 ..< 0x20000} \<union> {0x40000 ..< 0x50000} \<union> {0x60000 ..< 0x60010} \<union> {name_off ..< 2 * in_off}"

definition shorts_off :: "nat set" where
  "shorts_off = {0x10000 ..< 0x20000} \<union> {0x28000 ..< 0x30000}"

definition robjs :: "nat \<Rightarrow> obj set" where
  "robjs B = {(typ_uinfo_t TYPE(gz_work_C), B)} \<union> (\<lambda>i. (typ_uinfo_t TYPE(8 word), B + i)) ` bytes_off \<union>
     (\<lambda>i. (typ_uinfo_t TYPE(16 word), B + 2 * i)) ` shorts_off \<union>
     (\<lambda>i. (typ_uinfo_t TYPE(huft_C), B + 0x1000000 + 8 * i)) ` {..< 0x40000}"

text \<open>\<open>gz_work\<close> consists of seven pointers: 56 bytes with 64-bit addresses, 28 bytes with 32-bit addresses.\<close>

lemma sizes: "size_of TYPE(gz_work_C) \<le> 56" "align_of TYPE(gz_work_C) dvd 8" "size_of TYPE(huft_C) = 8"
    "align_of TYPE(huft_C) = 4" "align_of TYPE(16 word) = 2" "align_of TYPE(8 word) = 1"
  by simp_all

lemma robjs_ospan:
  assumes "ob \<in> robjs B"
  shows "wf_size_desc (fst ob)" "size_td (fst ob) \<le> 56" "ospan ob \<subseteq> {B ..< B + 2 * in_off}"
  using assms name_off_ge by (auto simp: robjs_def ospan_def typ_uinfo_size bytes_off_def shorts_off_def)

lemma robjs_disj:
  assumes "ob \<in> robjs B" "ob' \<in> robjs B" "ob \<noteq> ob'"
  shows "ospan ob \<inter> ospan ob' = {}"
  using assms name_off_ge by (auto simp: robjs_def ospan_def typ_uinfo_size bytes_off_def shorts_off_def)

lemma good_union:
  assumes T: "good_objs T" and fr: "\<forall>ob \<in> T. ospan ob \<inter> {B ..< B + 2 * in_off} = {}" and B: "B + 2 * in_off \<le> addr_card"
  shows "good_objs (T \<union> robjs B)"
proof -
  have b: "size_td (fst ob) < addr_card \<and> snd ob + size_td (fst ob) \<le> addr_card" if o: "ob \<in> robjs B" for ob
  proof -
    have "0 < size_td (fst ob)"
      using robjs_ospan(1)[OF o] by (rule wf_size_desc_gt)
    then have "snd ob + size_td (fst ob) - 1 \<in> ospan ob"
      by (auto simp: ospan_def)
    then have "snd ob + size_td (fst ob) - 1 < B + 2 * in_off"
      using robjs_ospan(3)[OF o] by auto
    then show ?thesis
      using robjs_ospan(2)[OF o] B name_off_ge by (simp add: card_off)
  qed
  have d: "ospan ob \<inter> ospan ob' = {}" if "ob \<in> T" "ob' \<in> robjs B" for ob ob'
    using robjs_ospan(3)[OF that(2)] fr that(1) by blast
  show ?thesis
    unfolding good_objs_def
  proof (intro conjI ballI impI)
    fix ob
    assume "ob \<in> T \<union> robjs B"
    then have "wf_size_desc (fst ob) \<and> size_td (fst ob) < addr_card \<and> snd ob + size_td (fst ob) \<le> addr_card"
    proof
      assume "ob \<in> T"
      then show ?thesis
        using T unfolding good_objs_def by blast
    next
      assume "ob \<in> robjs B"
      then show ?thesis
        using b robjs_ospan(1) by blast
    qed
    then show "wf_size_desc (fst ob)" "size_td (fst ob) < addr_card" "snd ob + size_td (fst ob) \<le> addr_card"
      by blast+
  next
    fix ob ob'
    assume "ob \<in> T \<union> robjs B" "ob' \<in> T \<union> robjs B" "ob \<noteq> ob'"
    then show "ospan ob \<inter> ospan ob' = {}"
      using T d[of ob ob'] d[of ob' ob] robjs_disj[of ob B ob'] by (auto simp: good_objs_def)
  qed
qed

lemma ptr8_add: "at8 m +\<^sub>p int i = at8 (m + i)"
  by (simp add: ptr_add_def)

lemma ptr16_add: "at16 m +\<^sub>p int i = at16 (m + 2 * i)"
  by (simp add: ptr_add_def)

lemma huft_add: "PTR(huft_C) (word_of_nat m) +\<^sub>p int i = PTR(huft_C) (word_of_nat (m + 8 * i))"
  by (simp add: ptr_add_def)

lemma nat_ptr_eq:
  "m < addr_card \<Longrightarrow> m' < addr_card \<Longrightarrow> PTR('a) (word_of_nat m) = PTR('a) (word_of_nat m') \<longleftrightarrow> m = m'"
  by (auto simp: word_unat_eq_iff unat_addr)

section \<open>The witness state\<close>

definition wwork :: "nat \<Rightarrow> gz_work_C" where
  "wwork B = gz_work_C.gz_work_C (at8 (B + 0x48000)) (at8 (B + 0x40000)) (at16 (B + 0x50000)) (at8 (B + 0x10000))
     (at16 (B + 0x20000)) (PTR(huft_C) (word_of_nat (B + 0x1000000))) (at8 (B + 0x60000))"

definition wbytes :: "nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> 8 word ptr \<Rightarrow> byte" where
  "wbytes B inp name q = (let m = unat (ptr_val q) in
     if B + in_off \<le> m \<and> m < B + in_off + length inp then inp ! (m - (B + in_off))
     else if B + name_off \<le> m \<and> m < B + name_off + length name then name ! (m - (B + name_off)) else 0)"

text \<open>The state before \<open>init'globals\<close>; the components that do not matter are those of an arbitrary state \<open>s\<close>.\<close>

definition wstate :: "obj set \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "wstate T B inp name s = s\<lparr>heap_typing := typing_of (T \<union> robjs B), heap_w8 := wbytes B inp name,
     heap_gz_work_C := (\<lambda>_. wwork B), trees_'' := Gzip_C.trees_initial_value\<rparr>"

lemma wstate_sel [simp]:
  "heap_typing (wstate T B inp name s) = typing_of (T \<union> robjs B)"
  "heap_w8 (wstate T B inp name s) = wbytes B inp name"
  "heap_gz_work_C (wstate T B inp name s) = (\<lambda>_. wwork B)"
  "trees_'' (wstate T B inp name s) = Gzip_C.trees_initial_value"
  by (simp_all add: wstate_def)

lemma wwork_sel [simp]:
  "inbuf_C (wwork B) = at8 (B + 0x48000)" "outbuf_C (wwork B) = at8 (B + 0x40000)"
  "d_buf_C (wwork B) = at16 (B + 0x50000)" "window_C (wwork B) = at8 (B + 0x10000)"
  "prev_C (wwork B) = at16 (B + 0x20000)" "huft_pool_C (wwork B) = PTR(huft_C) (word_of_nat (B + 0x1000000))"
  "hdr_C (wwork B) = at8 (B + 0x60000)"
  by (simp_all add: wwork_def)

lemma in_buf_nat:
  assumes "m + n \<le> addr_card" "m' < addr_card"
  shows "in_buf (at8 m) n (at8 m') \<longleftrightarrow> m \<le> m' \<and> m' < m + n"
proof -
  have "at8 m' = at8 m +\<^sub>p int j \<longleftrightarrow> m' = m + j" if "j < n" for j
    unfolding ptr8_add using that assms by (subst nat_ptr_eq) auto
  then have "in_buf (at8 m) n (at8 m') \<longleftrightarrow> (\<exists>j < n. m' = m + j)"
    unfolding in_buf_def by blast
  then show ?thesis
    by (auto simp: le_iff_add)
qed

lemma block_bounds:
  assumes "1 \<le> k" "k \<le> (30 :: nat)"
  shows "0 < k * in_off" "k * in_off + 2 * in_off \<le> addr_card" "8 dvd k * in_off" "4 dvd k * in_off" "2 dvd k * in_off"
proof -
  have "1 * in_off \<le> k * in_off" "k * in_off \<le> 30 * in_off"
    by (intro mult_le_mono1 assms)+
  then show "0 < k * in_off" "k * in_off + 2 * in_off \<le> addr_card"
    using name_off_ge by (simp_all add: card_off)
  show "8 dvd k * in_off"
    by (rule dvd_mult) (rule in_off_dvd)
  then show "4 dvd k * in_off" "2 dvd k * in_off"
    by (rule dvd_trans[rotated], simp)+
qed

method nobuf = (subst in_buf_nat; simp add: card_off)

locale block = gzip_all_global_addresses +
  fixes T :: "obj set" and B k :: nat
  assumes T: "good_objs T" and free: "\<forall>ob \<in> T. ospan ob \<inter> {B ..< B + 2 * in_off} = {}"
    and Bk: "B = k * in_off" and k: "1 \<le> k" "k \<le> 30"
begin

lemma B: "0 < B" "B + 2 * in_off \<le> addr_card" "8 dvd B" "4 dvd B" "2 dvd B"
  using block_bounds[OF k] unfolding Bk by simp_all

lemmas Bn = B name_off_ge

lemma good: "good_objs (T \<union> robjs B)"
  by (rule good_union[OF T free B(2)])

lemma v8: "i \<in> bytes_off \<Longrightarrow> ptr_valid (typing_of (T \<union> robjs B)) (at8 (B + i))"
  by (rule root_ptr_valid_ptr_valid, rule typing_of_ptr[OF good], force simp: robjs_def, rule c_guard_nat)
    (use Bn in \<open>auto simp: card_off bytes_off_def\<close>)

lemma v8o: "a + j \<in> bytes_off \<Longrightarrow> ptr_valid (typing_of (T \<union> robjs B)) (at8 (B + a + j))"
  using v8[of "a + j"] by (simp only: add.assoc)

lemma v16: "i \<in> shorts_off \<Longrightarrow> ptr_valid (typing_of (T \<union> robjs B)) (at16 (B + 2 * i))"
  by (rule root_ptr_valid_ptr_valid, rule typing_of_ptr[OF good], force simp: robjs_def, rule c_guard_nat)
    (use Bn in \<open>auto simp: card_off shorts_off_def\<close>)

lemma vhuft: "i < 0x40000 \<Longrightarrow> ptr_valid (typing_of (T \<union> robjs B)) (PTR(huft_C) (word_of_nat (B + 0x1000000 + 8 * i)))"
  by (rule root_ptr_valid_ptr_valid, rule typing_of_ptr[OF good], force simp: robjs_def, rule c_guard_nat)
    (use Bn in \<open>auto simp: card_off\<close>)

lemma vwork: "ptr_valid (typing_of (T \<union> robjs B)) (PTR(gz_work_C) (word_of_nat B))"
  by (rule root_ptr_valid_ptr_valid, rule typing_of_ptr[OF good], force simp: robjs_def, rule c_guard_nat)
    (use Bn in \<open>auto simp: card_off\<close>)

method layout = (rule vwork | (rule v8o, simp add: bytes_off_def) | nobuf)

method noname = (erule notE, rule refl)

lemma bytes_inp: "length inp \<le> in_off \<Longrightarrow> bytes_at (wstate T B inp name s) (at8 (B + in_off)) inp"
  using Bn unfolding bytes_at_def ptr8_add wstate_sel
  by (auto simp: add.assoc wbytes_def Let_def unat_addr card_off simp del: of_nat_add intro!: v8 simp: bytes_off_def)

lemma name_wstate:
  assumes n: "length name < name_off" "0 \<notin> set name" and l: "unat cap \<le> out_off" and nm: "nm = NULL \<or> nm = at8 (B + name_off)"
  shows "name_ok (wstate T B inp name s) nm name"
    and "nm \<noteq> NULL \<longrightarrow> (\<forall>k \<le> length name. \<not> in_buf (outbuf_C (heap_gz_work_C (wstate T B inp name s) work)) 32768 (nm +\<^sub>p int k) \<and>
        \<not> in_buf (at8 (B + out_off)) (unat cap) (nm +\<^sub>p int k))"
proof -
  have "bytes_at (wstate T B inp name s) (at8 (B + name_off)) (name @ [0])"
    using Bn n(1) unfolding bytes_at_def ptr8_add wstate_sel
    by (auto simp: add.assoc wbytes_def Let_def unat_addr card_off nth_append simp del: of_nat_add intro!: v8 simp: bytes_off_def)
  moreover have "\<not> in_buf (at8 (B + 0x40000)) 32768 (at8 (B + name_off + i))"
      "\<not> in_buf (at8 (B + out_off)) (unat cap) (at8 (B + name_off + i))" if "i \<le> length name" for i
    using that n(1) l Bn by (subst in_buf_nat; simp add: card_off)+
  moreover have "Suc (length name) < 2 ^ LENGTH(addr_bitsize)"
    using n(1) card_off by (simp add: addr_card_def card_word)
  ultimately have a: "nm \<noteq> NULL \<longrightarrow> bytes_at (wstate T B inp name s) nm (name @ [0]) \<and> 0 \<notin> set name \<and>
     Suc (length name) < 2 ^ LENGTH(addr_bitsize) \<and>
     (\<forall>k \<le> length name. \<not> in_buf (outbuf_C (heap_gz_work_C (wstate T B inp name s) work)) 32768 (nm +\<^sub>p int k) \<and>
        \<not> in_buf (at8 (B + out_off)) (unat cap) (nm +\<^sub>p int k))"
    using nm n unfolding wstate_sel wwork_sel by (metis ptr8_add)
  show "name_ok (wstate T B inp name s) nm name"
    using a unfolding name_ok_def by blast
  show "nm \<noteq> NULL \<longrightarrow> (\<forall>k \<le> length name. \<not> in_buf (outbuf_C (heap_gz_work_C (wstate T B inp name s) work)) 32768 (nm +\<^sub>p int k) \<and>
        \<not> in_buf (at8 (B + out_off)) (unat cap) (nm +\<^sub>p int k))"
    using a by blast
qed

lemma zip_mem_wstate:
  assumes i: "length inp < in_off" and l: "unat cap \<le> out_off"
  shows "zip_mem (wstate T B inp name s) (at8 (B + in_off)) inp NULL [] (at8 (B + out_off)) cap (PTR(gz_work_C) (word_of_nat B))"
proof -
  have p: "at16 (B + 0x20000 + 2 * j) = at16 (B + 2 * (0x10000 + j))" "at16 (B + 0x50000 + 2 * j) = at16 (B + 2 * (0x28000 + j))" for j
    by (simp_all add: algebra_simps)
  have w: "ptr_valid (typing_of (T \<union> robjs B)) (at16 (B + 0x20000 + 2 * j))" if "j < 65536" for j
    unfolding p by (rule v16) (use that in \<open>simp add: shorts_off_def\<close>)
  have d: "ptr_valid (typing_of (T \<union> robjs B)) (at16 (B + 0x50000 + 2 * j))" if "j < 32768" for j
    unfolding p by (rule v16) (use that in \<open>simp add: shorts_off_def\<close>)
  have n: "at16 (B + 0x20000 + 2 * j) \<noteq> at16 (B + 0x50000 + 2 * j')" if "j < 65536" "j' < 32768" for j j'
    using that Bn by (subst nat_ptr_eq) (auto simp: card_off)
  show ?thesis
    unfolding zip_mem_def Let_def valid_buf_def ptr8_add ptr16_add wstate_sel wwork_sel
    apply (insert i l Bn)
    apply (intro conjI allI impI)
    apply (noname | layout | (rule w d n; assumption))+
    done
qed

lemma unzip_mem_wstate:
  assumes i: "length cs < in_off" and l: "unat cap \<le> out_off" and n: "unat n = length cs"
  shows "unzip_mem (wstate T B cs name s) (at8 (B + in_off)) cs n (at8 (B + out_off)) cap (PTR(gz_work_C) (word_of_nat B))"
  unfolding unzip_mem_def Let_def valid_buf_def ptr8_add huft_add wstate_sel wwork_sel
  apply (insert i l n Bn bytes_inp[of cs name s])
  apply (intro conjI allI impI)
  apply (layout | (rule vhuft; assumption) | simp)+
  done

end

section \<open>The assumptions of the main theorem can be met\<close>

text \<open>
  The addresses of the constant tables are constants without any axioms. For the compressor, the
  following is all that is added to the assumption of the development: the three tables that it
  reads are C objects at non-null, aligned addresses (\<^const>\<open>c_guard\<close>) and do not overlap. A linker
  guarantees both.
\<close>

locale gzip_zip_placed = gzip_all_global_addresses +
  assumes guard_l: "c_guard extra_lbits_'" and guard_d: "c_guard extra_dbits_'" and guard_b: "c_guard extra_blbits_'"
    and disj_ld: "ptr_span extra_lbits_' \<inter> ptr_span extra_dbits_' = {}"
    and disj_lb: "ptr_span extra_lbits_' \<inter> ptr_span extra_blbits_' = {}"
    and disj_db: "ptr_span extra_dbits_' \<inter> ptr_span extra_blbits_' = {}"

text \<open>The object at a pointer.\<close>

definition pobj :: "'a::mem_type ptr \<Rightarrow> obj" where
  "pobj p = (typ_uinfo_t TYPE('a), unat (ptr_val p))"

lemma pobj_size: "size_td (fst (pobj (p :: 'a::mem_type ptr))) = size_of TYPE('a)"
  by (simp add: pobj_def size_of_def)

lemma pobj_good:
  "c_guard (p :: 'a::mem_type ptr) \<Longrightarrow> wf_size_desc (fst (pobj p)) \<and> size_td (fst (pobj p)) < addr_card \<and>
     snd (pobj p) + size_td (fst (pobj p)) \<le> addr_card"
  using c_guard_no_wrap'[of p] unfolding pobj_size by (simp add: pobj_def)

lemma pobj_disj: "ptr_span p \<inter> ptr_span q = {} \<Longrightarrow> ospan (pobj p) \<inter> ospan (pobj q) = {}"
  unfolding pobj_def by (rule ospan_disj)

lemma pobj_valid:
  fixes p :: "'a::mem_type ptr"
  assumes "good_objs Obs" "pobj p \<in> Obs" "c_guard p"
  shows "root_ptr_valid (typing_of Obs) p"
  using typing_of_ptr[of Obs "unat (ptr_val p)", where 'a = 'a] assms by (simp add: pobj_def)

lemma good_insert:
  assumes "good_objs Obs" "wf_size_desc (fst ob) \<and> size_td (fst ob) < addr_card \<and> snd ob + size_td (fst ob) \<le> addr_card"
    and d: "\<forall>ob' \<in> Obs. ospan ob \<inter> ospan ob' = {}"
  shows "good_objs (insert ob Obs)"
  unfolding good_objs_def
proof (intro conjI ballI impI)
  fix x
  assume "x \<in> insert ob Obs"
  then have "wf_size_desc (fst x) \<and> size_td (fst x) < addr_card \<and> snd x + size_td (fst x) \<le> addr_card"
    using assms(1,2) unfolding good_objs_def by blast
  then show "wf_size_desc (fst x)" "size_td (fst x) < addr_card" "snd x + size_td (fst x) \<le> addr_card"
    by blast+
next
  fix x y
  assume "x \<in> insert ob Obs" "y \<in> insert ob Obs" "x \<noteq> y"
  then consider "x = ob" "y \<in> Obs" | "y = ob" "x \<in> Obs" | "x \<in> Obs" "y \<in> Obs" "x \<noteq> y"
    by blast
  then show "ospan x \<inter> ospan y = {}"
  proof cases
    case 1
    then show ?thesis
      using d by blast
  next
    case 2
    then show ?thesis
      using d by blast
  next
    case 3
    then show ?thesis
      using assms(1) unfolding good_objs_def by blast
  qed
qed

lemma good_empty: "good_objs {}"
  by (simp add: good_objs_def)

text \<open>The first of the blocks of \<open>2 * in_off\<close> bytes at \<open>in_off, 2 * in_off, \<dots>, 30 * in_off\<close> that is free of the objects in \<open>T\<close>.\<close>

definition is_free :: "obj set \<Rightarrow> nat \<Rightarrow> bool" where
  "is_free T k \<longleftrightarrow> 1 \<le> k \<and> k \<le> 30 \<and> (\<forall>ob \<in> T. ospan ob \<inter> {k * in_off ..< k * in_off + 2 * in_off} = {})"

definition base :: "obj set \<Rightarrow> nat" where
  "base T = (LEAST k. is_free T k) * in_off"

lemma base_free:
  assumes "finite T" "card T \<le> 8" "\<forall>ob \<in> T. size_td (fst ob) \<le> in_off"
  shows "is_free T (LEAST k. is_free T k)"
proof -
  have "0 < in_off"
    using name_off_ge by simp
  from free_block[OF assms this] show ?thesis
    unfolding is_free_def[symmetric] by (elim exE) (rule LeastI)
qed

context gzip_all_global_addresses
begin

text \<open>The state in which \<open>zip\<close> is called: \<^const>\<open>wstate\<close> after the assignments of \<open>init'globals\<close>
  (\<^const>\<open>ginit\<close>), with the level and \<open>rsync\<close> set.\<close>

definition zstate :: "obj set \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> 32 signed word \<Rightarrow> 32 signed word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "zstate T inp name lv rs s = rsync_''_update (\<lambda>_. rs) (level_''_update (\<lambda>_. lv) (ginit (wstate T (base T) inp name s)))"

lemma zstate_sel:
  "heap_typing (zstate T inp name lv rs s) = heap_typing (wstate T (base T) inp name s)"
  "heap_w8 (zstate T inp name lv rs s) = heap_w8 (wstate T (base T) inp name s)"
  "heap_gz_work_C (zstate T inp name lv rs s) = heap_gz_work_C (wstate T (base T) inp name s)"
  "trees_'' (zstate T inp name lv rs s) = Gzip_C.trees_initial_value"
  "level_'' (zstate T inp name lv rs s) = lv" "rsync_'' (zstate T inp name lv rs s) = rs"
  by (simp_all add: zstate_def ginit_frame)

text \<open>All assumptions of \<open>zip_round_trip\<close>, in its order.\<close>

definition zip_assms :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> gz_work_C ptr \<Rightarrow>
    8 word ptr \<Rightarrow> byte list \<Rightarrow> bool" where
  "zip_assms s p inp n out cap work nm name \<longleftrightarrow>
     bytes_at s p inp \<and> unat n = length inp \<and> length inp < 2 ^ 59 \<and> (rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54) \<and>
     zip_mem s p inp nm name out cap work \<and> etabs_ok s \<and> descs_ok s \<and> ct_ready s \<and>
     sint (level_'' s) \<in> {1..9} \<and> name_ok s nm name"

text \<open>\<^const>\<open>zip_assms\<close> implies every assumption of \<open>zip_round_trip\<close>: the proof discharges each of them
  by \<open>assumption\<close>.\<close>

lemma zip_round_trip_assms:
  assumes "zip_assms s p inp n out cap work nm name"
  shows "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound (rsync_'' s) inp nm name \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_pre s' q cs n' outp cap' work' \<longrightarrow>
       unzip' q n' outp cap' work' \<bullet> s' \<lbrace>\<lambda>r' t'.
         r' = Result 0 \<and> unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and>
         (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
         (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (outp +\<^sub>p int j) = inp ! j)\<rbrace>))\<rbrace>"
  using assms unfolding zip_assms_def by (elim conjE) (rule zip_round_trip; assumption)

lemma s32_elems:
  fixes s :: lifted_globals
  shows "IS_VALID(32 signed word[29]) s extra_lbits_' \<Longrightarrow> \<forall>i < 29. IS_VALID(32 word) s (xw ELP i)"
  "IS_VALID(32 signed word[30]) s extra_dbits_' \<Longrightarrow> \<forall>i < 30. IS_VALID(32 word) s (xw EDP i)"
  "IS_VALID(32 signed word[19]) s extra_blbits_' \<Longrightarrow> \<forall>i < 19. IS_VALID(32 word) s (xw EBP i)"
  by - (drule heap_s32'array_29.ptr_valid_imp_v heap_s32'array_30.ptr_valid_imp_v heap_s32'array_19.ptr_valid_imp_v,
      simp add: valid_array_base.valid_array_def xw_index)+

text \<open>For any set \<open>T\<close> of at most eight small disjoint objects among which are the three tables.\<close>

lemma zip_assms_zstate:
  fixes cap n :: ulg
  assumes T: "good_objs T" "finite T" "card T \<le> 8" "\<forall>ob \<in> T. size_td (fst ob) \<le> in_off"
    and tabs: "pobj extra_lbits_' \<in> T" "pobj extra_dbits_' \<in> T" "pobj extra_blbits_' \<in> T"
      "c_guard extra_lbits_'" "c_guard extra_dbits_'" "c_guard extra_blbits_'"
    and x: xcompat
    and i: "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" "unat n = length inp"
    and c: "unat cap \<le> out_off" and lv: "1 \<le> sint lv" "sint lv \<le> 9"
    and nm: "nm = NULL \<or> nm = PTR(8 word) (word_of_nat (base T + name_off))" "length name < name_off" "0 \<notin> set name"
  shows "zip_assms (zstate T inp name lv rs s) (PTR(8 word) (word_of_nat (base T + in_off))) inp n
    (PTR(8 word) (word_of_nat (base T + out_off))) cap (PTR(gz_work_C) (word_of_nat (base T))) nm name"
proof -
  let ?w = "wstate T (base T) inp name s" and ?z = "zstate T inp name lv rs s"
  interpret block T "base T" "LEAST k. is_free T k"
    by unfold_locales (use T(1) base_free[OF T(2-4)] in \<open>auto simp: is_free_def base_def\<close>)
  have f: "heap_typing ?z = heap_typing ?w" "heap_w8 ?z = heap_w8 ?w" "heap_gz_work_C ?z = heap_gz_work_C ?w"
    by (rule zstate_sel)+
  have v: "IS_VALID(32 signed word[29]) ?w extra_lbits_'" "IS_VALID(32 signed word[30]) ?w extra_dbits_'"
      "IS_VALID(32 signed word[19]) ?w extra_blbits_'"
    unfolding wstate_sel using tabs by (auto intro!: root_ptr_valid_ptr_valid pobj_valid[OF good])
  have "etabs_ok (ginit ?w)"
    unfolding ginit_etabs using s32_elems[of ?w] v x by blast
  then have et: "etabs_ok ?z"
    by (simp add: zstate_def etabs_ok_def etab_def)
  have ds: "descs_ok ?z"
    using ginit_descs[of ?w] by (simp add: zstate_def descs_ok_def)
  have cr: "ct_ready ?z"
    by (rule ct_ready_zero) (rule zstate_sel)
  show ?thesis
    unfolding zip_assms_def frame_cong[OF f] zstate_sel
    using et ds cr i lv in_off_le bytes_inp[of inp name s] zip_mem_wstate[OF i(1) c, of name s] name_wstate(1)[OF nm(2,3) c nm(1)]
      name_wstate(2)[where work = "PTR(gz_work_C) (word_of_nat (base T))", OF nm(2,3) c nm(1)]
    by (simp add: zip_mem_iff[of _ _ _ nm name])
qed

end

subsection \<open>The compressor\<close>

context gzip_zip_placed
begin

definition ztabs :: "obj set" where
  "ztabs = {pobj extra_lbits_', pobj extra_dbits_', pobj extra_blbits_'}"

lemma ztabs_good: "good_objs ztabs"
  unfolding ztabs_def
  by (intro good_insert good_empty pobj_good guard_l guard_d guard_b)
    (use pobj_disj[OF disj_ld] pobj_disj[OF disj_lb] pobj_disj[OF disj_db] in auto)

lemma ztabs_small: "finite ztabs" "card ztabs \<le> 8" "\<forall>ob \<in> ztabs. size_td (fst ob) \<le> in_off"
  using name_off_ge by (auto simp: ztabs_def pobj_size card_insert_if)

text \<open>
  The assumptions of \<open>zip_round_trip\<close> hold for every input shorter than \<open>in_off\<close> bytes (\<open>2 ^ 54\<close> with
  \<open>rsync\<close>), every level from 1 to 9, every value of \<open>rsync\<close>, every output capacity up to
  \<open>out_off\<close>, and with or without a name (of less than \<open>name_off\<close> nonzero bytes), for the given concrete state and pointers.
\<close>

theorem zip_assms_witness:
  fixes cap :: ulg
  assumes i: "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
    and c: "unat cap \<le> out_off" and lv: "sint lv \<in> {1..9}"
    and nm: "nm = NULL \<or> nm = PTR(8 word) (word_of_nat (base ztabs + name_off))" "length name < name_off" "0 \<notin> set name"
  shows "zip_assms (zstate ztabs inp name lv rs s) (PTR(8 word) (word_of_nat (base ztabs + in_off))) inp (word_of_nat (length inp))
    (PTR(8 word) (word_of_nat (base ztabs + out_off))) cap (PTR(gz_work_C) (word_of_nat (base ztabs))) nm name"
proof -
  have n: "unat (word_of_nat (length inp) :: ulg) = length inp"
    using i(1) by (simp add: unat_addr card_off)
  have lv': "1 \<le> sint lv" "sint lv \<le> 9"
    using lv by simp_all
  show ?thesis
    by (rule zip_assms_zstate[OF ztabs_good ztabs_small _ _ _ guard_l guard_d guard_b _ i n c lv' nm])
      (simp_all add: ztabs_def disjoint_compat[OF disj_ld disj_lb disj_db])
qed

lemma name_ptr_nz: "PTR(8 word) (word_of_nat (base ztabs + name_off)) \<noteq> NULL"
proof -
  have "is_free ztabs (LEAST k. is_free ztabs k)"
    by (rule base_free[OF ztabs_small])
  then have "1 \<le> (LEAST k. is_free ztabs k)" "(LEAST k. is_free ztabs k) \<le> 30"
    unfolding is_free_def by blast+
  from block_bounds(1,2)[OF this] have "0 < base ztabs + name_off \<and> base ztabs + name_off < addr_card"
    using name_off_ge unfolding base_def by simp
  then have "PTR(8 word) (word_of_nat (base ztabs + name_off)) \<noteq> PTR(8 word) (word_of_nat 0)"
    by (subst nat_ptr_eq) (simp_all add: card_off)
  then show ?thesis
    by simp
qed

text \<open>The existence statement, for every level and value of \<open>rsync\<close>, and for every input shorter than \<open>in_off\<close> bytes:
  with 64-bit addresses, these are all inputs that the main theorem covers (see \<open>off_values_64\<close>).\<close>

theorem zip_assms_satisfiable:
  assumes "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" "sint lv \<in> {1..9}"
    and "unat (cap :: ulg) \<le> out_off" "length name < name_off" "0 \<notin> set name"
  shows "\<exists>s p (n :: ulg) out work nm. nm \<noteq> NULL \<and> level_'' s = lv \<and> rsync_'' s = rs \<and>
    bytes_at s p inp \<and> unat n = length inp \<and> length inp < 2 ^ 59 \<and> (rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54) \<and>
    zip_mem s p inp nm name out cap work \<and> etabs_ok s \<and> descs_ok s \<and> ct_ready s \<and>
    sint (level_'' s) \<in> {1..9} \<and> name_ok s nm name"
proof -
  note nz = name_ptr_nz
  show ?thesis
    apply (rule exI[of _ "zstate ztabs inp name lv rs undefined"])
    apply (rule exI[of _ "PTR(8 word) (word_of_nat (base ztabs + in_off))"])
    apply (rule exI[of _ "word_of_nat (length inp) :: ulg"])
    apply (rule exI[of _ "PTR(8 word) (word_of_nat (base ztabs + out_off))"])
    apply (rule exI[of _ "PTR(gz_work_C) (word_of_nat (base ztabs))"])
    apply (rule exI[of _ "PTR(8 word) (word_of_nat (base ztabs + name_off))"])
    apply (intro conjI[OF nz] conjI[OF zstate_sel(5)] conjI[OF zstate_sel(6)])
    apply (rule zip_assms_witness[OF assms(1,2,4,3) disjI2[OF refl] assms(5,6), unfolded zip_assms_def])
    done
qed

text \<open>One closed instance: the input \<open>[1, 2, 3]\<close>, level 6, no \<open>rsync\<close>, capacity 1000, and the name \<open>a\<close>. The
  conclusion of \<open>zip_round_trip\<close> holds for it without premises. Its bound on the size of the compressed file,
  \<open>zip_size False 3 2\<close>, is 603 bytes.\<close>

abbreviation "ex_state \<equiv> zstate ztabs [1, 2, 3] [0x61] 6 0 undefined"
abbreviation "ex_src \<equiv> PTR(8 word) (word_of_nat (base ztabs + in_off))"
abbreviation "ex_out \<equiv> PTR(8 word) (word_of_nat (base ztabs + out_off))"
abbreviation "ex_work \<equiv> PTR(gz_work_C) (word_of_nat (base ztabs))"
abbreviation "ex_name \<equiv> PTR(8 word) (word_of_nat (base ztabs + name_off))"

lemma ex_assms: "zip_assms ex_state ex_src [1, 2, 3] 3 ex_out 1000 ex_work ex_name [0x61]"
  using zip_assms_witness[of "[1, 2, 3]" 0 1000 6 ex_name "[0x61]" undefined] name_off_ge by simp

theorem zip_round_trip_instance:
  "zip' ex_src 3 ex_out 1000 ex_work ex_name stamp \<bullet> ex_state \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some ([1, 2, 3], length cs) \<and> length cs \<le> 603 \<and>
    unat (gz_dst_len_'' t) = min (length cs) 1000 \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> 1000 < length cs) \<and>
    (\<forall>j < min (length cs) 1000. heap_w8 t (ex_out +\<^sub>p int j) = cs ! j) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_pre s' q cs n' outp cap' work' \<longrightarrow>
       unzip' q n' outp cap' work' \<bullet> s' \<lbrace>\<lambda>r' t'.
         r' = Result 0 \<and> unat (gz_dst_len_'' t') = min 3 (unat cap') \<and>
         (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < 3) \<and>
         (\<forall>j < min 3 (unat cap'). heap_w8 t' (outp +\<^sub>p int j) = [1, 2, 3] ! j)\<rbrace>))\<rbrace>"
proof -
  have v: "zip_size False 3 2 = 603"
    by (simp add: zip_size_def zip_blocks_def deflate_bound_def)
  have l: "length [1, 2, 3 :: byte] = 3" "length [0x61 :: byte] + 1 = 2"
    by simp_all
  have b: "zip_bound (rsync_'' ex_state) [1, 2, 3 :: byte] ex_name [0x61 :: byte] = 603"
    unfolding zip_bound_def l zstate_sel(6) using name_ptr_nz by (simp add: v)
  show ?thesis
    using zip_round_trip_assms[OF ex_assms, of stamp, unfolded b] by (simp add: numeral_3_eq_3)
qed

end

subsection \<open>The decompressor and program start\<close>

text \<open>The conclusion of \<open>zip_round_trip\<close> speaks about \<open>unzip\<close> in every state with \<open>unzip_pre\<close>. For
  such states to exist, the other four tables must be placed too.\<close>

locale gzip_placed = gzip_zip_placed +
  assumes guard_c: "c_guard cplens_'" "c_guard cplext_'" "c_guard cpdist_'" "c_guard cpdext_'"
    and disj_c: "ptr_span cplens_' \<inter> ptr_span cplext_' = {}" "ptr_span cplens_' \<inter> ptr_span cpdist_' = {}"
      "ptr_span cplens_' \<inter> ptr_span cpdext_' = {}" "ptr_span cplext_' \<inter> ptr_span cpdist_' = {}"
      "ptr_span cplext_' \<inter> ptr_span cpdext_' = {}" "ptr_span cpdist_' \<inter> ptr_span cpdext_' = {}"
    and disj_x: "(ptr_span extra_lbits_' \<union> ptr_span extra_dbits_' \<union> ptr_span extra_blbits_') \<inter>
      (ptr_span cplens_' \<union> ptr_span cplext_' \<union> ptr_span cpdist_' \<union> ptr_span cpdext_') = {}"
begin

definition tabs :: "obj set" where
  "tabs = ztabs \<union> {pobj cplens_', pobj cplext_', pobj cpdist_', pobj cpdext_'}"

lemma disj_x':
  "ptr_span extra_lbits_' \<inter> ptr_span cplens_' = {}" "ptr_span extra_lbits_' \<inter> ptr_span cplext_' = {}"
  "ptr_span extra_lbits_' \<inter> ptr_span cpdist_' = {}" "ptr_span extra_lbits_' \<inter> ptr_span cpdext_' = {}"
  "ptr_span extra_dbits_' \<inter> ptr_span cplens_' = {}" "ptr_span extra_dbits_' \<inter> ptr_span cplext_' = {}"
  "ptr_span extra_dbits_' \<inter> ptr_span cpdist_' = {}" "ptr_span extra_dbits_' \<inter> ptr_span cpdext_' = {}"
  "ptr_span extra_blbits_' \<inter> ptr_span cplens_' = {}" "ptr_span extra_blbits_' \<inter> ptr_span cplext_' = {}"
  "ptr_span extra_blbits_' \<inter> ptr_span cpdist_' = {}" "ptr_span extra_blbits_' \<inter> ptr_span cpdext_' = {}"
  using disj_x unfolding Int_Un_distrib Int_Un_distrib2 Un_empty by - (elim conjE; assumption)+

lemma tabs_good: "good_objs tabs"
  unfolding tabs_def ztabs_def Un_insert_left Un_empty_left
  apply (intro good_insert good_empty pobj_good guard_l guard_d guard_b guard_c)
        apply (simp_all only: ball_simps simp_thms pobj_disj[OF disj_ld] pobj_disj[OF disj_lb] pobj_disj[OF disj_db]
          disj_c[THEN pobj_disj] disj_x'[THEN pobj_disj])
  done

lemma tabs_small: "finite tabs" "card tabs \<le> 8" "\<forall>ob \<in> tabs. size_td (fst ob) \<le> in_off"
proof -
  have "tabs = set [pobj extra_lbits_', pobj extra_dbits_', pobj extra_blbits_', pobj cplens_', pobj cplext_', pobj cpdist_', pobj cpdext_']"
    by (auto simp: tabs_def ztabs_def)
  then show "card tabs \<le> 8"
    using card_length[of "[pobj extra_lbits_', pobj extra_dbits_', pobj extra_blbits_', pobj cplens_', pobj cplext_', pobj cpdist_', pobj cpdext_']"]
    by simp
qed (use name_off_ge in \<open>auto simp: tabs_def ztabs_def pobj_size\<close>)

lemma tabs_block: "block tabs (base tabs) (LEAST k. is_free tabs k)"
  by unfold_locales (use tabs_good base_free[OF tabs_small] in \<open>auto simp: is_free_def base_def\<close>)

lemma ptr_neq: "ptr_span (p :: 'a::mem_type ptr) \<inter> ptr_span q = {} \<Longrightarrow> p \<noteq> q"
  using intvl_self[of "size_of TYPE('a)" "ptr_val p"] sz_nzero[where 'a = 'a] by blast

lemma tabs_alloc: "tables_alloc (wstate tabs (base tabs) inp name s)"
proof -
  interpret block tabs "base tabs" "LEAST k. is_free tabs k"
    by (rule tabs_block)
  show ?thesis
    unfolding tables_alloc_def wstate_sel
    by (intro conjI root_ptr_valid_ptr_valid pobj_valid[OF good] guard_l guard_d guard_b guard_c
        ptr_neq[OF disj_c(1)] ptr_neq[OF disj_c(6)])
      (simp_all add: tabs_def ztabs_def)
qed

text \<open>For every compressed file \<open>cs\<close> shorter than \<open>in_off\<close> bytes, there is a state in which \<open>unzip\<close> may be run on it.\<close>

definition ustate :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "ustate cs s = ginit (wstate tabs (base tabs) cs [] s)"

theorem unzip_pre_witness:
  fixes cap :: ulg
  assumes "length cs < in_off" "unat cap \<le> out_off"
  shows "unzip_pre (ustate cs s) (PTR(8 word) (word_of_nat (base tabs + in_off))) cs (word_of_nat (length cs))
    (PTR(8 word) (word_of_nat (base tabs + out_off))) cap (PTR(gz_work_C) (word_of_nat (base tabs)))"
proof -
  interpret block tabs "base tabs" "LEAST k. is_free tabs k"
    by (rule tabs_block)
  have "unat (word_of_nat (length cs) :: ulg) = length cs"
    using assms(1) by (simp add: unat_addr card_off)
  then show ?thesis
    unfolding ustate_def by (intro unzip_main_pre tabs_alloc unzip_mem_wstate assms)
qed

text \<open>Hence the statement about \<open>unzip\<close> in the conclusion of \<open>zip_round_trip\<close> has instances.\<close>

theorem unzip_instance:
  fixes cap :: ulg
  assumes "gunzip cs = Some (inp, length cs)" "length inp < 2 ^ 63" "length cs < in_off" "unat cap \<le> out_off"
  shows "unzip' (PTR(8 word) (word_of_nat (base tabs + in_off))) (word_of_nat (length cs))
      (PTR(8 word) (word_of_nat (base tabs + out_off))) cap (PTR(gz_work_C) (word_of_nat (base tabs))) \<bullet> (ustate cs s)
    \<lbrace>\<lambda>r t. r = Result 0 \<and> unat (gz_dst_len_'' t) = min (length inp) (unat cap) \<and>
      (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length inp) \<and>
      (\<forall>j < min (length inp) (unat cap). heap_w8 t (PTR(8 word) (word_of_nat (base tabs + out_off)) +\<^sub>p int j) = inp ! j)\<rbrace>"
  by (rule unzip_inverse[OF unzip_pre_witness[OF assms(3,4)] assms(1,2)])

theorem unzip_pre_satisfiable:
  "length cs < in_off \<Longrightarrow> unat (cap :: ulg) \<le> out_off \<Longrightarrow> \<exists>s q n outp work. unzip_pre s q cs n outp cap work"
  using unzip_pre_witness by blast

end

section \<open>The conclusion is not vacuous either\<close>

text \<open>
  \<open>f \<bullet> s \<lbrace>Q\<rbrace>\<close> says that \<open>f\<close> does not fail (which includes termination) and that all its results satisfy
  \<open>Q\<close>. It would hold trivially if \<open>f\<close> had no results. The compressor always has one.
\<close>

text \<open>That \<open>zip'\<close> always has an outcome is \<open>zip_progress\<close> in \<open>Gzip_Returns\<close>.\<close>

text \<open>So for every level and value of \<open>rsync\<close>, and for every input shorter than \<open>in_off\<close> bytes (with 64-bit addresses:
  every input that the main theorem covers), there is a call of
  \<open>zip\<close> that meets all its assumptions and actually returns, with the result that the theorem promises.\<close>

context gzip_zip_placed
begin

theorem zip_returns:
  assumes "length inp < in_off" "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" "sint lv \<in> {1..9}"
    and "unat (cap :: ulg) \<le> out_off" "length name < name_off" "0 \<notin> set name"
    and "nm = NULL \<or> nm = PTR(8 word) (word_of_nat (base ztabs + name_off))"
  defines "out \<equiv> PTR(8 word) (word_of_nat (base ztabs + out_off))"
  shows "\<exists>t cs. reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) (Result 0) t \<and>
    gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound rs inp nm name \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j)"
proof -
  note r = zip_round_trip_assms[OF zip_assms_witness[OF assms(1,2,4,3,7,5,6), of s], of stamp, unfolded zstate_sel(6), folded out_def]
  obtain x t where x: "reaches (zip' (PTR(8 word) (word_of_nat (base ztabs + in_off))) (word_of_nat (length inp)) out cap
      (PTR(gz_work_C) (word_of_nat (base ztabs))) nm stamp) (zstate ztabs inp name lv rs s) x t"
    using Ex_reaches[OF r zip_progress] by blast
  show ?thesis
    using r[unfolded runs_to_def_old, THEN conjunct2, rule_format, OF x] x by blast
qed

end

end
