theory Gzip_Start
  imports Gzip_Roundtrip
begin

section \<open>Program start: \<open>init'globals\<close> establishes the table conditions\<close>

subsection \<open>Writing a whole array\<close>

lemma s32_map_typing [simp]: "heap_typing (s32.heap_array_map p f s) = heap_typing s"
  by (rule s32.heap_array_map_independent_field) simp

lemma w16_map_typing [simp]: "heap_typing (w16.heap_array_map p f s) = heap_typing s"
  by (rule w16.heap_array_map_independent_field) simp

lemma s32_map_ex: "\<exists>h. s32.heap_array_map p f s = heap_w32_update (\<lambda>_. h) s"
proof -
  have "\<exists>h. fold (\<lambda>i. heap_w32_update (g i)) xs s = heap_w32_update (\<lambda>_. h) s" for g and xs :: "nat list"
  proof (induction xs arbitrary: s)
    case Nil
    then show ?case
      by (intro exI[of _ "heap_w32 s"]) simp
  next
    case (Cons a xs)
    obtain h where "fold (\<lambda>i. heap_w32_update (g i)) xs (heap_w32_update (g a) s) =
        heap_w32_update (\<lambda>_. h) (heap_w32_update (g a) s)"
      using Cons by blast
    then show ?case
      by (intro exI[of _ h]) (simp add: comp_def)
  qed
  then show ?thesis
    unfolding s32.heap_array_map_def .
qed

lemma w16_map_ex: "\<exists>h. w16.heap_array_map p f s = heap_w16_update (\<lambda>_. h) s"
proof -
  have "\<exists>h. fold (\<lambda>i. heap_w16_update (g i)) xs s = heap_w16_update (\<lambda>_. h) s" for g and xs :: "nat list"
  proof (induction xs arbitrary: s)
    case Nil
    then show ?case
      by (intro exI[of _ "heap_w16 s"]) simp
  next
    case (Cons a xs)
    obtain h where "fold (\<lambda>i. heap_w16_update (g i)) xs (heap_w16_update (g a) s) =
        heap_w16_update (\<lambda>_. h) (heap_w16_update (g a) s)"
      using Cons by blast
    then show ?case
      by (intro exI[of _ h]) (simp add: comp_def)
  qed
  then show ?thesis
    unfolding w16.heap_array_map_def .
qed

lemma s32_map_other:
  assumes "\<And>i. i < CARD('n) \<Longrightarrow> q \<noteq> PTR_COERCE(32 signed word \<rightarrow> 32 word) (array_ptr_index p False i)"
  shows "heap_w32 (s32.heap_array_map (p :: (32 signed word['n::array_max_count]) ptr) f s) q = heap_w32 s q"
proof -
  have "heap_w32 (fold (\<lambda>i. heap_w32_update (\<lambda>h. h(a i := g i))) xs s) q = heap_w32 s q"
    if "\<forall>i \<in> set xs. q \<noteq> a i" for a g and xs :: "nat list"
    using that by (induction xs arbitrary: s) auto
  then show ?thesis
    unfolding s32.heap_array_map_def using assms by simp
qed

lemma s32_map_same:
  assumes "i < CARD('n)"
  shows "heap_w32 (s32.heap_array_map (p :: (32 signed word['n::array_max_count]) ptr) (\<lambda>_. v) s)
    (PTR_COERCE(32 signed word \<rightarrow> 32 word) (array_ptr_index p False i)) = UCAST(32 signed \<rightarrow> 32) (v.[i])"
proof -
  have "UCAST(32 \<rightarrow> 32 signed) (heap_w32 (s32.heap_array_map p (\<lambda>_. v) s)
      (PTR_COERCE(32 signed word \<rightarrow> 32 word) (array_ptr_index p False i))) = v.[i]"
    using s32.heap_array_index[OF assms, of "s32.heap_array_map p (\<lambda>_. v) s" p]
    unfolding s32.array_read_write_same by simp
  from arg_cong[OF this, of "UCAST(32 signed \<rightarrow> 32)"] show ?thesis
    by simp
qed

lemma w16_map_other:
  assumes "\<And>i. i < CARD('n) \<Longrightarrow> q \<noteq> array_ptr_index p False i"
  shows "heap_w16 (w16.heap_array_map (p :: (16 word['n::array_max_count]) ptr) f s) q = heap_w16 s q"
proof -
  have "heap_w16 (fold (\<lambda>i. heap_w16_update (\<lambda>h. h(a i := g i))) xs s) q = heap_w16 s q"
    if "\<forall>i \<in> set xs. q \<noteq> a i" for a g and xs :: "nat list"
    using that by (induction xs arbitrary: s) auto
  then show ?thesis
    unfolding w16.heap_array_map_def using assms by simp
qed

lemma w16_map_same:
  assumes "i < CARD('n)"
  shows "heap_w16 (w16.heap_array_map (p :: (16 word['n::array_max_count]) ptr) (\<lambda>_. v) s)
    (array_ptr_index p False i) = v.[i]"
  using w16.heap_array_index[OF assms, of "w16.heap_array_map p (\<lambda>_. v) s" p]
  unfolding w16.array_read_write_same by simp

subsection \<open>Initial values\<close>

lemma extra_lbits_val: "i < 29 \<Longrightarrow> unat (UCAST(32 signed \<rightarrow> 32) (Gzip_C.extra_lbits_initial_value.[i])) = len_extra ! i"
proof -
  assume "i < 29"
  then have "i \<in> set [0..<29]"
    by simp
  then show ?thesis
    unfolding upt29' by (auto simp: Gzip_C.extra_lbits_initial_value_def len_extra_def fupdate_def)
qed

lemma extra_dbits_val: "i < 30 \<Longrightarrow> unat (UCAST(32 signed \<rightarrow> 32) (Gzip_C.extra_dbits_initial_value.[i])) = dist_extra ! i"
proof -
  assume "i < 30"
  then have "i \<in> set [0..<30]"
    by simp
  then show ?thesis
    unfolding upt30' by (auto simp: Gzip_C.extra_dbits_initial_value_def dist_extra_def fupdate_def)
qed

lemma extra_blbits_val: "i < 19 \<Longrightarrow> unat (UCAST(32 signed \<rightarrow> 32) (Gzip_C.extra_blbits_initial_value.[i])) = bl_extra ! i"
proof -
  assume "i < 19"
  then have "i \<in> set [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18 :: nat]"
    by (simp; arith)
  then show ?thesis
    by (auto simp: Gzip_C.extra_blbits_initial_value_def bl_extra_def fupdate_def)
qed

context gzip_all_global_addresses
begin

lemma cplens_val: "i < 31 \<Longrightarrow> unat (Gzip_C.cplens_initial_value.[i]) = cplens_v ! i"
proof -
  assume "i < 31"
  then have "i \<in> set [0..<30] \<or> i = 30"
    by auto
  then show ?thesis
    unfolding upt30' by (auto simp: Gzip_C.cplens_initial_value_def cplens_v_def fupdate_def)
qed

lemma cplext_val: "i < 31 \<Longrightarrow> unat (Gzip_C.cplext_initial_value.[i]) = cplext_v ! i"
proof -
  assume "i < 31"
  then have "i \<in> set [0..<30] \<or> i = 30"
    by auto
  then show ?thesis
    unfolding upt30' by (auto simp: Gzip_C.cplext_initial_value_def cplext_v_def fupdate_def)
qed

lemma cpdist_val: "i < 30 \<Longrightarrow> unat (Gzip_C.cpdist_initial_value.[i]) = cpdist_v ! i"
proof -
  assume "i < 30"
  then have "i \<in> set [0..<30]"
    by simp
  then show ?thesis
    unfolding upt30' by (auto simp: Gzip_C.cpdist_initial_value_def cpdist_v_def fupdate_def)
qed

lemma cpdext_val: "i < 30 \<Longrightarrow> unat (Gzip_C.cpdext_initial_value.[i]) = cpdext_v ! i"
proof -
  assume "i < 30"
  then have "i \<in> set [0..<30]"
    by simp
  then show ?thesis
    unfolding upt30' by (auto simp: Gzip_C.cpdext_initial_value_def cpdext_v_def fupdate_def)
qed

lemma xw_index:
  "PTR_COERCE(32 signed word \<rightarrow> 32 word) (array_ptr_index p False i) =
   xw (PTR_COERCE(32 signed word['n::array_max_count] \<rightarrow> 32 signed word) p) i"
  by (simp add: array_ptr_index_def xw_def)

lemma w16_index:
  "array_ptr_index (p :: (16 word['n::array_max_count]) ptr) False i = PTR_COERCE(16 word['n] \<rightarrow> 16 word) p +\<^sub>p int i"
  by (simp add: array_ptr_index_def)

lemma ball_addrs:
  "(\<forall>a \<in> set (array_addrs (p :: 'a::mem_type ptr) n). R a) \<longleftrightarrow> (\<forall>i < n. R (p +\<^sub>p int i))"
  by (auto simp: set_array_addrs)

subsection \<open>What \<open>init'globals\<close> does\<close>

text \<open>The guards of \<open>init'globals'\<close>: each element of the seven tables in the heap is a valid object.\<close>

definition ginit_valid :: "lifted_globals \<Rightarrow> bool" where
  "ginit_valid s \<longleftrightarrow>
    (\<forall>i < 29. IS_VALID(32 word) s (xw ELP i)) \<and>
    (\<forall>i < 30. IS_VALID(32 word) s (xw EDP i)) \<and>
    (\<forall>i < 19. IS_VALID(32 word) s (xw EBP i)) \<and>
    (\<forall>i < 31. IS_VALID(16 word) s (PTR_COERCE(16 word[31] \<rightarrow> 16 word) cplens_' +\<^sub>p int i)) \<and>
    (\<forall>i < 31. IS_VALID(16 word) s (PTR_COERCE(16 word[31] \<rightarrow> 16 word) cplext_' +\<^sub>p int i)) \<and>
    (\<forall>i < 30. IS_VALID(16 word) s (PTR_COERCE(16 word[30] \<rightarrow> 16 word) cpdist_' +\<^sub>p int i)) \<and>
    (\<forall>i < 30. IS_VALID(16 word) s (PTR_COERCE(16 word[30] \<rightarrow> 16 word) cpdext_' +\<^sub>p int i))"

definition ginit :: "lifted_globals \<Rightarrow> lifted_globals" where
  "ginit s = rsync_''_update (\<lambda>_. 0) (exit_code_''_update (\<lambda>_. 0) (level_''_update (\<lambda>_. 6)
    (w16.heap_array_map cpdext_' (\<lambda>_. Gzip_C.cpdext_initial_value)
    (w16.heap_array_map cpdist_' (\<lambda>_. Gzip_C.cpdist_initial_value)
    (w16.heap_array_map cplext_' (\<lambda>_. Gzip_C.cplext_initial_value)
    (w16.heap_array_map cplens_' (\<lambda>_. Gzip_C.cplens_initial_value)
    (descs_''_update (\<lambda>_. Gzip_C.descs_initial_value)
    (s32.heap_array_map extra_blbits_' (\<lambda>_. Gzip_C.extra_blbits_initial_value)
    (s32.heap_array_map extra_dbits_' (\<lambda>_. Gzip_C.extra_dbits_initial_value)
    (s32.heap_array_map extra_lbits_' (\<lambda>_. Gzip_C.extra_lbits_initial_value)
    (crc_''_update (\<lambda>_. 0) s)))))))))))"

lemma init_iff:
  "init'globals' \<bullet> s \<lbrace>Q\<rbrace> \<longleftrightarrow> ginit_valid s \<and> Q (Result ()) (ginit s)"
  unfolding init'globals'_def ginit_def ginit_valid_def
    Gzip_C.cpdext_initial_value_def Gzip_C.cpdist_initial_value_def Gzip_C.cplext_initial_value_def
    Gzip_C.cplens_initial_value_def Gzip_C.descs_initial_value_def Gzip_C.extra_blbits_initial_value_def
    Gzip_C.extra_dbits_initial_value_def Gzip_C.extra_lbits_initial_value_def One_nat_def[symmetric]
  by (simp add: runs_to_iff valid_array_base.valid_array_def xw_index w16_index ball_addrs xw_def[symmetric] del: One_nat_def)

subsection \<open>The table conditions\<close>

text \<open>Entries of two of the tables that share an address have the same value.\<close>

definition xcompat :: bool where
  "xcompat \<longleftrightarrow>
    (\<forall>i < 29. \<forall>j < 30. xw ELP i = xw EDP j \<longrightarrow> len_extra ! i = dist_extra ! j) \<and>
    (\<forall>i < 29. \<forall>j < 19. xw ELP i = xw EBP j \<longrightarrow> len_extra ! i = bl_extra ! j) \<and>
    (\<forall>i < 30. \<forall>j < 19. xw EDP i = xw EBP j \<longrightarrow> dist_extra ! i = bl_extra ! j)"

lemma ginit_typing [simp]: "heap_typing (ginit s) = heap_typing s"
  by (simp add: ginit_def)

lemma ginit_eq:
  "\<exists>h32 h16. ginit s = s\<lparr>crc_'' := 0, heap_w32 := h32, heap_w16 := h16,
     descs_'' := Gzip_C.descs_initial_value, level_'' := 6, exit_code_'' := 0, rsync_'' := 0\<rparr>"
proof -
  have a: "\<exists>h. w16.heap_array_map p f (y\<lparr>heap_w16 := g\<rparr>) = y\<lparr>heap_w16 := h\<rparr>"
    for p :: "(16 word['n::array_max_count]) ptr" and f y g
    using w16_map_ex[of p f "y\<lparr>heap_w16 := g\<rparr>"] by simp
  have b: "\<exists>h. s32.heap_array_map p f (y\<lparr>heap_w32 := g\<rparr>) = y\<lparr>heap_w32 := h\<rparr>"
    for p :: "(32 signed word['n::array_max_count]) ptr" and f y g
    using s32_map_ex[of p f "y\<lparr>heap_w32 := g\<rparr>"] by simp
  let ?s = "s\<lparr>crc_'' := 0\<rparr>"
  obtain h1 where h1: "s32.heap_array_map extra_lbits_' (\<lambda>_. Gzip_C.extra_lbits_initial_value) ?s = ?s\<lparr>heap_w32 := h1\<rparr>"
    using s32_map_ex by blast
  obtain h2 where h2: "s32.heap_array_map extra_dbits_' (\<lambda>_. Gzip_C.extra_dbits_initial_value) (?s\<lparr>heap_w32 := h1\<rparr>) = ?s\<lparr>heap_w32 := h2\<rparr>"
    using b by blast
  obtain h3 where h3: "s32.heap_array_map extra_blbits_' (\<lambda>_. Gzip_C.extra_blbits_initial_value) (?s\<lparr>heap_w32 := h2\<rparr>) = ?s\<lparr>heap_w32 := h3\<rparr>"
    using b by blast
  let ?t = "?s\<lparr>heap_w32 := h3, descs_'' := Gzip_C.descs_initial_value\<rparr>"
  obtain g1 where g1: "w16.heap_array_map cplens_' (\<lambda>_. Gzip_C.cplens_initial_value) ?t = ?t\<lparr>heap_w16 := g1\<rparr>"
    using w16_map_ex by blast
  obtain g2 where g2: "w16.heap_array_map cplext_' (\<lambda>_. Gzip_C.cplext_initial_value) (?t\<lparr>heap_w16 := g1\<rparr>) = ?t\<lparr>heap_w16 := g2\<rparr>"
    using a by blast
  obtain g3 where g3: "w16.heap_array_map cpdist_' (\<lambda>_. Gzip_C.cpdist_initial_value) (?t\<lparr>heap_w16 := g2\<rparr>) = ?t\<lparr>heap_w16 := g3\<rparr>"
    using a by blast
  obtain g4 where g4: "w16.heap_array_map cpdext_' (\<lambda>_. Gzip_C.cpdext_initial_value) (?t\<lparr>heap_w16 := g3\<rparr>) = ?t\<lparr>heap_w16 := g4\<rparr>"
    using a by blast
  show ?thesis
    unfolding ginit_def h1 h2 h3 g1 g2 g3 g4 by (intro exI[of _ h3] exI[of _ g4]) simp
qed

lemma ginit_frame:
  "trees_'' (ginit s) = trees_'' s" "level_'' (ginit s) = 6" "rsync_'' (ginit s) = 0"
  "heap_w8 (ginit s) = heap_w8 s" "heap_gz_work_C (ginit s) = heap_gz_work_C s"
  "descs_'' (ginit s) = Gzip_C.descs_initial_value" "ct_ready (ginit s) = ct_ready s"
proof -
  obtain h32 h16 where e: "ginit s = s\<lparr>crc_'' := 0, heap_w32 := h32, heap_w16 := h16,
      descs_'' := Gzip_C.descs_initial_value, level_'' := 6, exit_code_'' := 0, rsync_'' := 0\<rparr>"
    using ginit_eq by blast
  show "trees_'' (ginit s) = trees_'' s" "level_'' (ginit s) = 6" "rsync_'' (ginit s) = 0"
    "heap_w8 (ginit s) = heap_w8 s" "heap_gz_work_C (ginit s) = heap_gz_work_C s"
    "descs_'' (ginit s) = Gzip_C.descs_initial_value"
    unfolding e by simp_all
  show "ct_ready (ginit s) = ct_ready s"
    unfolding e ct_ready_def tables_ok_def static_ok_def blk_init_def by simp
qed

lemma w16_map_w32: "heap_w32 (w16.heap_array_map p f s) = heap_w32 s"
  using w16_map_ex[of p f s] by auto

lemma ginit_w32: "heap_w32 (ginit s) =
    heap_w32 (s32.heap_array_map extra_blbits_' (\<lambda>_. Gzip_C.extra_blbits_initial_value)
    (s32.heap_array_map extra_dbits_' (\<lambda>_. Gzip_C.extra_dbits_initial_value)
    (s32.heap_array_map extra_lbits_' (\<lambda>_. Gzip_C.extra_lbits_initial_value) (s\<lparr>crc_'' := 0\<rparr>))))"
proof -
  have a: "heap_w32 (rsync_''_update f (exit_code_''_update g (level_''_update h y))) = heap_w32 y" for f g h y
    by simp
  have b: "heap_w32 (descs_''_update f y) = heap_w32 y" for f y
    by simp
  show ?thesis
    unfolding ginit_def a w16_map_w32 b ..
qed

lemma map_xw_same:
  "i < CARD('n) \<Longrightarrow> heap_w32 (s32.heap_array_map (p :: (32 signed word['n::array_max_count]) ptr) (\<lambda>_. v) s)
     (xw (PTR_COERCE(32 signed word['n] \<rightarrow> 32 signed word) p) i) = UCAST(32 signed \<rightarrow> 32) (v.[i])"
  using s32_map_same[of i p v s] by (simp add: xw_index)

lemma map_xw_other:
  "\<forall>i < CARD('n). q \<noteq> xw (PTR_COERCE(32 signed word['n] \<rightarrow> 32 signed word) p) i \<Longrightarrow>
   heap_w32 (s32.heap_array_map (p :: (32 signed word['n::array_max_count]) ptr) f s) q = heap_w32 s q"
  by (rule s32_map_other) (simp add: xw_index)

lemma ginit_bl: "i < 19 \<Longrightarrow> unat (heap_w32 (ginit s) (xw EBP i)) = bl_extra ! i"
  unfolding ginit_w32 by (subst map_xw_same) (simp_all add: extra_blbits_val)

lemma ginit_d:
  assumes i: "i < 30" and n: "\<forall>j < 19. xw EDP i \<noteq> xw EBP j"
  shows "unat (heap_w32 (ginit s) (xw EDP i)) = dist_extra ! i"
  using i n unfolding ginit_w32
  by (subst map_xw_other, simp, subst map_xw_same) (simp_all add: extra_dbits_val)

lemma ginit_l:
  assumes i: "i < 29" and n: "\<forall>j < 30. xw ELP i \<noteq> xw EDP j" "\<forall>j < 19. xw ELP i \<noteq> xw EBP j"
  shows "unat (heap_w32 (ginit s) (xw ELP i)) = len_extra ! i"
  using i n unfolding ginit_w32
  apply (subst map_xw_other, simp)
  apply (subst map_xw_other, simp)
  apply (subst map_xw_same)
   apply (simp_all add: extra_lbits_val)
  done

lemma ginit_etabs: "etabs_ok (ginit s) \<longleftrightarrow> (\<forall>i < 29. IS_VALID(32 word) s (xw ELP i)) \<and>
    (\<forall>i < 30. IS_VALID(32 word) s (xw EDP i)) \<and> (\<forall>i < 19. IS_VALID(32 word) s (xw EBP i)) \<and> xcompat"
  (is "?L \<longleftrightarrow> ?R")
proof
  assume L: ?L
  have v: "i < 29 \<Longrightarrow> unat (heap_w32 (ginit s) (xw ELP i)) = len_extra ! i"
      "i < 30 \<Longrightarrow> unat (heap_w32 (ginit s) (xw EDP i)) = dist_extra ! i"
      "i < 19 \<Longrightarrow> unat (heap_w32 (ginit s) (xw EBP i)) = bl_extra ! i" for i
    using L by (simp_all add: etabs_ok_def etab_def)
  have xcompat
    unfolding xcompat_def
  proof (intro conjI allI impI)
    fix i j
    assume "i < 29" "j < 30" "xw ELP i = xw EDP j"
    then show "len_extra ! i = dist_extra ! j"
      using v(1)[of i] v(2)[of j] by simp
  next
    fix i j
    assume "i < 29" "j < 19" "xw ELP i = xw EBP j"
    then show "len_extra ! i = bl_extra ! j"
      using v(1)[of i] v(3)[of j] by simp
  next
    fix i j
    assume "i < 30" "j < 19" "xw EDP i = xw EBP j"
    then show "dist_extra ! i = bl_extra ! j"
      using v(2)[of i] v(3)[of j] by simp
  qed
  then show ?R
    using L by (simp add: etabs_ok_def etab_def)
next
  assume R: ?R
  then have c: "i < 29 \<Longrightarrow> j < 30 \<Longrightarrow> xw ELP i = xw EDP j \<Longrightarrow> len_extra ! i = dist_extra ! j"
     "i < 29 \<Longrightarrow> k < 19 \<Longrightarrow> xw ELP i = xw EBP k \<Longrightarrow> len_extra ! i = bl_extra ! k"
     "j < 30 \<Longrightarrow> k < 19 \<Longrightarrow> xw EDP j = xw EBP k \<Longrightarrow> dist_extra ! j = bl_extra ! k" for i j k
    unfolding xcompat_def by blast+
  have d: "unat (heap_w32 (ginit s) (xw EDP i)) = dist_extra ! i" if i: "i < 30" for i
  proof (cases "\<exists>j < 19. xw EDP i = xw EBP j")
    case True
    then obtain j where "j < 19" "xw EDP i = xw EBP j"
      by blast
    then show ?thesis
      using ginit_bl[of j s] c(3)[OF i] by simp
  next
    case False
    then show ?thesis
      using ginit_d[OF i] by blast
  qed
  have l: "unat (heap_w32 (ginit s) (xw ELP i)) = len_extra ! i" if i: "i < 29" for i
  proof -
    consider j where "j < 30" "xw ELP i = xw EDP j" | j where "j < 19" "xw ELP i = xw EBP j"
      | "\<forall>j < 30. xw ELP i \<noteq> xw EDP j" "\<forall>j < 19. xw ELP i \<noteq> xw EBP j"
      by blast
    then show ?thesis
    proof cases
      case 1
      then show ?thesis
        using d[of j] c(1)[OF i] by simp
    next
      case 2
      then show ?thesis
        using ginit_bl[of j s] c(2)[OF i] by simp
    next
      case 3
      then show ?thesis
        by (rule ginit_l[OF i])
    qed
  qed
  show ?L
    using R d l ginit_bl by (simp add: etabs_ok_def etab_def)
qed

lemma ginit_descs: "descs_ok (ginit s)"
  by (simp add: descs_ok_def ginit_frame Gzip_C.descs_initial_value_def fupdate_def)

text \<open>An exact characterisation: the precondition is the weakest one.\<close>

theorem init'globals'_iff:
  "init'globals' \<bullet> s \<lbrace>\<lambda>r t. etabs_ok t \<and> descs_ok t \<and> ct_ready t\<rbrace> \<longleftrightarrow> ginit_valid s \<and> xcompat \<and> ct_ready s"
  unfolding init_iff by (auto simp: ginit_etabs ginit_descs ginit_frame ginit_valid_def)

lemma ct_ready_zero: "trees_'' s = Gzip_C.trees_initial_value \<Longrightarrow> ct_ready s"
  by (simp add: ct_ready_def Gzip_C.trees_initial_value_def Dad_def)

subsection \<open>The tables of the decompressor\<close>

lemma w16_neq:
  fixes p :: "(16 word['n::array_max_count]) ptr" and q :: "(16 word['m::array_max_count]) ptr"
  assumes d: "ptr_span p \<inter> ptr_span q = {}" and i: "i < CARD('n)" and j: "j < CARD('m)"
  shows "array_ptr_index p False i \<noteq> array_ptr_index q False j"
proof
  assume e: "array_ptr_index p False i = array_ptr_index q False j"
  have "ptr_val (array_ptr_index p False i) \<in> ptr_span (array_ptr_index p False i)"
    by (rule intvl_self) simp
  then have "ptr_val (array_ptr_index p False i) \<in> ptr_span p \<inter> ptr_span q"
    using ptr_span_array_ptr_index_subset_ptr_span[OF i, of p False]
      ptr_span_array_ptr_index_subset_ptr_span[OF j, of q False] unfolding e by blast
  then show False
    unfolding d by (rule emptyE)
qed

lemma w16_other:
  fixes p :: "(16 word['n::array_max_count]) ptr" and q :: "(16 word['m::array_max_count]) ptr"
  assumes d: "ptr_span p \<inter> ptr_span q = {}" and i: "i < CARD('m)"
  shows "heap_w16 (w16.heap_array_map p f s) (PTR_COERCE(16 word['m] \<rightarrow> 16 word) q +\<^sub>p int i) =
    heap_w16 s (PTR_COERCE(16 word['m] \<rightarrow> 16 word) q +\<^sub>p int i)"
  unfolding w16_index[symmetric] using w16_neq[OF d _ i] by (intro w16_map_other) metis

lemma w16_same:
  "i < CARD('n) \<Longrightarrow> heap_w16 (w16.heap_array_map (p :: (16 word['n::array_max_count]) ptr) (\<lambda>_. v) s)
     (PTR_COERCE(16 word['n] \<rightarrow> 16 word) p +\<^sub>p int i) = v.[i]"
  unfolding w16_index[symmetric] by (rule w16_map_same)

lemma ginit_w16: "\<exists>y. heap_w16 (ginit s) =
    heap_w16 (w16.heap_array_map cpdext_' (\<lambda>_. Gzip_C.cpdext_initial_value)
    (w16.heap_array_map cpdist_' (\<lambda>_. Gzip_C.cpdist_initial_value)
    (w16.heap_array_map cplext_' (\<lambda>_. Gzip_C.cplext_initial_value)
    (w16.heap_array_map cplens_' (\<lambda>_. Gzip_C.cplens_initial_value) y))))"
proof -
  have a: "heap_w16 (rsync_''_update f (exit_code_''_update g (level_''_update h y))) = heap_w16 y" for f g h y
    by simp
  show ?thesis
    unfolding ginit_def a by (rule exI) (rule refl)
qed

lemma ginit_ctabs:
  assumes v: "ginit_valid s"
    and d: "ptr_span cpdext_' \<inter> ptr_span cplens_' = {}" "ptr_span cpdist_' \<inter> ptr_span cplens_' = {}"
      "ptr_span cplext_' \<inter> ptr_span cplens_' = {}" "ptr_span cpdext_' \<inter> ptr_span cplext_' = {}"
      "ptr_span cpdist_' \<inter> ptr_span cplext_' = {}" "ptr_span cpdext_' \<inter> ptr_span cpdist_' = {}"
  shows "ctabs_ok (ginit s)"
proof -
  obtain y where e: "heap_w16 (ginit s) =
      heap_w16 (w16.heap_array_map cpdext_' (\<lambda>_. Gzip_C.cpdext_initial_value)
      (w16.heap_array_map cpdist_' (\<lambda>_. Gzip_C.cpdist_initial_value)
      (w16.heap_array_map cplext_' (\<lambda>_. Gzip_C.cplext_initial_value)
      (w16.heap_array_map cplens_' (\<lambda>_. Gzip_C.cplens_initial_value) y))))"
    using ginit_w16 by blast
  have 1: "heap_w16 (ginit s) (LBp +\<^sub>p int i) = Gzip_C.cplens_initial_value.[i]" if "i < 31" for i
    unfolding e using that by (simp add: w16_other[OF d(1)] w16_other[OF d(2)] w16_other[OF d(3)] w16_same)
  have 2: "heap_w16 (ginit s) (LEp +\<^sub>p int i) = Gzip_C.cplext_initial_value.[i]" if "i < 31" for i
    unfolding e using that by (simp add: w16_other[OF d(4)] w16_other[OF d(5)] w16_same)
  have 3: "heap_w16 (ginit s) (DBp +\<^sub>p int i) = Gzip_C.cpdist_initial_value.[i]" if "i < 30" for i
    unfolding e using that by (simp add: w16_other[OF d(6)] w16_same)
  have 4: "heap_w16 (ginit s) (DEp +\<^sub>p int i) = Gzip_C.cpdext_initial_value.[i]" if "i < 30" for i
    unfolding e using that by (simp add: w16_same)
  show ?thesis
    using v unfolding ctabs_ok_def tab16_def ginit_valid_def
    by (simp add: 1 2 3 4 cplens_val cplext_val cpdist_val cpdext_val)
qed

subsection \<open>Preconditions in terms of the C types\<close>

text \<open>The seven tables are allocated as objects of their C array types. Tables of different types
  are then disjoint; for the two pairs of tables of the same type, this needs distinct addresses.\<close>

definition tables_alloc :: "lifted_globals \<Rightarrow> bool" where
  "tables_alloc s \<longleftrightarrow>
    IS_VALID(32 signed word[29]) s extra_lbits_' \<and> IS_VALID(32 signed word[30]) s extra_dbits_' \<and>
    IS_VALID(32 signed word[19]) s extra_blbits_' \<and>
    IS_VALID(16 word[31]) s cplens_' \<and> IS_VALID(16 word[31]) s cplext_' \<and>
    IS_VALID(16 word[30]) s cpdist_' \<and> IS_VALID(16 word[30]) s cpdext_' \<and>
    cplens_' \<noteq> cplext_' \<and> cpdist_' \<noteq> cpdext_'"

lemma tables_alloc_valid: "tables_alloc s \<Longrightarrow> ginit_valid s"
  unfolding tables_alloc_def ginit_valid_def
  apply (elim conjE)
  apply (drule heap_s32'array_29.ptr_valid_imp_v heap_s32'array_30.ptr_valid_imp_v heap_s32'array_19.ptr_valid_imp_v)+
  apply (drule heap_w16'array_31.ptr_valid_imp_v heap_w16'array_30.ptr_valid_imp_v)+
  apply (simp add: valid_array_base.valid_array_def xw_index w16_index)
  done

lemma xw_neq:
  fixes p :: "(32 signed word['n::array_max_count]) ptr" and q :: "(32 signed word['m::array_max_count]) ptr"
  assumes d: "ptr_span p \<inter> ptr_span q = {}" and i: "i < CARD('n)" and j: "j < CARD('m)"
  shows "xw (PTR_COERCE(32 signed word['n] \<rightarrow> 32 signed word) p) i \<noteq> xw (PTR_COERCE(32 signed word['m] \<rightarrow> 32 signed word) q) j"
proof
  assume "xw (PTR_COERCE(32 signed word['n] \<rightarrow> 32 signed word) p) i = xw (PTR_COERCE(32 signed word['m] \<rightarrow> 32 signed word) q) j"
  then have e: "array_ptr_index p False i = array_ptr_index q False j"
    unfolding xw_index[symmetric] by (metis ptr_coerce_id ptr_coerce_idem)
  have "ptr_val (array_ptr_index p False i) \<in> ptr_span (array_ptr_index p False i)"
    by (rule intvl_self) simp
  then have "ptr_val (array_ptr_index p False i) \<in> ptr_span p \<inter> ptr_span q"
    using ptr_span_array_ptr_index_subset_ptr_span[OF i, of p False]
      ptr_span_array_ptr_index_subset_ptr_span[OF j, of q False] unfolding e by blast
  then show False
    unfolding d by (rule emptyE)
qed

lemma typ_uinfo_neq:
  assumes "size_of TYPE('a::mem_type) \<noteq> size_of TYPE('b::mem_type)"
  shows "typ_uinfo_t TYPE('a) \<noteq> typ_uinfo_t TYPE('b)"
  using assms by (auto simp: size_of_def dest: arg_cong[of _ _ size_td])

lemma disjoint_compat:
  assumes "ptr_span extra_lbits_' \<inter> ptr_span extra_dbits_' = {}"
    and "ptr_span extra_lbits_' \<inter> ptr_span extra_blbits_' = {}"
    and "ptr_span extra_dbits_' \<inter> ptr_span extra_blbits_' = {}"
  shows xcompat
  using xw_neq[OF assms(1)] xw_neq[OF assms(2)] xw_neq[OF assms(3)] by (simp add: xcompat_def)

lemma tables_alloc_compat:
  assumes "tables_alloc s"
  shows xcompat
proof -
  have r: "root_ptr_valid (heap_typing s) extra_lbits_'" "root_ptr_valid (heap_typing s) extra_dbits_'"
      "root_ptr_valid (heap_typing s) extra_blbits_'"
    using assms unfolding tables_alloc_def sw32'array_29.ptr_valid.unfold sw32'array_30.ptr_valid.unfold
      sw32'array_19.ptr_valid.unfold by blast+
  show ?thesis
    by (rule disjoint_compat; rule root_ptr_valid_type_neq_disjoint; (rule r typ_uinfo_neq)?; simp)
qed

lemma tables_alloc_ctabs:
  assumes a: "tables_alloc s"
  shows "ctabs_ok (ginit s)"
proof -
  have r: "root_ptr_valid (heap_typing s) cplens_'" "root_ptr_valid (heap_typing s) cplext_'"
      "root_ptr_valid (heap_typing s) cpdist_'" "root_ptr_valid (heap_typing s) cpdext_'"
    using a unfolding tables_alloc_def w16'array_31.ptr_valid.unfold w16'array_30.ptr_valid.unfold by blast+
  have n: "cplext_' \<noteq> cplens_'" "cpdext_' \<noteq> cpdist_'"
    using a unfolding tables_alloc_def by auto
  have t: "typ_uinfo_t TYPE(16 word[30]) \<noteq> typ_uinfo_t TYPE(16 word[31])"
    by (rule typ_uinfo_neq) simp
  show ?thesis
    apply (rule ginit_ctabs[OF tables_alloc_valid[OF a]])
         apply (rule root_ptr_valid_type_neq_disjoint[OF r(4) r(1) t])
        apply (rule root_ptr_valid_type_neq_disjoint[OF r(3) r(1) t])
       apply (rule root_ptr_valid_same_type_neq_disjoint[OF r(2) r(1), THEN iffD1, OF n(1)])
      apply (rule root_ptr_valid_type_neq_disjoint[OF r(4) r(2) t])
     apply (rule root_ptr_valid_type_neq_disjoint[OF r(3) r(2) t])
    apply (rule root_ptr_valid_same_type_neq_disjoint[OF r(4) r(3), THEN iffD1, OF n(2)])
    done
qed

text \<open>The result for \<open>init'globals\<close> alone. Besides the table conditions, it says what the function
  leaves unchanged, and that it sets the compression level to 6 and \<open>rsync\<close> to 0.\<close>

theorem init'globals'_tables:
  assumes "tables_alloc s" and "trees_'' s = Gzip_C.trees_initial_value"
  shows "init'globals' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> etabs_ok t \<and> descs_ok t \<and> ct_ready t \<and> ctabs_ok t \<and>
    level_'' t = 6 \<and> rsync_'' t = 0 \<and> heap_typing t = heap_typing s \<and> heap_w8 t = heap_w8 s \<and>
    heap_gz_work_C t = heap_gz_work_C s \<and> trees_'' t = trees_'' s\<rbrace>"
  using tables_alloc_valid[OF assms(1)] tables_alloc_compat[OF assms(1)] ct_ready_zero[OF assms(2)]
    tables_alloc_ctabs[OF assms(1)]
  unfolding init_iff by (simp add: ginit_etabs ginit_descs ginit_frame ginit_valid_def)

text \<open>The validity of the tables cannot be dropped: without it, \<open>init'globals'\<close> fails.\<close>

theorem init'globals'_no_fail_iff: "init'globals' \<bullet> s \<lbrace>\<lambda>_ _. True\<rbrace> \<longleftrightarrow> ginit_valid s"
  unfolding init_iff by simp

section \<open>The main theorems from program start\<close>

text \<open>
  The main theorems assume that the constant tables hold their values. Here the programs first run
  \<open>init'globals\<close>, the function that the C parser generates from the initialisers of the global
  variables. What remains to assume is that the tables are allocated (\<^const>\<open>tables_alloc\<close>) and, for
  the compressor, that the array \<open>trees\<close> is zero: C sets static objects without an initialiser
  to zero, which \<open>init'globals\<close> does not model.
\<close>

text \<open>The compressor: initialise the globals, set the level and \<open>rsync\<close> as Gzip's option parsing
  does, and run \<open>zip\<close>.\<close>

definition zip_main where
  "zip_main lv rs p n out cap work nm stamp = do {
     init'globals';
     set_level' lv;
     set_rsync' rs;
     zip' p n out cap work nm stamp
   }"

definition unzip_main where
  "unzip_main q n outp cap work = do {
     init'globals';
     unzip' q n outp cap work
   }"

text \<open>The memory layout that \<open>unzip\<close> needs: \<^const>\<open>unzip_pre\<close> without the condition on the tables.\<close>

definition unzip_mem :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> gz_work_C ptr \<Rightarrow> bool" where
  "unzip_mem s q cs n outp cap work \<longleftrightarrow> (let ib = inbuf_C (heap_gz_work_C s work); wd = window_C (heap_gz_work_C s work);
      hp = huft_pool_C (heap_gz_work_C s work); hb = hdr_C (heap_gz_work_C s work) in
     IS_VALID(gz_work_C) s work \<and>
     bytes_at s q cs \<and> unat n = length cs \<and> (\<forall>k < length cs. \<not> in_buf ib 32768 (q +\<^sub>p int k)) \<and>
     valid_buf s ib 32768 \<and> valid_buf s wd 32768 \<and> valid_buf s outp (unat cap) \<and>
     (\<forall>j < 32768. \<not> in_buf ib 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf q (length cs) (wd +\<^sub>p int j) \<and>
        \<not> in_buf outp (unat cap) (wd +\<^sub>p int j)) \<and>
     (\<forall>j < unat cap. \<not> in_buf ib 32768 (outp +\<^sub>p int j) \<and> \<not> in_buf q (length cs) (outp +\<^sub>p int j)) \<and>
     (\<forall>j < 13. IS_VALID(8 word) s (hb +\<^sub>p int j) \<and> \<not> in_buf ib 32768 (hb +\<^sub>p int j) \<and>
        \<not> in_buf q (length cs) (hb +\<^sub>p int j) \<and> \<not> in_buf outp (unat cap) (hb +\<^sub>p int j)) \<and>
     (\<forall>x < 0x40000. IS_VALID(huft_C) s (hp +\<^sub>p int x)))"

lemma unzip_pre_iff: "unzip_pre s q cs n outp cap work \<longleftrightarrow> unzip_mem s q cs n outp cap work \<and> ctabs_ok s"
  unfolding unzip_pre_def unzip_mem_def Let_def by (rule iffI; (elim conjE)?; intro conjI; assumption)

text \<open>The memory conditions depend only on the heap typing, the bytes and the work area.\<close>

lemma frame_cong:
  assumes "heap_typing t = heap_typing s" "heap_w8 t = heap_w8 s" "heap_gz_work_C t = heap_gz_work_C s"
  shows "bytes_at t = bytes_at s" "zip_mem t = zip_mem s" "name_ok t = name_ok s" "unzip_mem t = unzip_mem s"
  by (simp_all add: fun_eq_iff bytes_at_def zip_mem_def name_ok_def unzip_mem_def valid_buf_def assms)

lemma init_bind: "ginit_valid s \<Longrightarrow> g \<bullet> (ginit s) \<lbrace>Q\<rbrace> \<Longrightarrow> (do { init'globals'; g }) \<bullet> s \<lbrace>Q\<rbrace>"
  by (rule runs_to_bind_res) (simp add: init_iff)

lemma unzip_main_pre:
  assumes m: "unzip_mem s q cs n outp cap work" and a: "tables_alloc s"
  shows "unzip_pre (ginit s) q cs n outp cap work"
  unfolding unzip_pre_iff using m tables_alloc_ctabs[OF a]
  by (simp add: frame_cong(4)[of "ginit s" s] ginit_frame)

text \<open>The decompressor from program start reproduces what the specification decodes.\<close>

theorem unzip_main_correct:
  fixes s :: lifted_globals
  assumes m: "unzip_mem s q cs n outp cap work" and a: "tables_alloc s"
    and sp: "gunzip_all cs = Some out" and sz: "length out < 2 ^ 63"
  shows "unzip_main q n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
     (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j))\<rbrace>"
  unfolding unzip_main_def
  apply (rule init_bind[OF tables_alloc_valid[OF a]])
  using unzip_main_pre[OF m a] unfolding unzip_pre_def Let_def
  by (intro unzip'_correct[OF _ _ _ _ _ _ _ _ _ _ _ sp sz]) auto

text \<open>On arbitrary input, the decompressor from program start succeeds exactly on valid gzip files.\<close>

theorem unzip_main_iff:
  fixes s :: lifted_globals
  assumes m: "unzip_mem s q cs n outp cap work" and a: "tables_alloc s"
    and sz: "258 * (8 * length cs + 2 ^ 20) < 2 ^ 63"
  shows "unzip_main q n outp cap work \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<longleftrightarrow> gunzip_all cs \<noteq> None) \<and>
    (\<forall>out. gunzip_all cs = Some out \<longrightarrow> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
       (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
       (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j))\<rbrace>"
  unfolding unzip_main_def
  apply (rule init_bind[OF tables_alloc_valid[OF a]])
  using unzip_main_pre[OF m a] unfolding unzip_pre_def Let_def
  by (intro unzip'_iff[OF _ _ _ _ _ _ _ _ _ _ _ sz]) auto

lemma unzip_main_inverse:
  fixes s :: lifted_globals
  assumes m: "unzip_mem s q cs n outp cap work" and a: "tables_alloc s"
    and sp: "gunzip cs = Some (inp, length cs)" and sz: "length inp < 2 ^ 63"
  shows "unzip_main q n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = min (length inp) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length inp) \<and>
     (\<forall>j < min (length inp) (unat cap). heap_w8 t (outp +\<^sub>p int j) = inp ! j))\<rbrace>"
  by (rule unzip_main_correct[OF m a gunzip_all_single[OF sp] sz])

text \<open>
  The round trip from program start, for every level from 1 to 9, with or without \<open>--rsyncable\<close>:
  the compressor returns 0 and writes a gzip member \<open>cs\<close> that the specification decodes to the input,
  and the decompressor, started in any suitable memory layout, reproduces the input from \<open>cs\<close>.
\<close>

theorem zip_main_round_trip:
  fixes s :: lifted_globals and p out nm :: "8 word ptr" and n cap stamp :: ulg and work :: "gz_work_C ptr"
  assumes a: "tables_alloc s" and tz: "trees_'' s = Gzip_C.trees_initial_value"
    and src: "bytes_at s p inp" and len: "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and rsi: "rs \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and mem: "zip_mem s p inp nm name out cap work"
    and lv: "lv \<in> {1..9}" and nmo: "name_ok s nm name"
  shows "zip_main lv rs p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound rs inp nm name \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_mem s' q cs n' outp cap' work' \<and> tables_alloc s' \<longrightarrow>
       unzip_main q n' outp cap' work' \<bullet> s' \<lbrace>\<lambda>r' t'.
         r' = Result 0 \<and> unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and>
         (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
         (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (outp +\<^sub>p int j) = inp ! j)\<rbrace>))\<rbrace>"
proof -
  define u where "u = rsync_''_update (\<lambda>_. word_of_int rs) (level_''_update (\<lambda>_. word_of_int lv) (ginit s))"
  have f: "heap_typing u = heap_typing s" "heap_w8 u = heap_w8 s" "heap_gz_work_C u = heap_gz_work_C s"
    by (simp_all add: u_def ginit_frame)
  have et: "etabs_ok u"
    using tables_alloc_valid[OF a] tables_alloc_compat[OF a] ginit_etabs[of s]
    by (simp add: u_def etabs_ok_def etab_def ginit_valid_def)
  have ds: "descs_ok u"
    using ginit_descs[of s] by (simp add: u_def descs_ok_def)
  have cr: "ct_ready u"
    by (rule ct_ready_zero) (simp add: u_def ginit_frame tz)
  have "lv \<in> {1, 2, 3, 4, 5, 6, 7, 8, 9}"
    using lv by auto
  then have l: "sint (level_'' u) \<in> {1..9}"
    by (auto simp: u_def)
  have r: "rsync_'' u \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54"
    using rsi by (auto simp: u_def)
  have sz': "length inp < 2 ^ 63"
    using sz by simp
  have rb0: "zip_size (rsync_'' u \<noteq> 0) (length inp) m \<le> zip_size (rs \<noteq> 0) (length inp) m" for m
  proof (cases "rsync_'' u = 0")
    case True
    then show ?thesis
      using zip_size_rs[of "length inp" m "rs \<noteq> 0"] by simp
  next
    case False
    then have "rs \<noteq> 0"
      by (auto simp: u_def)
    then show ?thesis
      using False by simp
  qed
  have rb: "zip_bound (rsync_'' u) inp nm name \<le> zip_bound rs inp nm name"
    unfolding zip_bound_def by (rule rb0)
  have z0: "zip' p n out cap work nm stamp \<bullet> u \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound (rsync_'' u) inp nm name \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j))\<rbrace>"
    by (rule runs_to_weaken[OF zip_round_trip[OF _ len sz r _ et ds cr l, of p nm name out cap work stamp]])
      (use src mem nmo in \<open>auto simp: frame_cong[OF f]\<close>)
  have z: "zip' p n out cap work nm stamp \<bullet> u \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound rs inp nm name \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j))\<rbrace>"
    by (rule runs_to_weaken[OF z0], elim conjE exE) (intro conjI exI, (assumption | erule order_trans[OF _ rb])+)
  show ?thesis
    unfolding zip_main_def set_level'_def set_rsync'_def
    apply (rule init_bind[OF tables_alloc_valid[OF a]])
    apply (rule modify_bind_runs)
    apply (rule modify_bind_runs)
    apply (rule runs_to_weaken[OF z[unfolded u_def]])
    apply (elim conjE exE)
    subgoal for r t cs
      apply (intro conjI, assumption)
      apply (rule exI[of _ cs])
      apply (intro conjI allI impI; (assumption)?)
       apply blast
      apply (erule conjE)
      apply (rule unzip_main_inverse[OF _ _ _ sz']; assumption)
      done
    done
qed

end

end
