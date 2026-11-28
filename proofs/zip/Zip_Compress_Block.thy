theory Zip_Compress_Block
  imports Zip_Ct_Init
begin

section \<open>\<open>compress_block\<close>: emitting the tokens of a block\<close>

context gzip_core_global_addresses
begin

subsection \<open>Trees and the token buffers\<close>

text \<open>The tree at offset \<open>tree\<close> holds the canonical code with lengths \<open>ls\<close>.\<close>

definition tree_ok :: "nat list \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "tree_ok ls tree s \<longleftrightarrow> 0 \<le> tree \<and> nat tree + length ls \<le> 991 \<and>
     (\<forall>n < length ls. ls ! n \<noteq> 0 \<longrightarrow> ls ! n \<le> 15 \<and> unat (len_C (trees_'' s.[nat tree + n])) = ls ! n \<and>
        code_ok ls n (code_C (trees_'' s.[nat tree + n])))"

text \<open>
  The tokens of the current block: bit \<open>k\<close> of \<open>flag_buf\<close> tells whether token \<open>k\<close> is a match;
  \<open>inbuf[k]\<close> holds the literal or the match length minus 3, and the distances minus 1 of the
  matches are stored in order in \<open>d_buf\<close>.
\<close>

definition fbit :: "lifted_globals \<Rightarrow> nat \<Rightarrow> bool" where
  "fbit s k \<longleftrightarrow> bit (flag_buf_'' s.[k div 8]) (k mod 8)"

definition mc :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat" where
  "mc s k = length (filter (fbit s) [0..<k])"

definition tok :: "lifted_globals \<Rightarrow> nat \<Rightarrow> token" where
  "tok s k = (if fbit s k
     then Copy (unat (heap_w8 s (inbuf_'' s +\<^sub>p int k)) + 3) (unat (heap_w16 s (d_buf_'' s +\<^sub>p int (mc s k))) + 1)
     else Lit (heap_w8 s (inbuf_'' s +\<^sub>p int k)))"

definition buf_toks :: "lifted_globals \<Rightarrow> nat \<Rightarrow> token list" where
  "buf_toks s n = map (tok s) [0..<n]"

lemma mc_Suc: "mc s (Suc k) = mc s k + (if fbit s k then 1 else 0)"
  by (simp add: mc_def)

subsection \<open>Frames\<close>

lemma berase_sel2:
  assumes "berase t = berase s"
  shows "trees_'' t = trees_'' s" "length_code_'' t = length_code_'' s" "base_length_'' t = base_length_'' s"
    "dist_code_'' t = dist_code_'' s" "base_dist_'' t = base_dist_'' s" "flag_buf_'' t = flag_buf_'' s"
    "last_lit_'' t = last_lit_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
proof -
  have "trees_'' (berase t) = trees_'' (berase s)" "length_code_'' (berase t) = length_code_'' (berase s)"
    "base_length_'' (berase t) = base_length_'' (berase s)" "dist_code_'' (berase t) = dist_code_'' (berase s)"
    "base_dist_'' (berase t) = base_dist_'' (berase s)" "flag_buf_'' (berase t) = flag_buf_'' (berase s)"
    "last_lit_'' (berase t) = last_lit_'' (berase s)" "inbuf_'' (berase t) = inbuf_'' (berase s)"
    "d_buf_'' (berase t) = d_buf_'' (berase s)" "heap_w16 (berase t) = heap_w16 (berase s)"
    "\<And>p. IS_VALID(16 word) (berase t) p = IS_VALID(16 word) (berase s) p"
    using assms by simp_all
  then show "trees_'' t = trees_'' s" "length_code_'' t = length_code_'' s" "base_length_'' t = base_length_'' s"
    "dist_code_'' t = dist_code_'' s" "base_dist_'' t = base_dist_'' s" "flag_buf_'' t = flag_buf_'' s"
    "last_lit_'' t = last_lit_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    by (simp_all add: berase_def)
qed

lemma bframe_sel:
  assumes "bframe s t"
  shows "trees_'' t = trees_'' s" "length_code_'' t = length_code_'' s" "base_length_'' t = base_length_'' s"
    "dist_code_'' t = dist_code_'' s" "base_dist_'' t = base_dist_'' s" "flag_buf_'' t = flag_buf_'' s"
    "last_lit_'' t = last_lit_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
proof -
  have e: "berase t = berase s"
    using assms unfolding bframe_def by blast
  show "trees_'' t = trees_'' s" "length_code_'' t = length_code_'' s" "base_length_'' t = base_length_'' s"
    "dist_code_'' t = dist_code_'' s" "base_dist_'' t = base_dist_'' s" "flag_buf_'' t = flag_buf_'' s"
    "last_lit_'' t = last_lit_'' s" "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "heap_w16 t = heap_w16 s"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    using berase_sel2[OF e] by simp_all
qed

lemma tables_ok_bframe:
  assumes "bframe s t"
  shows "tables_ok t \<longleftrightarrow> tables_ok s"
  unfolding tables_ok_def using bframe_sel[OF assms] by simp

lemma tree_ok_bframe:
  assumes "bframe s t"
  shows "tree_ok ls tree t \<longleftrightarrow> tree_ok ls tree s"
  unfolding tree_ok_def using bframe_sel[OF assms] by simp

subsection \<open>Sending a code\<close>

lemma send_code_bits:
  fixes s :: lifted_globals and c lw :: "16 word"
  assumes bw: "bw_ok B s" and m: "omem_ok s" and c: "code_ok ls n c"
    and l: "unat lw = ls ! n" "1 \<le> ls ! n" "ls ! n \<le> 15"
  shows "send_bits' (uint c) (uint lw) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ code_bits ls n) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  have ul: "uint lw = int (ls ! n)"
    by (simp only: int_unat[symmetric] l(1))
  have uc: "uint c = int (unat c)"
    by (simp only: int_unat)
  have cl: "unat c < 2 ^ (ls ! n)" "lsb_bits (ls ! n) (unat c) = code_bits ls n"
    using c unfolding code_ok_def by simp_all
  have v: "0 \<le> uint c" "uint c < 2 ^ nat (uint lw)"
  proof -
    show "0 \<le> uint c"
      by simp
    have "int (unat c) < int (2 ^ (ls ! n))"
      using cl(1) by (simp only: of_nat_less_iff)
    then show "uint c < 2 ^ nat (uint lw)"
      unfolding ul uc by simp
  qed
  have ln: "1 \<le> uint lw" "uint lw \<le> 15"
    unfolding ul using l(2,3) by simp_all
  have e: "lsb_bits (nat (uint lw)) (nat (uint c)) = code_bits ls n"
    unfolding ul uc using cl(2) by simp
  show ?thesis
    using send_bits'_correct[OF bw m v ln] unfolding e .
qed

subsection \<open>One literal\<close>

lemma lit_step:
  fixes s :: lifted_globals and ltree lc :: int and rv :: "32 word"
  assumes bw: "bw_ok B s" and m: "omem_ok s" and tr: "tree_ok lt ltree s"
    and lcb: "0 \<le> lc" "nat lc < length lt" "lt ! nat lc \<noteq> 0"
  shows "(do {
      x \<leftarrow> guard (\<lambda>_. ltree + lc < 991);
      guard (\<lambda>_. 0 \<le> ltree + lc);
      value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + word_of_int lc :: 32 signed word)])));
      length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + word_of_int lc :: 32 signed word)])));
      ret \<leftarrow> send_bits' value length;
      return rv
    }) \<bullet> s \<lbrace>\<lambda>r t. r = Result rv \<and> bw_ok (B @ code_bits lt (nat lc)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  have t: "0 \<le> ltree" "nat ltree + length lt \<le> 991"
      "lt ! nat lc \<le> 15" "unat (len_C (trees_'' s.[nat ltree + nat lc])) = lt ! nat lc"
      "code_ok lt (nat lc) (code_C (trees_'' s.[nat ltree + nat lc]))"
  proof -
    have a: "0 \<le> ltree" "nat ltree + length lt \<le> 991"
        "\<forall>n < length lt. lt ! n \<noteq> 0 \<longrightarrow> lt ! n \<le> 15 \<and> unat (len_C (trees_'' s.[nat ltree + n])) = lt ! n \<and>
          code_ok lt n (code_C (trees_'' s.[nat ltree + n]))"
      using tr unfolding tree_ok_def by blast+
    show "0 \<le> ltree" "nat ltree + length lt \<le> 991"
      "lt ! nat lc \<le> 15" "unat (len_C (trees_'' s.[nat ltree + nat lc])) = lt ! nat lc"
      "code_ok lt (nat lc) (code_C (trees_'' s.[nat ltree + nat lc]))"
      using a(1,2) a(3)[rule_format, OF lcb(2,3)] by simp_all
  qed
  have g: "ltree + lc < 991" "0 \<le> ltree + lc"
    using t lcb by simp_all
  have idx: "unat (word_of_int ltree + word_of_int lc :: 32 signed word) = nat ltree + nat lc"
  proof -
    have e: "(word_of_int ltree + word_of_int lc :: 32 signed word) = of_int (ltree + lc)"
      by simp
    show ?thesis
      unfolding e using g t(1) lcb(1) unat_of_int_small[where 'a = "32 signed" and x = "ltree + lc"]
      by (simp add: nat_add_distrib)
  qed
  have l1: "1 \<le> lt ! nat lc"
    using lcb(3) by simp
  note S = send_code_bits[OF bw m t(5) t(4) l1 t(3)]
  show ?thesis
    apply runs_to_vcg
      using g apply simp_all
    unfolding idx
    apply (rule runs_to_weaken[OF S])
    by simp
qed


subsection \<open>One match\<close>

lemma tree_ok_sym:
  assumes "tree_ok ls tree s" "n < length ls" "ls ! n \<noteq> 0"
  shows "0 \<le> tree" "nat tree + length ls \<le> 991" "1 \<le> ls ! n" "ls ! n \<le> 15"
    "unat (len_C (trees_'' s.[nat tree + n])) = ls ! n" "code_ok ls n (code_C (trees_'' s.[nat tree + n]))"
proof -
  have a: "0 \<le> tree" "nat tree + length ls \<le> 991"
      "\<forall>n < length ls. ls ! n \<noteq> 0 \<longrightarrow> ls ! n \<le> 15 \<and> unat (len_C (trees_'' s.[nat tree + n])) = ls ! n \<and>
        code_ok ls n (code_C (trees_'' s.[nat tree + n]))"
    using assms(1) unfolding tree_ok_def by blast+
  show "0 \<le> tree" "nat tree + length ls \<le> 991" "1 \<le> ls ! n" "ls ! n \<le> 15"
    "unat (len_C (trees_'' s.[nat tree + n])) = ls ! n" "code_ok ls n (code_C (trees_'' s.[nat tree + n]))"
    using a(1,2) a(3)[rule_format, OF assms(2,3)] assms(3) by simp_all
qed

lemma tables_len:
  assumes "tables_ok s" "3 \<le> l" "l \<le> 258"
  shows "unat (length_code_'' s.[l - 3]) = len_code l"
  using assms unfolding tables_ok_def by blast

lemma tables_blen:
  assumes "tables_ok s" "c < 28"
  shows "sint (base_length_'' s.[c]) = int (len_base ! c) - 3"
  using assms unfolding tables_ok_def by blast

lemma tables_dist:
  assumes "tables_ok s" "1 \<le> d" "d \<le> 32768"
  shows "unat (if d - 1 < 256 then dist_code_'' s.[d - 1] else dist_code_'' s.[256 + (d - 1) div 128]) = dist_code d"
  using assms unfolding tables_ok_def by blast

lemma tables_bdist:
  assumes "tables_ok s" "c < 30"
  shows "sint (base_dist_'' s.[c]) = int (dist_base ! c) - 1"
  using assms unfolding tables_ok_def by blast

lemma unat_word_add_small:
  fixes a :: int and b :: "32 word"
  assumes "0 \<le> a" "nat a + unat b < 2 ^ 32"
  shows "unat (word_of_int a + b) = nat a + unat b"
proof -
  have "unat (word_of_int a :: 32 word) = nat a"
    using assms unat_of_int_small[where 'a = 32 and x = a] by simp
  then show ?thesis
    using assms unat_add_lem[of "word_of_int a :: 32 word" b] by simp
qed

lemma len_extra_28: "len_extra ! 28 = 0"
  by eval

lemma len_base_ge3: "c < 29 \<Longrightarrow> 3 \<le> len_base ! c"
proof -
  have "\<forall>c \<in> set [0..<29]. 3 \<le> len_base ! c"
    by eval
  then show "c < 29 \<Longrightarrow> 3 \<le> len_base ! c"
    by simp
qed

lemma dist_base_ge1: "c < 30 \<Longrightarrow> 1 \<le> dist_base ! c"
proof -
  have "\<forall>c \<in> set [0..<30]. 1 \<le> dist_base ! c"
    by eval
  then show "c < 30 \<Longrightarrow> 1 \<le> dist_base ! c"
    by simp
qed

lemma sint_small32:
  fixes w :: "32 word"
  assumes "unat w < 2 ^ 31"
  shows "sint w = int (unat w)"
proof -
  have "int (unat w) < int (2 ^ 31)"
    using assms by (simp only: of_nat_less_iff)
  then have u: "uint w < 2 ^ 31" "0 \<le> uint w"
    by simp_all
  have "sint (word_of_int (uint w) :: 32 word) = uint w"
    apply (rule sint_of_int_eq)
     apply (rule order_trans[of _ 0])
    using u by simp_all
  then show ?thesis
    by simp
qed

lemma unat_scast_nonneg:
  fixes b :: "32 signed word"
  assumes "0 \<le> sint b"
  shows "unat (SCAST(32 signed \<rightarrow> 32) b) = nat (sint b)"
proof -
  have lt: "sint b < 2 ^ 31"
    using sint_lt[of b] by simp
  have "SCAST(32 signed \<rightarrow> 32) b = (word_of_int (sint b) :: 32 word)"
    by (rule scast_eq)
  then show ?thesis
    using assms lt unat_of_int_small[where 'a = 32 and x = "sint b"] by simp
qed

lemma unat_ucast_8_32: "unat (UCAST(8 \<rightarrow> 32) x) = unat x"
  using unat_lt2p[of x] by (simp add: unat_ucast)

lemma unat_ucast_16_32': "unat (UCAST(16 \<rightarrow> 32) x) = unat x"
  using unat_lt2p[of x] by (simp add: unat_ucast)

lemma xl_sint:
  assumes "etabs_ok s" "c < 29"
  shows "sint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate c CHR ''1'']))) = int (len_extra ! c)"
  using sint_small32[of "heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate c CHR ''1'']))"]
    xl(2)[OF assms] len_extra_le5[OF assms(2)] by simp

lemma xd_sint:
  assumes "etabs_ok s" "c < 30"
  shows "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))) = int (dist_extra ! c)"
  using sint_small32[of "heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))"]
    xd(2)[OF assms] dist_extra_le13[OF assms(2)] by simp

lemma etabs_ok_bframe:
  assumes "bframe s t"
  shows "etabs_ok t \<longleftrightarrow> etabs_ok s"
proof -
  have e: "berase t = berase s"
    using assms unfolding bframe_def by blast
  have "heap_w32 (berase t) = heap_w32 (berase s)" "IS_VALID(32 word) (berase t) = IS_VALID(32 word) (berase s)"
    using e by simp_all
  then have "heap_w32 t = heap_w32 s" "IS_VALID(32 word) t = IS_VALID(32 word) s"
    by (simp_all add: berase_def)
  then show ?thesis
    by (rule etabs_ok_cong)
qed

definition lx_send :: "int \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "lx_send lc code extra = unless (extra = 0) (do {
     guard (\<lambda>s. - INT_MAX - 1 \<le> lc - sint (base_length_'' s.[unat code]));
     guard (\<lambda>s. lc - sint (base_length_'' s.[unat code]) \<le> INT_MAX);
     lc \<leftarrow> gets (\<lambda>s. lc - sint (base_length_'' s.[unat code]));
     send_bits' lc extra
   })"

definition dx_send :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "dx_send dist code extra = unless (extra = 0) (do {
     dist \<leftarrow> gets (\<lambda>s. dist - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat code]));
     send_bits' (sint dist) extra
   })"

definition dcode_get :: "32 word \<Rightarrow> (int, lifted_globals) res_monad" where
  "dcode_get dist = condition (\<lambda>s. dist < 0x100)
     (gets (\<lambda>s. uint (dist_code_'' s.[unat dist])))
     (do {
        guard (\<lambda>_. 0x100 + (dist >> 7) < 0x200);
        gets (\<lambda>s. uint (dist_code_'' s.[unat (0x100 + (dist >> 7))]))
      })"

lemma lx_send_correct:
  fixes s :: lifted_globals and lc :: int and cw :: "32 word"
  assumes bw: "bw_ok B s" and m: "omem_ok s" and tb: "tables_ok s"
    and c: "unat cw = c" "c < 29" and l: "len_base ! c \<le> l" "l - len_base ! c < 2 ^ (len_extra ! c)"
    and lc: "lc = int (l - 3)"
  shows "lx_send lc cw (int (len_extra ! c)) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ lsb_bits (len_extra ! c) (l - len_base ! c)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  show ?thesis
  proof (cases "len_extra ! c = 0")
    case True
    show ?thesis
      unfolding lx_send_def True
      apply runs_to_vcg
      using bw m by (simp_all add: lsb_bits_def)
  next
    case False
    have c28: "c < 28"
      using c(2) False len_extra_28 by (cases "c = 28") simp_all
    have b3: "3 \<le> len_base ! c"
      using len_base_ge3[OF c(2)] .
    have bl: "sint (base_length_'' s.[unat cw]) = int (len_base ! c) - 3"
      unfolding c(1) by (rule tables_blen[OF tb c28])
    have vl: "lc - sint (base_length_'' s.[unat cw]) = int (l - len_base ! c)"
      unfolding bl lc using l(1) b3 by simp
    have e5: "len_extra ! c \<le> 5"
      using len_extra_le5[OF c(2)] .
    have v: "0 \<le> int (l - len_base ! c)" "int (l - len_base ! c) < 2 ^ nat (int (len_extra ! c))"
    proof -
      show "0 \<le> int (l - len_base ! c)"
        by simp
      have "int (l - len_base ! c) < int (2 ^ (len_extra ! c))"
        using l(2) by (simp only: of_nat_less_iff)
      then show "int (l - len_base ! c) < 2 ^ nat (int (len_extra ! c))"
        by simp
    qed
    have ln: "1 \<le> int (len_extra ! c)" "int (len_extra ! c) \<le> 15"
      using False e5 by simp_all
    note S = send_bits'_correct[OF bw m v ln]
    have g: "- INT_MAX - 1 \<le> int (l - len_base ! c)" "int (l - len_base ! c) \<le> INT_MAX"
      using l(2) e5 power_increasing[of "len_extra ! c" 5 "2::nat"] by (simp_all add: INT_MAX_def)
    show ?thesis
      unfolding lx_send_def
      apply runs_to_vcg
          using False g apply (simp_all add: vl)
      apply (rule runs_to_weaken[OF S])
      by simp
  qed
qed

lemma dcode_get_correct:
  fixes s :: lifted_globals and dw :: "32 word"
  assumes tb: "tables_ok s" and d: "1 \<le> d" "d \<le> 32768" "unat dw = d - 1"
  shows "dcode_get dw \<bullet> s \<lbrace>\<lambda>r t. r = Result (int (dist_code d)) \<and> t = s\<rbrace>"
proof -
  have T: "unat (if d - 1 < 256 then dist_code_'' s.[d - 1] else dist_code_'' s.[256 + (d - 1) div 128]) = dist_code d"
    by (rule tables_dist[OF tb d(1,2)])
  have lt: "dw < 0x100 \<longleftrightarrow> d - 1 < 256"
    using d(3) by (simp add: word_less_nat_alt)
  have sh: "unat (dw >> 7) = (d - 1) div 128"
    using d(3) by (simp add: shiftr_div_2n')
  have sl: "(d - 1) div 128 \<le> 255"
    using div_le_mono[of "d - 1" 32767 128] d by simp
  have idx: "unat (0x100 + (dw >> 7)) = 256 + (d - 1) div 128"
  proof -
    have "unat (0x100 + (dw >> 7)) = unat (0x100 :: 32 word) + unat (dw >> 7)"
      by (rule unat_add_lem[THEN iffD1]) (use sh sl in simp)
    then show ?thesis
      using sh by simp
  qed
  have g: "0x100 + (dw >> 7) < 0x200"
    unfolding word_less_nat_alt idx using sl by simp
  have r1: "d - 1 < 256 \<Longrightarrow> uint (dist_code_'' s.[unat dw]) = int (dist_code d)"
  proof -
    assume a: "d - 1 < 256"
    have u: "unat (dist_code_'' s.[unat dw]) = dist_code d"
      using T a d(3) by simp
    show ?thesis
      by (simp only: int_unat[symmetric] u)
  qed
  have r2: "\<not> d - 1 < 256 \<Longrightarrow> uint (dist_code_'' s.[unat (0x100 + (dw >> 7))]) = int (dist_code d)"
  proof -
    assume a: "\<not> d - 1 < 256"
    have u: "unat (dist_code_'' s.[unat (0x100 + (dw >> 7))]) = dist_code d"
      using T a unfolding idx by simp
    show ?thesis
      by (simp only: int_unat[symmetric] u)
  qed
  show ?thesis
    unfolding dcode_get_def
    apply runs_to_vcg
    using lt g r1 r2 by simp_all
qed

lemma dx_send_correct:
  fixes s :: lifted_globals and dw cw :: "32 word"
  assumes bw: "bw_ok B s" and m: "omem_ok s" and tb: "tables_ok s"
    and c: "unat cw = dc" "dc < 30" and l: "dist_base ! dc \<le> d" "d - dist_base ! dc < 2 ^ (dist_extra ! dc)"
    and d: "1 \<le> d" "d \<le> 32768" "unat dw = d - 1"
  shows "dx_send dw cw (int (dist_extra ! dc)) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ lsb_bits (dist_extra ! dc) (d - dist_base ! dc)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  show ?thesis
  proof (cases "dist_extra ! dc = 0")
    case True
    show ?thesis
      unfolding dx_send_def True
      apply runs_to_vcg
      using bw m by (simp_all add: lsb_bits_def)
  next
    case False
    have b1: "1 \<le> dist_base ! dc"
      using dist_base_ge1[OF c(2)] .
    have bd: "sint (base_dist_'' s.[unat cw]) = int (dist_base ! dc) - 1"
      unfolding c(1) by (rule tables_bdist[OF tb c(2)])
    have ub: "unat (SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat cw])) = dist_base ! dc - 1"
      using unat_scast_nonneg[of "base_dist_'' s.[unat cw]"] bd b1 by simp
    have le: "SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat cw]) \<le> dw"
      unfolding word_le_nat_alt ub d(3) using l(1) by simp
    have ud: "unat (dw - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat cw])) = d - dist_base ! dc"
      using unat_sub[OF le] ub d(3) l(1) b1 by simp
    have e13: "dist_extra ! dc \<le> 13"
      using dist_extra_le13[OF c(2)] .
    have small: "d - dist_base ! dc < 2 ^ 31"
      using l(2) power_increasing[of "dist_extra ! dc" 31 "2::nat"] e13 by simp
    have vl: "sint (dw - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat cw])) = int (d - dist_base ! dc)"
      using sint_small32[of "dw - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat cw])"] ud small by simp
    have v: "0 \<le> int (d - dist_base ! dc)" "int (d - dist_base ! dc) < 2 ^ nat (int (dist_extra ! dc))"
    proof -
      show "0 \<le> int (d - dist_base ! dc)"
        by simp
      have "int (d - dist_base ! dc) < int (2 ^ (dist_extra ! dc))"
        using l(2) by (simp only: of_nat_less_iff)
      then show "int (d - dist_base ! dc) < 2 ^ nat (int (dist_extra ! dc))"
        by simp
    qed
    have ln: "1 \<le> int (dist_extra ! dc)" "int (dist_extra ! dc) \<le> 15"
      using False e13 by simp_all
    note S = send_bits'_correct[OF bw m v ln]
    show ?thesis
      unfolding dx_send_def
      apply runs_to_vcg
        using False apply (simp_all add: vl)
      apply (rule runs_to_weaken[OF S])
      by simp
  qed
qed

lemma match_step:
  fixes s :: lifted_globals and ltree dtree lc :: int and rv :: "32 word" and dp :: "lifted_globals \<Rightarrow> 16 word ptr"
  assumes bw: "bw_ok B s" and m: "omem_ok s" and tb: "tables_ok s"
    and tl: "tree_ok lt ltree s" and td: "tree_ok dt dtree s"
    and l: "3 \<le> l" "l \<le> 258" "lc = int (l - 3)"
    and d: "1 \<le> d" "d \<le> 32768" "IS_VALID(16 word) s (dp s)" "unat (heap_w16 s (dp s)) = d - 1"
    and dp: "\<And>t. bframe s t \<Longrightarrow> dp t = dp s"
    and cv: "257 + len_code l < length lt" "lt ! (257 + len_code l) \<noteq> 0"
      "dist_code d < length dt" "dt ! dist_code d \<noteq> 0"
    and et: "etabs_ok s"
  shows "(do {
      guard (\<lambda>s. lc < 256);
      guard (\<lambda>s. 0 \<le> lc);
      code \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (length_code_'' s.[nat lc]));
      guard (\<lambda>s. word_of_int ltree + (0x101 + code) < 0x3DF);
      value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + (0x101 + code))])));
      length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + (0x101 + code))])));
      ret \<leftarrow> send_bits' value length;
      guard (\<lambda>s. code < 0x1D);
      guard (\<lambda>s. \<forall>a\<in>set (array_addrs ELP 29). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
      guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat code) CHR ''1''])));
      extra \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat code) CHR ''1'']))));
      ret \<leftarrow> unless (extra = 0) (do {
          guard (\<lambda>s. - INT_MAX - 1 \<le> lc - sint (base_length_'' s.[unat code]));
          guard (\<lambda>s. lc - sint (base_length_'' s.[unat code]) \<le> INT_MAX);
          lc \<leftarrow> gets (\<lambda>s. lc - sint (base_length_'' s.[unat code]));
          send_bits' lc extra
        });
      guard (\<lambda>s. IS_VALID(16 word) s (dp s));
      dist \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (heap_w16 s (dp s)));
      ret \<leftarrow> condition (\<lambda>s. dist < 0x100)
          (gets (\<lambda>s. uint (dist_code_'' s.[unat dist])))
          (do {
             guard (\<lambda>_. 0x100 + (dist >> 7) < 0x200);
             gets (\<lambda>s. uint (dist_code_'' s.[unat (0x100 + (dist >> 7))]))
           });
      code \<leftarrow> return (word_of_int ret :: 32 word);
      guard (\<lambda>_. word_of_int dtree + code < 0x3DF);
      value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int dtree + code)])));
      length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int dtree + code)])));
      ret \<leftarrow> send_bits' value length;
      guard (\<lambda>_. code < 0x1E);
      guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
      guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat code) CHR ''1''])));
      extra \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat code) CHR ''1'']))));
      ret \<leftarrow> unless (extra = 0) (do {
          dist \<leftarrow> gets (\<lambda>s. dist - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat code]));
          send_bits' (sint dist) extra
        });
      return rv
    }) \<bullet> s \<lbrace>\<lambda>r t. r = Result rv \<and> bw_ok (B @ enc_token lt dt (Copy l d)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  define c where "c = len_code l"
  have cp: "c < 29" "len_base ! c \<le> l" "l - len_base ! c < 2 ^ (len_extra ! c)"
    using len_code_props[OF l(1,2)] unfolding c_def by simp_all
  define dc where "dc = dist_code d"
  have dcp: "dc < 30" "dist_base ! dc \<le> d" "d - dist_base ! dc < 2 ^ (dist_extra ! dc)"
    using dist_code_props[OF d(1,2)] unfolding dc_def by simp_all
  have lcn: "nat lc = l - 3" "lc < 256" "0 \<le> lc"
    using l by simp_all
  have lcv: "unat (length_code_'' s.[nat lc]) = c"
    unfolding lcn(1) c_def by (rule tables_len[OF tb l(1,2)])
  define cw where "cw = UCAST(8 \<rightarrow> 32) (length_code_'' s.[nat lc])"
  have ucw: "unat cw = c"
    unfolding cw_def unat_ucast_8_32 lcv ..
  note TL = tree_ok_sym[OF tl cv(1,2), folded c_def]
  note TD = tree_ok_sym[OF td cv(3,4), folded dc_def]
  have idx1: "unat (word_of_int ltree + (0x101 + cw)) = nat ltree + (257 + c)"
  proof -
    have u: "unat (0x101 + cw) = 257 + c"
    proof -
      have "unat (0x101 + cw) = unat (0x101 :: 32 word) + unat cw"
        by (rule unat_add_lem[THEN iffD1]) (use ucw cp in simp)
      then show ?thesis
        using ucw by simp
    qed
    show ?thesis
      using unat_word_add_small[of ltree "0x101 + cw"] TL(1,2) cv(1) u unfolding c_def by simp
  qed
  have g1: "word_of_int ltree + (0x101 + cw) < 0x3DF"
    unfolding word_less_nat_alt idx1 using TL(2) cv(1) unfolding c_def by simp
  have g2: "cw < 0x1D"
    unfolding word_less_nat_alt ucw using cp by simp
  note S1 = send_code_bits[OF bw m TL(6) TL(5) TL(3) TL(4)]
  show ?thesis
    unfolding lx_send_def[symmetric] dx_send_def[symmetric] dcode_get_def[symmetric]
    apply runs_to_vcg
       using lcn(2,3) g1 apply (simp_all add: cw_def[symmetric] idx1)
    apply (rule runs_to_weaken[OF S1])
    apply clarsimp
    subgoal premises p1 for t1
    proof -
      have f1: "bframe s t1"
        using p1 by simp
      have tb1: "tables_ok t1"
        using tables_ok_bframe[OF f1] tb by simp
      have et1: "etabs_ok t1"
        using etabs_ok_bframe[OF f1] et by simp
      have x1: "\<forall>a\<in>set (array_addrs ELP 29). IS_VALID(32 word) t1 (PTR_COERCE(32 signed word \<rightarrow> 32 word) a)"
          "IS_VALID(32 word) t1 (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat cw) CHR ''1'']))" "sint (heap_w32 t1 (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat cw) CHR ''1'']))) = int (len_extra ! c)"
        unfolding ucw using xl_ball[OF et1] xl(1)[OF et1 cp(1)] xl_sint[OF et1 cp(1)] by simp_all
      have bw1: "bw_ok (B @ code_bits lt (257 + c)) t1" and m1: "omem_ok t1"
        using p1 by simp_all
      note L = lx_send_correct[OF bw1 m1 tb1 ucw cp(1) cp(2,3) l(3)]
      show ?thesis
        apply runs_to_vcg
           using g2 x1 apply simp_all
        apply (rule runs_to_weaken[OF L])
        apply clarsimp
        subgoal premises p2 for t2
        proof -
          have f2: "bframe s t2"
            using bframe_trans[OF f1] p2 by simp
          have tb2: "tables_ok t2"
            using tables_ok_bframe[OF f2] tb by simp
          note sel = bframe_sel[OF f2]
          have dpe: "dp t2 = dp s"
            using dp[OF f2] .
          have v2: "IS_VALID(16 word) t2 (dp t2)"
            unfolding dpe sel(11) using d(3) .
          define dw where "dw = UCAST(16 \<rightarrow> 32) (heap_w16 t2 (dp t2))"
          have udw: "unat dw = d - 1"
            unfolding dw_def unat_ucast_16_32' dpe sel(10) using d(4) .
          note DC = dcode_get_correct[OF tb2 d(1,2) udw]
          have bw2: "bw_ok (B @ code_bits lt (257 + c) @ lsb_bits (len_extra ! c) (l - len_base ! c)) t2"
            and m2: "omem_ok t2"
            using p2 by simp_all
          have ucw2: "unat (of_nat dc :: 32 word) = dc"
            using dcp(1) by (simp add: unat_of_nat)
          have idx2: "unat (word_of_int dtree + (of_nat dc :: 32 word)) = nat dtree + dc"
            using unat_word_add_small[of dtree "of_nat dc"] TD(1,2) cv(3) ucw2 unfolding dc_def by simp
          have g3: "word_of_int dtree + (of_nat dc :: 32 word) < 0x3DF" "(of_nat dc :: 32 word) < 0x1E"
            unfolding word_less_nat_alt idx2 ucw2 using TD(2) cv(3) dcp(1) unfolding dc_def by simp_all
          have trs: "trees_'' t2 = trees_'' s"
            using sel(1) .
          note S3 = send_code_bits[OF bw2 m2 TD(6)[folded trs] TD(5)[folded trs] TD(3) TD(4)]
          show ?thesis
            apply runs_to_vcg
             using v2 apply simp
            apply (rule runs_to_weaken[OF DC[unfolded dw_def]])
            apply clarsimp
            apply runs_to_vcg
             using g3 apply (simp_all add: dc_def[symmetric] idx2)
            apply (rule runs_to_weaken[OF S3])
            apply clarsimp
            subgoal premises p3 for t3
            proof -
              have bw3: "bw_ok (B @ code_bits lt (257 + c) @ lsb_bits (len_extra ! c) (l - len_base ! c) @
                  code_bits dt dc) t3" and f3: "bframe t2 t3" and m3: "omem_ok t3"
                using p3 by simp_all
              have f3s: "bframe s t3"
                using bframe_trans[OF f2 f3] .
              have tb3: "tables_ok t3"
                using tables_ok_bframe[OF f3s] tb by simp
              have et3: "etabs_ok t3"
                using etabs_ok_bframe[OF f3s] et by simp
              have x3: "\<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) t3 (PTR_COERCE(32 signed word \<rightarrow> 32 word) a)"
                  "IS_VALID(32 word) t3 (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat (of_nat dc :: 32 word)) CHR ''1'']))" "sint (heap_w32 t3 (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat (of_nat dc :: 32 word)) CHR ''1'']))) = int (dist_extra ! dc)"
                unfolding ucw2 using xd_ball[OF et3] xd(1)[OF et3 dcp(1)] xd_sint[OF et3 dcp(1)] by simp_all
              have udw': "unat (UCAST(16 \<rightarrow> 32) (heap_w16 t2 (dp t2))) = d - 1"
                using udw unfolding dw_def .
              note DX = dx_send_correct[OF bw3 m3 tb3 ucw2 dcp(1) dcp(2,3) d(1,2) udw']
              show ?thesis
                apply runs_to_vcg
                  using x3 apply simp_all
                apply (rule runs_to_weaken[OF DX])
                apply clarsimp
                subgoal premises p4 for t4
                proof -
                  have f4: "bframe s t4"
                    using bframe_trans[OF f3s] p4 by simp
                  show ?thesis
                    using p4 f4 by (simp add: enc_token_def c_def dc_def)
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed


subsection \<open>The token loop\<close>

text \<open>Requirements on the state for \<open>compress_block\<close>.\<close>

definition cb_pre :: "nat list \<Rightarrow> nat list \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "cb_pre lt dt ltree dtree s \<longleftrightarrow> tables_ok s \<and> etabs_ok s \<and> tree_ok lt ltree s \<and> tree_ok dt dtree s \<and>
     257 \<le> length lt \<and> lt ! 256 \<noteq> 0 \<and> ltree < 735 \<and> unat (last_lit_'' s) \<le> 32768 \<and>
     (\<forall>k < unat (last_lit_'' s). IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)) \<and>
     (\<forall>k < unat (last_lit_'' s). fbit s k \<longrightarrow> IS_VALID(16 word) s (d_buf_'' s +\<^sub>p int (mc s k)) \<and>
        unat (heap_w16 s (d_buf_'' s +\<^sub>p int (mc s k))) < 32768) \<and>
     (\<forall>k < unat (last_lit_'' s). codes_cover lt dt (tok s k))"

definition flag_get :: "32 word \<Rightarrow> 8 word \<Rightarrow> 32 word \<Rightarrow> (8 word \<times> 32 word, lifted_globals) res_monad" where
  "flag_get lx flag fx = condition (\<lambda>s. lx && 7 = 0)
     (do {
        guard (\<lambda>_. fx < 0x1000);
        flag \<leftarrow> gets (\<lambda>s. flag_buf_'' s.[unat fx]);
        return (flag, fx + 1)
      })
     (return (flag, fx))"

lemma unat_and_mask_mod': "unat (w AND mask n) = unat (w :: 'a::len word) mod 2 ^ n"
proof -
  have "w AND mask n = take_bit n w"
    by (simp add: take_bit_eq_mask)
  then have "unat (w AND mask n) = take_bit n (unat w)"
    by (simp add: unsigned_take_bit_eq)
  then show ?thesis
    by (simp add: take_bit_eq_mod)
qed

lemma unat_and7: "unat (w && 7 :: 32 word) = unat w mod 8"
proof -
  have m: "(7 :: 32 word) = mask 3"
    by (simp add: mask_def)
  show ?thesis
    unfolding m using unat_and_mask_mod'[of w 3] by simp
qed

lemma flag_get_correct:
  fixes s :: lifted_globals and lx fx :: "32 word" and flag :: "8 word"
  assumes k: "unat lx = k" "k < 32768" and fx: "unat fx = (k + 7) div 8"
    and fl: "k mod 8 \<noteq> 0 \<longrightarrow> unat flag = unat (flag_buf_'' s.[k div 8]) div 2 ^ (k mod 8)"
  shows "flag_get lx flag fx \<bullet> s \<lbrace>\<lambda>r t. t = s \<and> (\<exists>f x. r = Result (f, x) \<and>
      unat f = unat (flag_buf_'' s.[k div 8]) div 2 ^ (k mod 8) \<and> unat x = k div 8 + 1)\<rbrace>"
proof -
  have c: "lx && 7 = 0 \<longleftrightarrow> k mod 8 = 0"
  proof -
    have "lx && 7 = 0 \<longleftrightarrow> unat (lx && 7) = 0"
      by (metis unat_0 word_unat.Rep_inject)
    then show ?thesis
      unfolding unat_and7 k(1) .
  qed
  show ?thesis
  proof (cases "k mod 8 = 0")
    case True
    have fxk: "unat fx = k div 8"
    proof -
      have "(k + 7) div 8 = k div 8"
        by (rule div_nat_eqI) (use True mult_div_mod_eq[of 8 k] in \<open>simp only: mult_Suc_right; linarith\<close>)+
      then show ?thesis
        using fx by simp
    qed
    have g: "fx < 0x1000"
      unfolding word_less_nat_alt fxk using k(2) by simp
    have inc: "unat (fx + 1) = k div 8 + 1"
    proof -
      have "unat (fx + 1) = unat fx + unat (1 :: 32 word)"
        by (rule unat_add_lem[THEN iffD1]) (use fxk k(2) in simp)
      then show ?thesis
        using fxk by simp
    qed
    show ?thesis
      unfolding flag_get_def
      apply runs_to_vcg
      using c True g inc fxk by simp_all
  next
    case False
    have fxk: "unat fx = k div 8 + 1"
    proof -
      have "(k + 7) div 8 = k div 8 + 1"
        by (rule div_nat_eqI)
          (use False mult_div_mod_eq[of 8 k] mod_less_divisor[of 8 k] in
            \<open>simp only: mult_Suc_right distrib_left mult_1_right; linarith\<close>)+
      then show ?thesis
        using fx by simp
    qed
    show ?thesis
      unfolding flag_get_def
      apply runs_to_vcg
      using c False fxk fl by simp_all
  qed
qed

lemma flag_shift:
  fixes f :: "8 word"
  shows "unat (SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) f >> 1)) = unat f div 2"
proof -
  have "SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) f >> 1) = f >> 1"
    by (rule word_eqI) (auto simp: bit_simps word_size)
  then show ?thesis
    by (simp add: shiftr_div_2n')
qed

lemma flag_shift': "unat (SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) f >> Suc 0)) = unat f div 2"
  using flag_shift[of f] by simp

lemma flag_bit0: "uint (f :: 8 word) AND 1 = 0 \<longleftrightarrow> even (unat f)"
proof -
  have a: "uint f AND 1 = uint f mod 2"
    by (simp add: and_one_eq)
  have b: "uint f = int (unat f)"
    by (simp only: int_unat)
  show ?thesis
    unfolding a unfolding b by presburger
qed

lemma fbit_flag:
  assumes "unat f = unat (flag_buf_'' s.[k div 8]) div 2 ^ (k mod 8)"
  shows "odd (unat f) \<longleftrightarrow> fbit s k"
  unfolding fbit_def assms by (simp add: bit_iff_odd[symmetric])

lemma buf_toks_Suc: "buf_toks s (Suc k) = buf_toks s k @ [tok s k]"
  by (simp add: buf_toks_def)


definition lit_blk :: "int \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "lit_blk ltree lc rv = do {
      x \<leftarrow> guard (\<lambda>_. ltree + lc < 991);
      guard (\<lambda>_. 0 \<le> ltree + lc);
      value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + word_of_int lc :: 32 signed word)])));
      length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + word_of_int lc :: 32 signed word)])));
      ret \<leftarrow> send_bits' value length;
      return rv
    }"

definition match_blk :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (lifted_globals \<Rightarrow> 16 word ptr) \<Rightarrow> 32 word \<Rightarrow>
    (32 word, lifted_globals) res_monad" where
  "match_blk ltree dtree lc dp rv = do {
      guard (\<lambda>s. lc < 256);
      guard (\<lambda>s. 0 \<le> lc);
      code \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (length_code_'' s.[nat lc]));
      guard (\<lambda>s. word_of_int ltree + (0x101 + code) < 0x3DF);
      value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + (0x101 + code))])));
      length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + (0x101 + code))])));
      ret \<leftarrow> send_bits' value length;
      guard (\<lambda>s. code < 0x1D);
      guard (\<lambda>s. \<forall>a\<in>set (array_addrs ELP 29). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
      guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat code) CHR ''1''])));
      extra \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat code) CHR ''1'']))));
      ret \<leftarrow> unless (extra = 0) (do {
          guard (\<lambda>s. - INT_MAX - 1 \<le> lc - sint (base_length_'' s.[unat code]));
          guard (\<lambda>s. lc - sint (base_length_'' s.[unat code]) \<le> INT_MAX);
          lc \<leftarrow> gets (\<lambda>s. lc - sint (base_length_'' s.[unat code]));
          send_bits' lc extra
        });
      guard (\<lambda>s. IS_VALID(16 word) s (dp s));
      dist \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (heap_w16 s (dp s)));
      ret \<leftarrow> condition (\<lambda>s. dist < 0x100)
          (gets (\<lambda>s. uint (dist_code_'' s.[unat dist])))
          (do {
             guard (\<lambda>_. 0x100 + (dist >> 7) < 0x200);
             gets (\<lambda>s. uint (dist_code_'' s.[unat (0x100 + (dist >> 7))]))
           });
      code \<leftarrow> return (word_of_int ret :: 32 word);
      guard (\<lambda>_. word_of_int dtree + code < 0x3DF);
      value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int dtree + code)])));
      length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int dtree + code)])));
      ret \<leftarrow> send_bits' value length;
      guard (\<lambda>_. code < 0x1E);
      guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
      guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat code) CHR ''1''])));
      extra \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat code) CHR ''1'']))));
      ret \<leftarrow> unless (extra = 0) (do {
          dist \<leftarrow> gets (\<lambda>s. dist - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat code]));
          send_bits' (sint dist) extra
        });
      return rv
    }"

lemmas lit_step' = lit_step[folded lit_blk_def]
lemmas match_step' = match_step[folded match_blk_def]

lemma loop_mod8:
  assumes "Suc k mod 8 \<noteq> 0"
  shows "Suc k div 8 = k div 8" "Suc k mod 8 = Suc (k mod 8)"
proof -
  have m: "8 * (k div 8) + k mod 8 = k" "k mod 8 < 8"
    using mult_div_mod_eq[of 8 k] by simp_all
  have k7: "k mod 8 < 7"
  proof (rule ccontr)
    assume "\<not> k mod 8 < 7"
    then have "k mod 8 = 7"
      using m(2) by simp
    then have e: "Suc k = 8 * (k div 8 + 1)"
      using m(1) by simp
    have "Suc k mod 8 = 0"
      by (subst e) (rule mod_mult_self1_is_0)
    then show False
      using assms by simp
  qed
  show "Suc k div 8 = k div 8"
    by (rule div_nat_eqI) (use m k7 in \<open>simp only: mult_Suc_right; linarith\<close>)+
  then show "Suc k mod 8 = Suc (k mod 8)"
    using m(1) mult_div_mod_eq[of 8 "Suc k"] by linarith
qed


lemma cb_loop:
  fixes s t0 :: lifted_globals and ltree dtree :: int and dx0 fx0 :: "32 word" and flag0 :: "8 word"
  assumes pre: "cb_pre lt dt ltree dtree s" and n1: "1 \<le> unat (last_lit_'' s)"
    and st: "bw_ok (B @ concat (map (enc_token lt dt) (buf_toks s 1))) t0" "bframe s t0" "omem_ok t0"
    and iv: "unat dx0 = mc s 1" "unat fx0 = 1" "unat flag0 = unat (flag_buf_'' s.[0]) div 2"
  shows "(whileLoop (\<lambda>(dx, flag, fx, lx) s. lx < last_lit_'' s)
      (\<lambda>(dx, flag, fx, lx). do {
          (flag, fx) \<leftarrow> condition (\<lambda>s. lx && 7 = 0)
            (do {
               guard (\<lambda>_. fx < 0x1000);
               flag \<leftarrow> gets (\<lambda>s. flag_buf_'' s.[unat fx]);
               return (flag, fx + 1)
             })
            (return (flag, fx));
          guard (\<lambda>s. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint lx));
          lc \<leftarrow> gets (\<lambda>s. uint (heap_w8 s (inbuf_'' s +\<^sub>p uint lx)));
          dx \<leftarrow> condition (\<lambda>s. uint flag AND 1 = 0)
            (do {
            x \<leftarrow> guard (\<lambda>_. ltree + lc < 991);
            guard (\<lambda>_. 0 \<le> ltree + lc);
            value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + word_of_int lc :: 32 signed word)])));
            length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + word_of_int lc :: 32 signed word)])));
            ret \<leftarrow> send_bits' value length;
            return dx
          })
            (do {
            guard (\<lambda>s. lc < 256);
            guard (\<lambda>s. 0 \<le> lc);
            code \<leftarrow> gets (\<lambda>s. UCAST(8 \<rightarrow> 32) (length_code_'' s.[nat lc]));
            guard (\<lambda>s. word_of_int ltree + (0x101 + code) < 0x3DF);
            value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + (0x101 + code))])));
            length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + (0x101 + code))])));
            ret \<leftarrow> send_bits' value length;
            guard (\<lambda>s. code < 0x1D);
            guard (\<lambda>s. \<forall>a\<in>set (array_addrs ELP 29). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
            guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat code) CHR ''1''])));
            extra \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (unat code) CHR ''1'']))));
            ret \<leftarrow> unless (extra = 0) (do {
                guard (\<lambda>s. - INT_MAX - 1 \<le> lc - sint (base_length_'' s.[unat code]));
                guard (\<lambda>s. lc - sint (base_length_'' s.[unat code]) \<le> INT_MAX);
                lc \<leftarrow> gets (\<lambda>s. lc - sint (base_length_'' s.[unat code]));
                send_bits' lc extra
              });
            guard (\<lambda>s. IS_VALID(16 word) s (d_buf_'' s +\<^sub>p uint dx));
            dist \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (heap_w16 s (d_buf_'' s +\<^sub>p uint dx)));
            ret \<leftarrow> condition (\<lambda>s. dist < 0x100)
                (gets (\<lambda>s. uint (dist_code_'' s.[unat dist])))
                (do {
                   guard (\<lambda>_. 0x100 + (dist >> 7) < 0x200);
                   gets (\<lambda>s. uint (dist_code_'' s.[unat (0x100 + (dist >> 7))]))
                 });
            code \<leftarrow> return (word_of_int ret :: 32 word);
            guard (\<lambda>_. word_of_int dtree + code < 0x3DF);
            value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int dtree + code)])));
            length \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int dtree + code)])));
            ret \<leftarrow> send_bits' value length;
            guard (\<lambda>_. code < 0x1E);
            guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
            guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat code) CHR ''1''])));
            extra \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (unat code) CHR ''1'']))));
            ret \<leftarrow> unless (extra = 0) (do {
                dist \<leftarrow> gets (\<lambda>s. dist - SCAST(32 signed \<rightarrow> 32) (base_dist_'' s.[unat code]));
                send_bits' (sint dist) extra
              });
            return (dx + 1)
          });
          return (dx, SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) flag >> 1), fx, lx + 1)
        }) (dx0, flag0, fx0, 1) :: (32 word \<times> 8 word \<times> 32 word \<times> 32 word, lifted_globals) res_monad) \<bullet> t0
    \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> bw_ok (B @ concat (map (enc_token lt dt) (buf_toks s (unat (last_lit_'' s))))) t \<and>
      bframe s t \<and> omem_ok t\<rbrace>"
proof -
  define n where "n = unat (last_lit_'' s)"
  define E where "E = (\<lambda>k. B @ concat (map (enc_token lt dt) (buf_toks s k)))"
  have tb: "tables_ok s" and et: "etabs_ok s" and tl: "tree_ok lt ltree s" and td: "tree_ok dt dtree s" and lt257: "257 \<le> length lt"
    and n32: "n \<le> 32768"
    and mem8: "\<forall>k < n. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)"
    and mem16: "\<forall>k < n. fbit s k \<longrightarrow> IS_VALID(16 word) s (d_buf_'' s +\<^sub>p int (mc s k)) \<and>
        unat (heap_w16 s (d_buf_'' s +\<^sub>p int (mc s k))) < 32768"
    and cov: "\<forall>k < n. codes_cover lt dt (tok s k)"
    using pre unfolding cb_pre_def n_def by blast+
  define I where "I = (\<lambda>(dx :: 32 word, flag :: 8 word, fx :: 32 word, lx :: 32 word) (t :: lifted_globals).
     1 \<le> unat lx \<and> unat lx \<le> n \<and> unat dx = mc s (unat lx) \<and> unat fx = (unat lx + 7) div 8 \<and>
     (unat lx mod 8 \<noteq> 0 \<longrightarrow> unat flag = unat (flag_buf_'' s.[unat lx div 8]) div 2 ^ (unat lx mod 8)) \<and>
     bw_ok (E (unat lx)) t \<and> bframe s t \<and> omem_ok t)"
  show ?thesis
    unfolding flag_get_def[symmetric] lit_blk_def[symmetric] match_blk_def[symmetric]
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>((dx :: 32 word, flag :: 8 word, fx :: 32 word, lx :: 32 word), t :: lifted_globals). n - unat lx)"])
    subgoal by simp
    subgoal
      unfolding I_def prod.case E_def using st iv n1 unfolding n_def by simp
    subgoal premises p for v t
    proof -
      obtain dx flag fx lx where v: "v = (dx, flag, fx, lx)"
        using prod_cases4 by blast
      have q: "1 \<le> unat lx" "unat lx \<le> n" "bw_ok (E (unat lx)) t" "bframe s t" "omem_ok t"
        using p(2) unfolding v I_def prod.case by blast+
      have ll: "last_lit_'' t = last_lit_'' s"
        using bframe_sel(7)[OF q(4)] .
      have kn: "unat lx = n"
        using p(1) q(2) unfolding v prod.case ll n_def by (simp add: word_less_nat_alt)
      show ?thesis
        using q(3-5) unfolding v kn E_def n_def by simp
    qed
    subgoal premises p for v t
    proof -
      obtain dx flag fx lx where v: "v = (dx, flag, fx, lx)"
        using prod_cases4 by blast
      define k where "k = unat lx"
      have q: "1 \<le> k" "k \<le> n" "unat dx = mc s k" "unat fx = (k + 7) div 8"
          "k mod 8 \<noteq> 0 \<longrightarrow> unat flag = unat (flag_buf_'' s.[k div 8]) div 2 ^ (k mod 8)"
          "bw_ok (E k) t" "bframe s t" "omem_ok t"
        using p(2) unfolding v I_def prod.case k_def by blast+
      note sel = bframe_sel[OF q(7)]
      have kn: "k < n"
        using p(1) unfolding v prod.case sel(7) n_def k_def by (simp add: word_less_nat_alt)
      have fl: "k mod 8 \<noteq> 0 \<longrightarrow> unat flag = unat (flag_buf_'' t.[k div 8]) div 2 ^ (k mod 8)"
        using q(5) unfolding sel(6) .
      note FG = flag_get_correct[OF k_def[symmetric] _ q(4) fl]
      have k32: "k < 32768"
        using kn n32 by simp
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF FG[OF k32]])
        apply clarsimp
        subgoal premises r for f x
        proof -
          have rf: "unat f = unat (flag_buf_'' s.[k div 8]) div 2 ^ (k mod 8)"
            using r(1) unfolding sel(6) .
          have fb: "odd (unat f) \<longleftrightarrow> fbit s k"
            by (rule fbit_flag[OF rf])
          have c0: "uint f AND 1 = 0 \<longleftrightarrow> \<not> fbit s k"
            using flag_bit0[of f] fb by blast
          have mk: "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int k)" "\<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k)"
              "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)"
            using mem8 kn by blast+
          have ul: "uint lx = int k"
            unfolding k_def by (simp only: int_unat)
          have be: "berase t = berase s"
            using q(7) unfolding bframe_def by blast
          have vb: "IS_VALID(8 word) t (inbuf_'' t +\<^sub>p uint lx)"
            unfolding sel(8) ul berase_sel(4)[OF be] using mk(1) .
          define b where "b = heap_w8 s (inbuf_'' s +\<^sub>p int k)"
          have hb: "heap_w8 t (inbuf_'' t +\<^sub>p uint lx) = b"
            unfolding sel(8) ul b_def using q(7) mk(2,3) unfolding bframe_def by blast
          have c1: "uint f AND 1 = 1 \<longleftrightarrow> fbit s k"
          proof -
            have a: "uint f AND 1 = uint f mod 2"
              by (simp add: and_one_eq)
            have u: "uint f = int (unat f)"
              by (simp only: int_unat)
            have "uint f AND 1 = 1 \<longleftrightarrow> odd (unat f)"
              unfolding a unfolding u by presburger
            then show ?thesis
              using fb by simp
          qed
          have tlt: "tree_ok lt ltree t"
            using tree_ok_bframe[OF q(7)] tl by simp
          have tdt: "tree_ok dt dtree t"
            using tree_ok_bframe[OF q(7)] td by simp
          have tbt: "tables_ok t"
            using tables_ok_bframe[OF q(7)] tb by simp
          have ett: "etabs_ok t"
            using etabs_ok_bframe[OF q(7)] et by simp
          have lx1: "unat (lx + 1) = k + 1"
          proof -
            have "unat (lx + 1) = unat lx + unat (1 :: 32 word)"
              by (rule unat_add_lem[THEN iffD1]) (use kn n32 in \<open>simp add: k_def\<close>)
            then show ?thesis
              by (simp add: k_def)
          qed
          have fx': "unat x = (k + 1 + 7) div 8"
            using r(2) by simp
          have fl': "(k + 1) mod 8 \<noteq> 0 \<longrightarrow>
              unat (SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) f >> Suc 0)) =
              unat (flag_buf_'' s.[(k + 1) div 8]) div 2 ^ ((k + 1) mod 8)"
          proof
            assume a: "(k + 1) mod 8 \<noteq> 0"
            have m: "Suc k div 8 = k div 8" "Suc k mod 8 = Suc (k mod 8)"
              using loop_mod8 a by simp_all
            show "unat (SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) f >> Suc 0)) =
                unat (flag_buf_'' s.[(k + 1) div 8]) div 2 ^ ((k + 1) mod 8)"
            proof -
              have "unat (flag_buf_'' s.[k div 8]) div 2 ^ (k mod 8) div 2 =
                  unat (flag_buf_'' s.[k div 8]) div 2 ^ Suc (k mod 8)"
                by (metis div_mult2_eq power_Suc2)
              then show ?thesis
                unfolding flag_shift' rf using m by simp
            qed
          qed
          have meas: "n - (k + 1) < n - k"
            using kn by simp
          have Ik: "I (dx', SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) f >> Suc 0), x, lx + 1) t'"
            if "unat dx' = mc s (k + 1)" "bw_ok (E (k + 1)) t'" "bframe t t'" "omem_ok t'" for dx' t'
          proof -
            have "bframe s t'"
              using bframe_trans[OF q(7) that(3)] .
            then show ?thesis
              unfolding I_def prod.case lx1 using that(1,2,4) q(1) kn fx' fl' by simp
          qed
          show ?thesis
            apply runs_to_vcg
              using vb apply simp
            unfolding hb
            subgoal premises pl
            proof -
              have nf: "\<not> fbit s k"
                using pl c0 by simp
              have tk: "tok s k = Lit b"
                unfolding tok_def b_def using nf by simp
              have cl: "lt ! unat b \<noteq> 0"
                using cov[rule_format, OF kn] unfolding tk codes_cover_def by simp
              have lb: "0 \<le> uint b" "nat (uint b) < length lt" "lt ! nat (uint b) \<noteq> 0"
                using unat_lt2p[of b] lt257 cl by simp_all
              note L = lit_step'[OF q(6) q(8) tlt lb]
              show ?thesis
                apply (rule runs_to_weaken[OF L])
                apply clarsimp
                subgoal premises pt for t'
                proof -
                  have "unat dx = mc s (k + 1)"
                    using q(3) nf by (simp add: mc_Suc)
                  moreover have "bw_ok (E (k + 1)) t'"
                    using pt unfolding E_def by (simp add: buf_toks_Suc tk enc_token_def)
                  ultimately show ?thesis
                    using Ik pt meas lx1 by (simp add: k_def[symmetric])
                qed
                done
            qed
            subgoal premises pm
            proof -
              have mf: "fbit s k"
                using pm c1 by simp
              define w where "w = heap_w16 s (d_buf_'' s +\<^sub>p int (mc s k))"
              have m16: "IS_VALID(16 word) s (d_buf_'' s +\<^sub>p int (mc s k))" "unat w < 32768"
                using mem16 kn mf unfolding w_def by blast+
              have tk: "tok s k = Copy (unat b + 3) (unat w + 1)"
                unfolding tok_def b_def w_def using mf by simp
              have cv: "257 + len_code (unat b + 3) < length lt" "lt ! (257 + len_code (unat b + 3)) \<noteq> 0"
                  "dist_code (unat w + 1) < length dt" "dt ! dist_code (unat w + 1) \<noteq> 0"
                using cov[rule_format, OF kn] unfolding tk codes_cover_def by simp_all
              have udx: "uint dx = int (mc s k)"
                by (simp only: int_unat[symmetric] q(3))
              have l: "3 \<le> unat b + 3" "unat b + 3 \<le> 258" "uint b = int (unat b + 3 - 3)"
                using unat_lt2p[of b] by simp_all
              have d: "1 \<le> unat w + 1" "unat w + 1 \<le> 32768"
                  "IS_VALID(16 word) t (d_buf_'' t +\<^sub>p uint dx)"
                  "unat (heap_w16 t (d_buf_'' t +\<^sub>p uint dx)) = unat w + 1 - 1"
                using m16 unfolding sel(9) sel(10) sel(11) udx w_def by simp_all
              have dpi: "\<And>t'. bframe t t' \<Longrightarrow> d_buf_'' t' +\<^sub>p uint dx = d_buf_'' t +\<^sub>p uint dx"
                using bframe_sel(9) by simp
              note M = match_step'[where dp = "\<lambda>s. d_buf_'' s +\<^sub>p uint dx",
                  OF q(6) q(8) tbt tlt tdt l d dpi cv ett]
              have dx1: "unat (dx + 1) = mc s (k + 1)"
              proof -
                have "mc s k \<le> k"
                  unfolding mc_def using length_filter_le[of "fbit s" "[0..<k]"] by simp
                then have "unat (dx + 1) = unat dx + unat (1 :: 32 word)"
                  by (intro unat_add_lem[THEN iffD1]) (use q(3) kn n32 in simp)
                then show ?thesis
                  using q(3) mf by (simp add: mc_Suc)
              qed
              show ?thesis
                apply (rule runs_to_weaken[OF M])
                 apply clarsimp
                subgoal premises pt for r t'
                proof -
                  have "bw_ok (E (k + 1)) t'"
                    using pt unfolding E_def by (simp add: buf_toks_Suc tk)
                  then show ?thesis
                    using Ik[OF dx1] pt meas lx1 by (simp add: k_def[symmetric])
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed


subsection \<open>\<open>compress_block\<close>\<close>

definition end_blk :: "int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "end_blk ltree = do {
     x \<leftarrow> guard (\<lambda>_. ltree < 735);
     guard (\<lambda>_. 0 \<le> ltree + 256);
     value \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (word_of_int ltree + 0x100 :: 32 signed word)])));
     gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int ltree + 0x100 :: 32 signed word)]))) >>= send_bits' value
   }"

lemma end_step:
  fixes t :: lifted_globals
  assumes bw: "bw_ok B t" and m: "omem_ok t" and tr: "tree_ok lt ltree t" and l: "257 \<le> length lt" "lt ! 256 \<noteq> 0"
    and lt: "ltree < 735"
  shows "end_blk ltree \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and> bw_ok (B @ code_bits lt 256) t' \<and> bframe t t' \<and> omem_ok t'\<rbrace>"
proof -
  note T = tree_ok_sym[OF tr _ l(2)]
  have l256: "256 < length lt"
    using l(1) by simp
  have idx: "unat (word_of_int ltree + 0x100 :: 32 signed word) = nat ltree + 256"
  proof -
    have e: "(word_of_int ltree + 0x100 :: 32 signed word) = of_int (ltree + 256)"
      by simp
    show ?thesis
      unfolding e using T(1)[OF l256] T(2)[OF l256] l256 unat_of_int_small[where 'a = "32 signed" and x = "ltree + 256"]
      by (simp add: nat_add_distrib)
  qed
  note S = send_code_bits[OF bw m T(6)[OF l256] T(5)[OF l256] T(3)[OF l256] T(4)[OF l256]]
  show ?thesis
    unfolding end_blk_def
    apply runs_to_vcg
      using lt T(1)[OF l256] apply simp_all
    unfolding idx
    by (rule runs_to_weaken[OF S]) simp
qed

lemmas cbL = cb_loop[folded flag_get_def lit_blk_def match_blk_def, unfolded One_nat_def]

theorem compress_block'_correct:
  fixes s :: lifted_globals and ltree dtree :: int
  assumes bw: "bw_ok B s" and m: "omem_ok s" and pre: "cb_pre lt dt ltree dtree s"
  shows "compress_block' ltree dtree \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ enc_codes lt dt (buf_toks s (unat (last_lit_'' s)))) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  define n where "n = unat (last_lit_'' s)"
  have tb: "tables_ok s" and et: "etabs_ok s" and tl: "tree_ok lt ltree s" and td: "tree_ok dt dtree s" and lt257: "257 \<le> length lt"
    and l256: "lt ! 256 \<noteq> 0" and l735: "ltree < 735" and n32: "n \<le> 32768"
    and mem8: "\<forall>k < n. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)"
    and mem16: "\<forall>k < n. fbit s k \<longrightarrow> IS_VALID(16 word) s (d_buf_'' s +\<^sub>p int (mc s k)) \<and>
        unat (heap_w16 s (d_buf_'' s +\<^sub>p int (mc s k))) < 32768"
    and cov: "\<forall>k < n. codes_cover lt dt (tok s k)"
    using pre unfolding cb_pre_def n_def by blast+
  define b where "b = heap_w8 s (inbuf_'' s)"
  have fb0: "odd (unat (flag_buf_'' s.[0])) \<longleftrightarrow> fbit s 0"
    using fbit_flag[of "flag_buf_'' s.[0]" s 0] by simp
  have tk0: "tok s 0 = (if fbit s 0 then Copy (unat b + 3) (unat (heap_w16 s (d_buf_'' s)) + 1) else Lit b)"
    unfolding tok_def b_def by (simp add: mc_def)
  show ?thesis
    unfolding compress_block'_def
    unfolding flag_get_def[symmetric] lit_blk_def[symmetric] match_blk_def[symmetric] end_blk_def[symmetric]
    apply runs_to_vcg
    subgoal premises p
    proof -
      have "0 < n"
        using p unfolding n_def by (simp add: unat_gt_0)
      then show ?thesis
        using mem8[rule_format, of 0] by simp
    qed
    subgoal premises p
    proof -
      have n0: "0 < n"
        using p(1) unfolding n_def by (simp add: unat_gt_0)
      have nf: "\<not> fbit s 0"
        using p(2) flag_bit0 fb0 by simp
      have tk: "tok s 0 = Lit b"
        using tk0 nf by simp
      have cl: "lt ! unat b \<noteq> 0"
        using cov[rule_format, OF n0] unfolding tk codes_cover_def by simp
      have lb: "0 \<le> uint b" "nat (uint b) < length lt" "lt ! nat (uint b) \<noteq> 0"
        using unat_lt2p[of b] lt257 cl by simp_all
      note L = lit_step'[OF bw m tl lb, of 0]
      show ?thesis
        unfolding b_def[symmetric]
        apply (rule runs_to_weaken[OF L])
        apply clarsimp
        apply runs_to_vcg
        subgoal premises pt for t1
        proof -
          have st: "bw_ok (B @ concat (map (enc_token lt dt) (buf_toks s (Suc 0)))) t1"
            using pt(1) tk by (simp add: buf_toks_def enc_token_def)
          have iv: "unat (0 :: 32 word) = mc s (Suc 0)" "unat (1 :: 32 word) = Suc 0"
              "unat (SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) (flag_buf_'' s.[0]) >> Suc 0)) =
               unat (flag_buf_'' s.[0]) div 2"
            using nf by (simp_all add: mc_def flag_shift')
          have n1: "Suc 0 \<le> unat (last_lit_'' s)"
            using n0 unfolding n_def by simp
          note CL = cbL[OF pre n1 st pt(2) pt(3) iv]
          show ?thesis
            apply (rule runs_to_weaken[OF CL])
            apply clarsimp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF end_step[OF _ _ _ lt257 l256 l735]])
               apply assumption
              apply assumption
             apply (metis tree_ok_bframe tl)
            by (auto simp: enc_codes_def intro: bframe_trans)
        qed
        done
    qed
    subgoal premises p
    proof -
      have n0: "0 < n"
        using p(1) unfolding n_def by (simp add: unat_gt_0)
      have mf: "fbit s 0"
      proof -
        have a: "uint (flag_buf_'' s.[0]) AND 1 = uint (flag_buf_'' s.[0]) mod 2"
          by (simp add: and_one_eq)
        have u: "uint (flag_buf_'' s.[0]) = int (unat (flag_buf_'' s.[0]))"
          by (simp only: int_unat)
        have "uint (flag_buf_'' s.[0]) AND 1 = 1 \<longleftrightarrow> odd (unat (flag_buf_'' s.[0]))"
          unfolding a unfolding u by presburger
        then show ?thesis
          using p(2) fb0 by simp
      qed
      define w where "w = heap_w16 s (d_buf_'' s)"
      have m16: "IS_VALID(16 word) s (d_buf_'' s)" "unat w < 32768"
        using mem16[rule_format, OF n0 mf] unfolding w_def by (simp_all add: mc_def)
      have tk: "tok s 0 = Copy (unat b + 3) (unat w + 1)"
        using tk0 mf unfolding w_def by simp
      have cv: "257 + len_code (unat b + 3) < length lt" "lt ! (257 + len_code (unat b + 3)) \<noteq> 0"
          "dist_code (unat w + 1) < length dt" "dt ! dist_code (unat w + 1) \<noteq> 0"
        using cov[rule_format, OF n0] unfolding tk codes_cover_def by simp_all
      have l: "3 \<le> unat b + 3" "unat b + 3 \<le> 258" "uint b = int (unat b + 3 - 3)"
        using unat_lt2p[of b] by simp_all
      have d: "1 \<le> unat w + 1" "unat w + 1 \<le> 32768" "IS_VALID(16 word) s (d_buf_'' s)"
          "unat (heap_w16 s (d_buf_'' s)) = unat w + 1 - 1"
        using m16 unfolding w_def by simp_all
      have dpi: "\<And>t'. bframe s t' \<Longrightarrow> d_buf_'' t' = d_buf_'' s"
        using bframe_sel(9) by simp
      note M = match_step'[where dp = d_buf_'' and rv = 1, OF bw m tb tl td l d dpi cv et]
      show ?thesis
        unfolding b_def[symmetric]
        apply (rule runs_to_weaken[OF M])
         apply clarsimp
        apply runs_to_vcg
        subgoal premises pt for r t1
        proof -
          have f1: "bframe s t1" and m1: "omem_ok t1"
            using pt by simp_all
          have st: "bw_ok (B @ concat (map (enc_token lt dt) (buf_toks s (Suc 0)))) t1"
            using pt tk by (simp add: buf_toks_def)
          have iv: "unat (1 :: 32 word) = mc s (Suc 0)" "unat (1 :: 32 word) = Suc 0"
              "unat (SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) (flag_buf_'' s.[0]) >> Suc 0)) =
               unat (flag_buf_'' s.[0]) div 2"
            using mf by (simp_all add: mc_def flag_shift')
          have n1: "Suc 0 \<le> unat (last_lit_'' s)"
            using n0 unfolding n_def by simp
          note CL = cbL[OF pre n1 st f1 m1 iv]
          have rr: "r = Result 1"
            using pt by simp
          show ?thesis
            unfolding rr
            apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF CL])
            apply clarsimp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF end_step[OF _ _ _ lt257 l256 l735]])
               apply assumption
              apply assumption
             apply (metis tree_ok_bframe tl)
            by (auto simp: enc_codes_def intro: bframe_trans)
        qed
        done
    qed
    subgoal premises p
      apply (rule runs_to_weaken[OF end_step[OF bw m tl lt257 l256 l735]])
      using p by (auto simp: enc_codes_def buf_toks_def)
    done
qed


end

end
