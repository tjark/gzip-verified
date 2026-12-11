theory Zip_Ct_Init
  imports Zip_Gen_Codes
begin

section \<open>The tables built by \<open>ct_init\<close>\<close>

subsection \<open>Constant tables of the C code\<close>

lemma upt29': "[0..<29] = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] :: nat list)"
  by (simp add: upt_rec)

lemma upt30': "[0..<30] = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] :: nat list)"
  by (simp add: upt_rec)

definition bl_extra :: "nat list" where
  "bl_extra = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 7]"

context gzip_all_global_addresses
begin

text \<open>
  The extra-bits tables \<open>extra_lbits\<close>, \<open>extra_dbits\<close>, \<open>extra_blbits\<close> are initialised globals whose
  addresses are stored in \<open>descs\<close>, so they live in the heap (as 32-bit words).  \<open>etabs_ok s\<close>:
  they hold their initial values (nothing writes them).
\<close>

abbreviation "ELP \<equiv> PTR_COERCE(32 signed word[29] \<rightarrow> 32 signed word) extra_lbits_'"
abbreviation "EDP \<equiv> PTR_COERCE(32 signed word[30] \<rightarrow> 32 signed word) extra_dbits_'"
abbreviation "EBP \<equiv> PTR_COERCE(32 signed word[19] \<rightarrow> 32 signed word) extra_blbits_'"

definition xw :: "32 signed word ptr \<Rightarrow> nat \<Rightarrow> 32 word ptr" where
  "xw P i = PTR_COERCE(32 signed word \<rightarrow> 32 word) (P +\<^sub>p int i)"

definition etab :: "lifted_globals \<Rightarrow> 32 signed word ptr \<Rightarrow> nat list \<Rightarrow> bool" where
  "etab s P xs \<longleftrightarrow> (\<forall>i < length xs. IS_VALID(32 word) s (xw P i) \<and> unat (heap_w32 s (xw P i)) = xs ! i)"

definition etabs_ok :: "lifted_globals \<Rightarrow> bool" where
  "etabs_ok s \<longleftrightarrow> etab s ELP len_extra \<and> etab s EDP dist_extra \<and> etab s EBP bl_extra"

lemma etabs_ok_cong:
  "heap_w32 t = heap_w32 s \<Longrightarrow> IS_VALID(32 word) t = IS_VALID(32 word) s \<Longrightarrow> etabs_ok t = etabs_ok s"
  by (simp add: etabs_ok_def etab_def)

lemma el_addr: "i < 29 \<Longrightarrow> PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate i CHR ''1'']) = xw ELP i"
  by (simp add: field_lvalue_array_index ptr_coerce_def xw_def)

lemma ed_addr: "i < 30 \<Longrightarrow> PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate i CHR ''1'']) = xw EDP i"
  by (simp add: field_lvalue_array_index ptr_coerce_def xw_def)

lemma etab_ball:
  "etab s P xs \<Longrightarrow> \<forall>a \<in> set (array_addrs P (length xs)). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a)"
  by (auto simp: set_array_addrs etab_def xw_def)

lemma length_extra_tabs [simp]: "length len_extra = 29" "length dist_extra = 30" "length bl_extra = 19"
  by (simp_all add: len_extra_def dist_extra_def bl_extra_def)

lemma xl:
  assumes "etabs_ok s" "c < 29"
  shows "IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate c CHR ''1'']))"
    "unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate c CHR ''1'']))) = len_extra ! c"
  using assms by (simp_all add: el_addr etabs_ok_def etab_def)

lemma xd:
  assumes "etabs_ok s" "c < 30"
  shows "IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))"
    "unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))) = dist_extra ! c"
  using assms by (simp_all add: ed_addr etabs_ok_def etab_def)

lemma xl_ball:
  "etabs_ok s \<Longrightarrow> \<forall>a \<in> set (array_addrs ELP 29). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a)"
  using etab_ball[of s ELP len_extra] by (simp add: etabs_ok_def)

lemma xd_ball:
  "etabs_ok s \<Longrightarrow> \<forall>a \<in> set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a)"
  using etab_ball[of s EDP dist_extra] by (simp add: etabs_ok_def)

end

lemma len_extra_le5: "c < 29 \<Longrightarrow> len_extra ! c \<le> 5"
proof -
  have "\<forall>c \<in> set [0..<29]. len_extra ! c \<le> 5"
    by eval
  then show "c < 29 \<Longrightarrow> len_extra ! c \<le> 5"
    by simp
qed

lemma dist_extra_le13: "c < 30 \<Longrightarrow> dist_extra ! c \<le> 13"
proof -
  have "\<forall>c \<in> set [0..<30]. dist_extra ! c \<le> 13"
    by eval
  then show "c < 30 \<Longrightarrow> dist_extra ! c \<le> 13"
    by simp
qed

lemma sint_pow2: "k \<le> 30 \<Longrightarrow> sint (2 ^ k :: 32 signed word) = 2 ^ k"
proof -
  assume k: "k \<le> 30"
  have e: "(2 ^ k :: 32 signed word) = of_int (2 ^ k)"
    by simp
  have "(2 :: int) ^ k \<le> 2 ^ 30"
    using power_increasing[of k 30 "2::int"] k by simp
  then show ?thesis
    unfolding e
    apply (subst sint_of_int_eq)
      apply (rule order_trans[of _ 0])
       apply simp_all
    done
qed

lemma sint_of_int_small: "0 \<le> x \<Longrightarrow> x < 2 ^ 31 \<Longrightarrow> sint (of_int x :: 32 signed word) = x"
  by (subst sint_of_int_eq) simp_all

lemma unat_scast_small:
  assumes "0 \<le> x" "x < 128"
  shows "unat (SCAST(32 signed \<rightarrow> 8) (of_int x)) = nat x"
proof -
  have "sint (of_int x :: 32 signed word) = x"
    using assms by (simp add: sint_of_int_small)
  then have "SCAST(32 signed \<rightarrow> 8) (of_int x) = (of_int x :: 8 word)"
    by (simp add: scast_eq)
  then show ?thesis
    using assms unat_of_int_small[where 'a = 8 and x = x] by simp
qed

subsection \<open>The length codes\<close>

definition lsum :: "nat \<Rightarrow> nat" where
  "lsum c = sum_list (map (\<lambda>j. 2 ^ (len_extra ! j)) [0..<c])"

definition lc0 :: "nat \<Rightarrow> nat" where
  "lc0 i = last (filter (\<lambda>c. lsum c \<le> i) [0..<28])"

lemma lsum_0 [simp]: "lsum 0 = 0"
  by (simp add: lsum_def)

lemma lsum_Suc: "lsum (Suc c) = lsum c + 2 ^ (len_extra ! c)"
  by (simp add: lsum_def)

lemma lsum_le: "c \<le> 28 \<Longrightarrow> lsum c \<le> 256"
proof -
  have "\<forall>c \<in> set [0..<29]. lsum c \<le> 256"
    by eval
  then show "c \<le> 28 \<Longrightarrow> lsum c \<le> 256"
    by simp
qed

lemma lsum_28: "lsum 28 = 256"
  by eval

lemma lsum_base: "c < 28 \<Longrightarrow> lsum c + 3 = len_base ! c"
proof -
  have "\<forall>c \<in> set [0..<28]. lsum c + 3 = len_base ! c"
    by eval
  then show "c < 28 \<Longrightarrow> lsum c + 3 = len_base ! c"
    by simp
qed

lemma lc0_range:
  assumes "c < 28" "lsum c \<le> i" "i < lsum (Suc c)"
  shows "lc0 i = c"
proof -
  have "\<forall>c \<in> set [0..<28]. \<forall>i \<in> set [lsum c..<lsum (Suc c)]. lc0 i = c"
    by eval
  then show ?thesis
    using assms by simp
qed

lemma lc0_len_code: "i < 255 \<Longrightarrow> lc0 i = len_code (i + 3)"
proof -
  have "\<forall>i \<in> set [0..<255]. lc0 i = len_code (i + 3)"
    by eval
  then show "i < 255 \<Longrightarrow> lc0 i = len_code (i + 3)"
    by simp
qed

lemma len_code_258: "len_code 258 = 28"
  by eval

context gzip_all_global_addresses
begin

lemma lc_inner:
  fixes s :: lifted_globals and code len0 :: int
  assumes c: "0 \<le> code" "code < 28" and l: "0 \<le> len0" "len0 + 2 ^ (len_extra ! nat code) \<le> 256"
    and et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(length, n) s. n < sint ((2 :: 32 signed word) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))))
      (\<lambda>(length, n). do {
          guard (\<lambda>s. length < 256);
          guard (\<lambda>s. 0 \<le> length);
          modify (length_code_''_update (\<lambda>a. Arrays.update a (nat length) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))));
          guard (\<lambda>s. 0 \<le> 2147483649 + n);
          guard (\<lambda>s. n < INT_MAX);
          guard (\<lambda>s. uint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX);
          guard (\<lambda>s. (2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648);
          return (length + 1, n + 1)
        }) (len0, 0) :: (int \<times> int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (len0 + 2 ^ (len_extra ! nat code), 2 ^ (len_extra ! nat code)) \<and>
      (\<exists>A. t = length_code_''_update (\<lambda>_. A) s \<and>
        (\<forall>i < 256. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + 2 ^ (len_extra ! nat code) then nat code
           else unat (length_code_'' s.[i]))))\<rbrace>"
proof -
  define e where "e = len_extra ! nat code"
  have c29: "nat code < 29"
    using c by simp
  have e5: "e \<le> 5"
    unfolding e_def by (rule len_extra_le5[OF c29])
  have p32: "(2 :: int) ^ e \<le> 32"
    using power_increasing[of e 5 "2::int"] e5 by simp
  have xu: "unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) = e"
    unfolding e_def by (rule xl(2)[OF et c29])
  have E: "sint ((2 :: 32 signed word) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))) = 2 ^ e"
    unfolding xu using e5 by (simp add: sint_pow2)
  have p32n: "(2::nat) ^ e \<le> 32"
    using power_increasing[of e 5 "2::nat"] e5 by simp
  have G: "uint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX" "(2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648"
    using xu e5 p32n by (simp_all add: uint_nat INT_MAX_def)
  have vc: "unat (SCAST(32 signed \<rightarrow> 8) (word_of_int code)) = nat code"
    using c by (simp add: unat_scast_small)
  define I where "I = (\<lambda>(len :: int, n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> 2 ^ e \<and> len = len0 + n \<and>
      (\<exists>A. t = length_code_''_update (\<lambda>_. A) s \<and>
        (\<forall>i < 256. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
           else unat (length_code_'' s.[i])))))"
  have I_intro: "I (len0 + n, n) (length_code_''_update (\<lambda>_. A) s)"
    if "0 \<le> n" "n \<le> 2 ^ e" "\<forall>i < 256. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
           else unat (length_code_'' s.[i]))"
    for n A
    unfolding I_def prod.case using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>((len :: int, n :: int), t :: lifted_globals). nat (2 ^ e - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I (len0 + 0, 0) (length_code_''_update (\<lambda>_. length_code_'' s) s)"
        by (rule I_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for v t
    proof -
      obtain len n where v: "v = (len, n)"
        by (cases v)
      obtain A where q: "0 \<le> n" "n \<le> 2 ^ e" "len = len0 + n" "t = length_code_''_update (\<lambda>_. A) s"
          "\<forall>i < 256. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
             else unat (length_code_'' s.[i]))"
        using p(2) unfolding v I_def prod.case by blast
      have c1: "\<not> n < 2 ^ e"
        using p(1) E unfolding v prod.case q(4) by simp
      have ne: "n = 2 ^ e"
        using c1 q(2) by simp
      have nn: "nat n = 2 ^ e"
        unfolding ne by (simp add: nat_power_eq)
      show ?thesis
        unfolding v q(3) ne e_def[symmetric] using q(4) q(5)[unfolded nn] by blast
    qed
    subgoal premises p for v t
    proof -
      obtain len n where v: "v = (len, n)"
        by (cases v)
      obtain A where q: "0 \<le> n" "n \<le> 2 ^ e" "len = len0 + n" "t = length_code_''_update (\<lambda>_. A) s"
          "\<forall>i < 256. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
             else unat (length_code_'' s.[i]))"
        using p(2) unfolding v I_def prod.case by blast
      have c1: "n < 2 ^ e"
        using p(1) E unfolding v prod.case q(4) by simp
      have l2: "len0 + 2 ^ e \<le> 256"
        using l(2) unfolding e_def .
      have k: "nat len = nat len0 + nat n" "nat len < 256" "len < 256" "0 \<le> len"
        using q(1,3) c1 l(1) l2 by simp_all
      have nn: "nat (n + 1) = Suc (nat n)"
        using q(1) by simp
      define A' where "A' = Arrays.update A (nat len) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))"
      have A': "\<forall>i < 256. unat (A'.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat (n + 1) then nat code
             else unat (length_code_'' s.[i]))"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 256"
        show "unat (A'.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat (n + 1) then nat code
             else unat (length_code_'' s.[i]))"
        proof (cases "i = nat len")
          case True
          then show ?thesis
            unfolding A'_def using k vc nn by simp
        next
          case False
          have "A'.[i] = A.[i]"
            unfolding A'_def using i False by simp
          then show ?thesis
            using q(5) i k nn False by simp
        qed
      qed
      have I': "I (len + 1, n + 1) (length_code_''_update (\<lambda>_. A') s)"
      proof -
        have "I (len0 + (n + 1), n + 1) (length_code_''_update (\<lambda>_. A') s)"
          by (rule I_intro) (use q(1) c1 A' in simp_all)
        then show ?thesis
          using q(3) by (simp add: algebra_simps)
      qed
      have meas: "nat (2 ^ e - (n + 1)) < nat (2 ^ e - n)"
        using c1 by simp
      have g: "0 \<le> 2147483649 + n" "n < INT_MAX"
        using q(1) c1 p32 by (simp_all add: INT_MAX_def)
      show ?thesis
        unfolding v prod.case q(4)
        apply runs_to_vcg
        using I' meas g k G unfolding A'_def by (simp_all add: comp_def)
    qed
    done
qed


lemma lc_outer:
  fixes s :: lifted_globals
  assumes et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(code, length) s. code < 28)
      (\<lambda>(code, length). do {
          guard (\<lambda>s. 0 \<le> code);
          modify (base_length_''_update (\<lambda>a. Arrays.update a (nat code) (word_of_int length)));
          guard (\<lambda>s. nat code < 29);
          guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1''])));
          guard (\<lambda>s. uint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX);
          guard (\<lambda>s. (2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648);
          guard (\<lambda>s. \<forall>a\<in>set (array_addrs ELP 29). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
          (length, n) \<leftarrow> whileLoop (\<lambda>(length, n) s. n < sint ((2 :: 32 signed word) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))))
            (\<lambda>(length, n). do {
                guard (\<lambda>s. length < 256);
                guard (\<lambda>s. 0 \<le> length);
                modify (length_code_''_update (\<lambda>a. Arrays.update a (nat length) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))));
                guard (\<lambda>s. 0 \<le> 2147483649 + n);
                guard (\<lambda>s. n < INT_MAX);
                guard (\<lambda>s. uint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX);
                guard (\<lambda>s. (2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648);
                return (length + 1, n + 1)
              }) (length, 0);
          return (code + 1, length)
        }) (0, 0) :: (int \<times> int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (28, 256) \<and> (\<exists>A B. t = length_code_''_update (\<lambda>_. A) (base_length_''_update (\<lambda>_. B) s) \<and>
       (\<forall>i < 256. unat (A.[i]) = lc0 i) \<and> (\<forall>c < 28. sint (B.[c]) = int (lsum c)))\<rbrace>"
proof -
  define J where "J = (\<lambda>(code :: int, len :: int) (t :: lifted_globals). 0 \<le> code \<and> code \<le> 28 \<and>
      len = int (lsum (nat code)) \<and>
      (\<exists>A B. t = length_code_''_update (\<lambda>_. A) (base_length_''_update (\<lambda>_. B) s) \<and>
        (\<forall>i < 256. i < lsum (nat code) \<longrightarrow> unat (A.[i]) = lc0 i) \<and>
        (\<forall>c < nat code. sint (B.[c]) = int (lsum c))))"
  have J_intro: "J (code, int (lsum (nat code))) (length_code_''_update (\<lambda>_. A) (base_length_''_update (\<lambda>_. B) s))"
    if "0 \<le> code" "code \<le> 28" "\<forall>i < 256. i < lsum (nat code) \<longrightarrow> unat (A.[i]) = lc0 i"
      "\<forall>c < nat code. sint (B.[c]) = int (lsum c)"
    for code A B
    unfolding J_def prod.case using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = J and
          R = "measure (\<lambda>((code :: int, len :: int), t :: lifted_globals). nat (28 - code))"])
    subgoal by simp
    subgoal
    proof -
      have "J (0, int (lsum (nat 0))) (length_code_''_update (\<lambda>_. length_code_'' s)
          (base_length_''_update (\<lambda>_. base_length_'' s) s))"
        by (rule J_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for v t
    proof -
      obtain code len where v: "v = (code, len)"
        by (cases v)
      have c1: "\<not> code < 28"
        using p(1) unfolding v prod.case .
      obtain A B where q: "0 \<le> code" "code \<le> 28" "len = int (lsum (nat code))"
          "t = length_code_''_update (\<lambda>_. A) (base_length_''_update (\<lambda>_. B) s)"
          "\<forall>i < 256. i < lsum (nat code) \<longrightarrow> unat (A.[i]) = lc0 i"
          "\<forall>c < nat code. sint (B.[c]) = int (lsum c)"
        using p(2) unfolding v J_def prod.case by blast
      have ce: "code = 28"
        using c1 q(2) by simp
      have cn: "nat code = 28"
        unfolding ce by simp
      have A: "\<forall>i < 256. unat (A.[i]) = lc0 i"
        using q(5) unfolding cn lsum_28 by blast
      have B: "\<forall>c < 28. sint (B.[c]) = int (lsum c)"
        using q(6) unfolding cn .
      show ?thesis
        unfolding v q(3) cn ce using q(4) A B lsum_28 by auto
    qed
    subgoal premises p for v t
    proof -
      obtain code len where v: "v = (code, len)"
        by (cases v)
      have c1: "code < 28"
        using p(1) unfolding v prod.case .
      obtain A B where q: "0 \<le> code" "code \<le> 28" "len = int (lsum (nat code))"
          "t = length_code_''_update (\<lambda>_. A) (base_length_''_update (\<lambda>_. B) s)"
          "\<forall>i < 256. i < lsum (nat code) \<longrightarrow> unat (A.[i]) = lc0 i"
          "\<forall>c < nat code. sint (B.[c]) = int (lsum c)"
        using p(2) unfolding v J_def prod.case by blast
      define c where "c = nat code"
      have cc: "c < 28" "code = int c" "nat (code + 1) = Suc c"
        using q(1) c1 unfolding c_def by simp_all
      have cn: "nat code = c"
        unfolding c_def ..
      have c29: "c < 29"
        using cc by simp
      have ls: "lsum (Suc c) \<le> 256"
        using lsum_le[of "Suc c"] cc by simp
      have l2: "len + 2 ^ (len_extra ! nat code) \<le> 256"
      proof -
        have "int (lsum c + 2 ^ (len_extra ! c)) \<le> int 256"
          using ls unfolding lsum_Suc by (simp only: of_nat_le_iff)
        then show ?thesis
          unfolding q(3) c_def[symmetric] by simp
      qed
      have l0: "0 \<le> len"
        unfolding q(3) by simp
      have bl: "base_length_'' t = B" "length_code_'' t = A"
        unfolding q(4) by simp_all
      have xs: "IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))" "uint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX"
        "(2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648"
      proof -
        have e5: "len_extra ! c \<le> 5"
          by (rule len_extra_le5[OF c29])
        have "(2::nat) ^ (len_extra ! c) \<le> 2 ^ 5"
          using power_increasing[of "len_extra ! c" 5 "2::nat"] e5 by simp
        then show "IS_VALID(32 word) s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))" "uint (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX"
          "(2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_lbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648"
          unfolding c_def[symmetric] using xl[OF et c29] e5 by (simp_all add: uint_nat INT_MAX_def)
      qed
      have c29n: "nat code < 29"
        using cc by simp
      have ht: "heap_w32 t = heap_w32 s" "IS_VALID(32 word) t = IS_VALID(32 word) s"
        unfolding q(4) by simp_all
      have et1: "etabs_ok (base_length_''_update (\<lambda>a. Arrays.update a (nat code) (word_of_int len)) t)"
        using et unfolding q(4) by (simp add: etabs_ok_def etab_def)
      have lenl: "len < 2 ^ 31"
        using q(3) lsum_le[of c] cc by simp
      define B' where "B' = Arrays.update B c (word_of_int len :: 32 signed word)"
      have B': "\<forall>c' < nat (code + 1). sint (B'.[c']) = int (lsum c')"
      proof (intro allI impI)
        fix c' :: nat
        assume a: "c' < nat (code + 1)"
        show "sint (B'.[c']) = int (lsum c')"
        proof (cases "c' = c")
          case True
          then show ?thesis
          proof -
            have sv: "sint (word_of_int len :: 32 signed word) = len"
              using l0 lenl by (rule sint_of_int_small)
            show ?thesis
              unfolding B'_def using True cc sv q(3) by (simp add: cn)
          qed
        next
          case False
          then have "c' < c" "c \<noteq> c'"
            using a cc by simp_all
          then show ?thesis
            unfolding B'_def using q(6) cc by (simp add: cn)
        qed
      qed
      note L = lc_inner[OF q(1) c1 l0 l2 et1]
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
              using xs q(1) c29n xl_ball[OF et] ht apply simp_all
        apply (rule runs_to_weaken[OF L])
        apply clarsimp
        subgoal premises r for A2
        proof -
          have A2: "\<forall>i < 256. unat (A2.[i]) = (if nat len \<le> i \<and> i < nat len + 2 ^ (len_extra ! nat code) then nat code
              else unat (A.[i]))"
            using r bl(2) by simp
          have A2': "\<forall>i < 256. i < lsum (nat (code + 1)) \<longrightarrow> unat (A2.[i]) = lc0 i"
          proof (intro allI impI)
            fix i :: nat
            assume i: "i < 256" "i < lsum (nat (code + 1))"
            show "unat (A2.[i]) = lc0 i"
            proof (cases "lsum c \<le> i")
              case True
              have "lc0 i = c"
                by (rule lc0_range) (use cc True i in \<open>simp_all add: lsum_Suc\<close>)
              then show ?thesis
                using A2 i True cc q(3) by (simp add: lsum_Suc cn)
            next
              case False
              then show ?thesis
                using A2 i q(3) q(5) by (simp add: cn)
            qed
          qed
          have lenS: "len + 2 ^ (len_extra ! nat code) = int (lsum (nat (code + 1)))"
            unfolding q(3) cc(3) lsum_Suc c_def by simp
          have "J (code + 1, int (lsum (nat (code + 1))))
              (length_code_''_update (\<lambda>_. A2) (base_length_''_update (\<lambda>_. B') s))"
            by (rule J_intro) (use q(1) c1 A2' B' in simp_all)
          moreover have "nat (28 - (code + 1)) < nat (28 - code)"
            using c1 by simp
          ultimately show ?thesis
            unfolding lenS q(4) B'_def c_def by (simp add: comp_def)
        qed
        done
    qed
    done
qed


end

subsection \<open>The distance codes\<close>

definition dsum :: "nat \<Rightarrow> nat" where
  "dsum c = sum_list (map (\<lambda>j. 2 ^ (dist_extra ! j)) [0..<c])"

definition dc0 :: "nat \<Rightarrow> nat" where
  "dc0 i = last (filter (\<lambda>c. dsum c \<le> i) [0..<16])"

lemma dsum_0 [simp]: "dsum 0 = 0"
  by (simp add: dsum_def)

lemma dsum_Suc: "dsum (Suc c) = dsum c + 2 ^ (dist_extra ! c)"
  by (simp add: dsum_def)

lemma dsum_le: "c \<le> 16 \<Longrightarrow> dsum c \<le> 256"
proof -
  have "\<forall>c \<in> set [0..<17]. dsum c \<le> 256"
    by eval
  then show "c \<le> 16 \<Longrightarrow> dsum c \<le> 256"
    by simp
qed

lemma dsum_16: "dsum 16 = 256"
  by eval

lemma dsum_base: "c < 16 \<Longrightarrow> dsum c + 1 = dist_base ! c"
proof -
  have "\<forall>c \<in> set [0..<16]. dsum c + 1 = dist_base ! c"
    by eval
  then show "c < 16 \<Longrightarrow> dsum c + 1 = dist_base ! c"
    by simp
qed

lemma dc0_range:
  assumes "c < 16" "dsum c \<le> i" "i < dsum (Suc c)"
  shows "dc0 i = c"
proof -
  have "\<forall>c \<in> set [0..<16]. \<forall>i \<in> set [dsum c..<dsum (Suc c)]. dc0 i = c"
    by eval
  then show ?thesis
    using assms by simp
qed

lemma dc0_dist_code: "i < 256 \<Longrightarrow> dc0 i = dist_code (i + 1)"
proof -
  have "\<forall>i \<in> set [0..<256]. dc0 i = dist_code (i + 1)"
    by eval
  then show "i < 256 \<Longrightarrow> dc0 i = dist_code (i + 1)"
    by simp
qed

context gzip_all_global_addresses
begin

lemma dc_inner1:
  fixes s :: lifted_globals and code len0 :: int
  assumes c: "0 \<le> code" "code < 16" and l: "0 \<le> len0" "len0 + 2 ^ (dist_extra ! nat code) \<le> 512"
    and et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(length, n) s. n < sint ((2 :: 32 signed word) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))))
      (\<lambda>(length, n). do {
          guard (\<lambda>s. length < 512);
          guard (\<lambda>s. 0 \<le> length);
          modify (dist_code_''_update (\<lambda>a. Arrays.update a (nat length) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))));
          guard (\<lambda>s. 0 \<le> 2147483649 + n);
          guard (\<lambda>s. n < INT_MAX);
          guard (\<lambda>s. uint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX);
          guard (\<lambda>s. (2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648);
          return (length + 1, n + 1)
        }) (len0, 0) :: (int \<times> int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (len0 + 2 ^ (dist_extra ! nat code), 2 ^ (dist_extra ! nat code)) \<and>
      (\<exists>A. t = dist_code_''_update (\<lambda>_. A) s \<and>
        (\<forall>i < 512. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + 2 ^ (dist_extra ! nat code) then nat code
           else unat (dist_code_'' s.[i]))))\<rbrace>"
proof -
  define e where "e = dist_extra ! nat code"
  have c29: "nat code < 30"
    using c by simp
  have e5: "e \<le> 13"
    unfolding e_def by (rule dist_extra_le13[OF c29])
  have p32: "(2 :: int) ^ e \<le> 8192"
    using power_increasing[of e 13 "2::int"] e5 by simp
  have xu: "unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) = e"
    unfolding e_def by (rule xd(2)[OF et c29])
  have E: "sint ((2 :: 32 signed word) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))) = 2 ^ e"
    unfolding xu using e5 by (simp add: sint_pow2)
  have p32n: "(2::nat) ^ e \<le> 8192"
    using power_increasing[of e 13 "2::nat"] e5 by simp
  have G: "uint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX" "(2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648"
    using xu e5 p32n by (simp_all add: uint_nat INT_MAX_def)
  have vc: "unat (SCAST(32 signed \<rightarrow> 8) (word_of_int code)) = nat code"
    using c by (simp add: unat_scast_small)
  define I where "I = (\<lambda>(len :: int, n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> 2 ^ e \<and> len = len0 + n \<and>
      (\<exists>A. t = dist_code_''_update (\<lambda>_. A) s \<and>
        (\<forall>i < 512. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
           else unat (dist_code_'' s.[i])))))"
  have I_intro: "I (len0 + n, n) (dist_code_''_update (\<lambda>_. A) s)"
    if "0 \<le> n" "n \<le> 2 ^ e" "\<forall>i < 512. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
           else unat (dist_code_'' s.[i]))"
    for n A
    unfolding I_def prod.case using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>((len :: int, n :: int), t :: lifted_globals). nat (2 ^ e - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I (len0 + 0, 0) (dist_code_''_update (\<lambda>_. dist_code_'' s) s)"
        by (rule I_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for v t
    proof -
      obtain len n where v: "v = (len, n)"
        by (cases v)
      obtain A where q: "0 \<le> n" "n \<le> 2 ^ e" "len = len0 + n" "t = dist_code_''_update (\<lambda>_. A) s"
          "\<forall>i < 512. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
             else unat (dist_code_'' s.[i]))"
        using p(2) unfolding v I_def prod.case by blast
      have c1: "\<not> n < 2 ^ e"
        using p(1) E unfolding v prod.case q(4) by simp
      have ne: "n = 2 ^ e"
        using c1 q(2) by simp
      have nn: "nat n = 2 ^ e"
        unfolding ne by (simp add: nat_power_eq)
      show ?thesis
        unfolding v q(3) ne e_def[symmetric] using q(4) q(5)[unfolded nn] by blast
    qed
    subgoal premises p for v t
    proof -
      obtain len n where v: "v = (len, n)"
        by (cases v)
      obtain A where q: "0 \<le> n" "n \<le> 2 ^ e" "len = len0 + n" "t = dist_code_''_update (\<lambda>_. A) s"
          "\<forall>i < 512. unat (A.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat n then nat code
             else unat (dist_code_'' s.[i]))"
        using p(2) unfolding v I_def prod.case by blast
      have c1: "n < 2 ^ e"
        using p(1) E unfolding v prod.case q(4) by simp
      have l2: "len0 + 2 ^ e \<le> 512"
        using l(2) unfolding e_def .
      have k: "nat len = nat len0 + nat n" "nat len < 512" "len < 512" "0 \<le> len"
        using q(1,3) c1 l(1) l2 by simp_all
      have nn: "nat (n + 1) = Suc (nat n)"
        using q(1) by simp
      define A' where "A' = Arrays.update A (nat len) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))"
      have A': "\<forall>i < 512. unat (A'.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat (n + 1) then nat code
             else unat (dist_code_'' s.[i]))"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 512"
        show "unat (A'.[i]) = (if nat len0 \<le> i \<and> i < nat len0 + nat (n + 1) then nat code
             else unat (dist_code_'' s.[i]))"
        proof (cases "i = nat len")
          case True
          then show ?thesis
            unfolding A'_def using k vc nn by simp
        next
          case False
          have "A'.[i] = A.[i]"
            unfolding A'_def using i False by simp
          then show ?thesis
            using q(5) i k nn False by simp
        qed
      qed
      have I': "I (len + 1, n + 1) (dist_code_''_update (\<lambda>_. A') s)"
      proof -
        have "I (len0 + (n + 1), n + 1) (dist_code_''_update (\<lambda>_. A') s)"
          by (rule I_intro) (use q(1) c1 A' in simp_all)
        then show ?thesis
          using q(3) by (simp add: algebra_simps)
      qed
      have meas: "nat (2 ^ e - (n + 1)) < nat (2 ^ e - n)"
        using c1 by simp
      have g: "0 \<le> 2147483649 + n" "n < INT_MAX"
        using q(1) c1 p32 by (simp_all add: INT_MAX_def)
      show ?thesis
        unfolding v prod.case q(4)
        apply runs_to_vcg
        using I' meas g k G unfolding A'_def by (simp_all add: comp_def)
    qed
    done
qed


lemma dc_outer1:
  fixes s :: lifted_globals
  assumes et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(code, length) s. code < 16)
      (\<lambda>(code, length). do {
          guard (\<lambda>s. 0 \<le> code);
          modify (base_dist_''_update (\<lambda>a. Arrays.update a (nat code) (word_of_int length)));
          guard (\<lambda>s. nat code < 30);
          guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])));
          guard (\<lambda>s. uint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX);
          guard (\<lambda>s. (2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648);
          guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
          (length, n) \<leftarrow> whileLoop (\<lambda>(length, n) s. n < sint ((2 :: 32 signed word) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))))
            (\<lambda>(length, n). do {
                guard (\<lambda>s. length < 512);
                guard (\<lambda>s. 0 \<le> length);
                modify (dist_code_''_update (\<lambda>a. Arrays.update a (nat length) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))));
                guard (\<lambda>s. 0 \<le> 2147483649 + n);
                guard (\<lambda>s. n < INT_MAX);
                guard (\<lambda>s. uint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX);
                guard (\<lambda>s. (2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648);
                return (length + 1, n + 1)
              }) (length, 0);
          return (code + 1, length)
        }) (0, 0) :: (int \<times> int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (16, 256) \<and> (\<exists>A B. t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s) \<and>
       (\<forall>i < 256. unat (A.[i]) = dc0 i) \<and> (\<forall>c < 16. sint (B.[c]) = int (dsum c)))\<rbrace>"
proof -
  define J where "J = (\<lambda>(code :: int, len :: int) (t :: lifted_globals). 0 \<le> code \<and> code \<le> 16 \<and>
      len = int (dsum (nat code)) \<and>
      (\<exists>A B. t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s) \<and>
        (\<forall>i < 512. i < dsum (nat code) \<longrightarrow> unat (A.[i]) = dc0 i) \<and>
        (\<forall>c < nat code. sint (B.[c]) = int (dsum c))))"
  have J_intro: "J (code, int (dsum (nat code))) (dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s))"
    if "0 \<le> code" "code \<le> 16" "\<forall>i < 512. i < dsum (nat code) \<longrightarrow> unat (A.[i]) = dc0 i"
      "\<forall>c < nat code. sint (B.[c]) = int (dsum c)"
    for code A B
    unfolding J_def prod.case using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = J and
          R = "measure (\<lambda>((code :: int, len :: int), t :: lifted_globals). nat (16 - code))"])
    subgoal by simp
    subgoal
    proof -
      have "J (0, int (dsum (nat 0))) (dist_code_''_update (\<lambda>_. dist_code_'' s)
          (base_dist_''_update (\<lambda>_. base_dist_'' s) s))"
        by (rule J_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for v t
    proof -
      obtain code len where v: "v = (code, len)"
        by (cases v)
      have c1: "\<not> code < 16"
        using p(1) unfolding v prod.case .
      obtain A B where q: "0 \<le> code" "code \<le> 16" "len = int (dsum (nat code))"
          "t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s)"
          "\<forall>i < 512. i < dsum (nat code) \<longrightarrow> unat (A.[i]) = dc0 i"
          "\<forall>c < nat code. sint (B.[c]) = int (dsum c)"
        using p(2) unfolding v J_def prod.case by blast
      have ce: "code = 16"
        using c1 q(2) by simp
      have cn: "nat code = 16"
        unfolding ce by simp
      have A: "\<forall>i < 256. unat (A.[i]) = dc0 i"
        using q(5) unfolding cn dsum_16 by simp
      have B: "\<forall>c < 16. sint (B.[c]) = int (dsum c)"
        using q(6) unfolding cn .
      show ?thesis
        unfolding v q(3) cn ce using q(4) A B dsum_16 by auto
    qed
    subgoal premises p for v t
    proof -
      obtain code len where v: "v = (code, len)"
        by (cases v)
      have c1: "code < 16"
        using p(1) unfolding v prod.case .
      obtain A B where q: "0 \<le> code" "code \<le> 16" "len = int (dsum (nat code))"
          "t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s)"
          "\<forall>i < 512. i < dsum (nat code) \<longrightarrow> unat (A.[i]) = dc0 i"
          "\<forall>c < nat code. sint (B.[c]) = int (dsum c)"
        using p(2) unfolding v J_def prod.case by blast
      define c where "c = nat code"
      have cc: "c < 16" "code = int c" "nat (code + 1) = Suc c"
        using q(1) c1 unfolding c_def by simp_all
      have cn: "nat code = c"
        unfolding c_def ..
      have c29: "c < 30"
        using cc by simp
      have ls: "dsum (Suc c) \<le> 512"
        using dsum_le[of "Suc c"] cc by simp
      have l2: "len + 2 ^ (dist_extra ! nat code) \<le> 512"
      proof -
        have "int (dsum c + 2 ^ (dist_extra ! c)) \<le> int 512"
          using ls unfolding dsum_Suc by (simp only: of_nat_le_iff)
        then show ?thesis
          unfolding q(3) c_def[symmetric] by simp
      qed
      have l0: "0 \<le> len"
        unfolding q(3) by simp
      have bl: "base_dist_'' t = B" "dist_code_'' t = A"
        unfolding q(4) by simp_all
      have xs: "IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))" "uint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX"
        "(2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648"
      proof -
        have e5: "dist_extra ! c \<le> 13"
          by (rule dist_extra_le13[OF c29])
        have "(2::nat) ^ (dist_extra ! c) \<le> 2 ^ 13"
          using power_increasing[of "dist_extra ! c" 13 "2::nat"] e5 by simp
        then show "IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))" "uint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> INT_MAX"
          "(2::nat) ^ unat (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) < 2147483648"
          unfolding c_def[symmetric] using xd[OF et c29] e5 by (simp_all add: uint_nat INT_MAX_def)
      qed
      have c29n: "nat code < 30"
        using cc by simp
      have ht: "heap_w32 t = heap_w32 s" "IS_VALID(32 word) t = IS_VALID(32 word) s"
        unfolding q(4) by simp_all
      have et1: "etabs_ok (base_dist_''_update (\<lambda>a. Arrays.update a (nat code) (word_of_int len)) t)"
        using et unfolding q(4) by (simp add: etabs_ok_def etab_def)
      have lenl: "len < 2 ^ 31"
        using q(3) dsum_le[of c] cc by simp
      define B' where "B' = Arrays.update B c (word_of_int len :: 32 signed word)"
      have B': "\<forall>c' < nat (code + 1). sint (B'.[c']) = int (dsum c')"
      proof (intro allI impI)
        fix c' :: nat
        assume a: "c' < nat (code + 1)"
        show "sint (B'.[c']) = int (dsum c')"
        proof (cases "c' = c")
          case True
          then show ?thesis
          proof -
            have sv: "sint (word_of_int len :: 32 signed word) = len"
              using l0 lenl by (rule sint_of_int_small)
            show ?thesis
              unfolding B'_def using True cc sv q(3) by (simp add: cn)
          qed
        next
          case False
          then have "c' < c" "c \<noteq> c'"
            using a cc by simp_all
          then show ?thesis
            unfolding B'_def using q(6) cc by (simp add: cn)
        qed
      qed
      note L = dc_inner1[OF q(1) c1 l0 l2 et1]
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
              using xs q(1) c29n xd_ball[OF et] ht apply simp_all
        apply (rule runs_to_weaken[OF L])
        apply clarsimp
        subgoal premises r for A2
        proof -
          have A2: "\<forall>i < 512. unat (A2.[i]) = (if nat len \<le> i \<and> i < nat len + 2 ^ (dist_extra ! nat code) then nat code
              else unat (A.[i]))"
            using r bl(2) by simp
          have A2': "\<forall>i < 512. i < dsum (nat (code + 1)) \<longrightarrow> unat (A2.[i]) = dc0 i"
          proof (intro allI impI)
            fix i :: nat
            assume i: "i < 512" "i < dsum (nat (code + 1))"
            show "unat (A2.[i]) = dc0 i"
            proof (cases "dsum c \<le> i")
              case True
              have "dc0 i = c"
                by (rule dc0_range) (use cc True i in \<open>simp_all add: dsum_Suc\<close>)
              then show ?thesis
                using A2 i True cc q(3) by (simp add: dsum_Suc cn)
            next
              case False
              then show ?thesis
                using A2 i q(3) q(5) by (simp add: cn)
            qed
          qed
          have lenS: "len + 2 ^ (dist_extra ! nat code) = int (dsum (nat (code + 1)))"
            unfolding q(3) cc(3) dsum_Suc c_def by simp
          have "J (code + 1, int (dsum (nat (code + 1))))
              (dist_code_''_update (\<lambda>_. A2) (base_dist_''_update (\<lambda>_. B') s))"
            by (rule J_intro) (use q(1) c1 A2' B' in simp_all)
          moreover have "nat (16 - (code + 1)) < nat (16 - code)"
            using c1 by simp
          ultimately show ?thesis
            unfolding lenS q(4) B'_def c_def by (simp add: comp_def)
        qed
        done
    qed
    done
qed


end

definition dsum2 :: "nat \<Rightarrow> nat" where
  "dsum2 c = 2 + sum_list (map (\<lambda>j. 2 ^ (dist_extra ! j - 7)) [16..<c])"

definition dc1 :: "nat \<Rightarrow> nat" where
  "dc1 x = last (filter (\<lambda>c. dsum2 c \<le> x) [16..<30])"

lemma dsum2_16: "dsum2 16 = 2"
  by (simp add: dsum2_def)

lemma dsum2_Suc: "16 \<le> c \<Longrightarrow> dsum2 (Suc c) = dsum2 c + 2 ^ (dist_extra ! c - 7)"
  by (simp add: dsum2_def)

lemma dsum2_le:
  assumes "16 \<le> c" "c \<le> 30"
  shows "dsum2 c \<le> 256"
proof -
  have "c \<in> set [16..<31]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  moreover have "\<forall>c \<in> set [16..<31]. dsum2 c \<le> 256"
    by eval
  ultimately show ?thesis
    by blast
qed

lemma dsum2_ge: "16 \<le> c \<Longrightarrow> 2 \<le> dsum2 c"
  by (simp add: dsum2_def)

lemma dsum2_30: "dsum2 30 = 256"
  by eval

lemma dsum2_base:
  assumes "16 \<le> c" "c < 30"
  shows "dsum2 c * 128 + 1 = dist_base ! c"
proof -
  have "c \<in> set [16..<30]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  moreover have "\<forall>c \<in> set [16..<30]. dsum2 c * 128 + 1 = dist_base ! c"
    by eval
  ultimately show ?thesis
    by blast
qed

lemma dc1_range:
  assumes "16 \<le> c" "c < 30" "dsum2 c \<le> x" "x < dsum2 (Suc c)"
  shows "dc1 x = c"
proof -
  have "c \<in> set [16..<30]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  moreover have "x \<in> set [dsum2 c..<dsum2 (Suc c)]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  moreover have "\<forall>c \<in> set [16..<30]. \<forall>x \<in> set [dsum2 c..<dsum2 (Suc c)]. dc1 x = c"
    by eval
  ultimately show ?thesis
    by blast
qed

lemma dc1_dist_code:
  assumes "256 \<le> d" "d < 32768"
  shows "dc1 (d div 128) = dist_code (d + 1)"
proof -
  have "d \<in> set [256..<32768]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  moreover have "\<forall>d \<in> set [256..<32768]. dc1 (d div 128) = dist_code (d + 1)"
    by eval
  ultimately show ?thesis
    by blast
qed

lemma dist_extra_ge7:
  assumes "16 \<le> c" "c < 30"
  shows "7 \<le> dist_extra ! c"
proof -
  have "c \<in> set [16..<30]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  moreover have "\<forall>c \<in> set [16..<30]. 7 \<le> dist_extra ! c"
    by eval
  ultimately show ?thesis
    by blast
qed

lemma sint_shl7: "0 \<le> d \<Longrightarrow> d < 2 ^ 24 \<Longrightarrow> sint (word_of_int d << 7 :: 32 signed word) = d * 128"
proof -
  assume d: "0 \<le> d" "d < 2 ^ 24"
  have "(word_of_int d << 7 :: 32 signed word) = of_int (d * 128)"
    by (simp add: shiftl_t2n mult.commute)
  show ?thesis
    unfolding \<open>_ = of_int (d * 128)\<close> by (rule sint_of_int_small) (use d in simp_all)
qed

lemma sint_256_shr7: "sint (word_of_int 256 >> 7 :: 32 signed word) = 2"
  by eval

context gzip_all_global_addresses
begin

lemma xd7:
  assumes et: "etabs_ok s" and c: "16 \<le> c" "c < 30"
  shows "unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))) - 7) = dist_extra ! c - 7"
    "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))) = int (dist_extra ! c)"
proof -
  define h where "h = heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))"
  have a: "unat h = dist_extra ! c" "7 \<le> dist_extra ! c" "dist_extra ! c \<le> 13"
    unfolding h_def using xd(2)[OF et c(2)] dist_extra_ge7[OF c] dist_extra_le13[OF c(2)] by simp_all
  have hn: "h = of_nat (dist_extra ! c)"
    unfolding a(1)[symmetric] by simp
  have "UCAST(32 \<rightarrow> 32 signed) h - 7 = of_nat (dist_extra ! c - 7)"
    unfolding hn using a(2) by (simp add: ucast_of_nat of_nat_diff)
  then show "unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))) - 7) = dist_extra ! c - 7"
    unfolding h_def[symmetric] using a(3) by (simp add: unat_of_nat)
  have "h = of_int (int (dist_extra ! c))"
    unfolding hn by simp
  then show "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate c CHR ''1'']))) = int (dist_extra ! c)"
    unfolding h_def[symmetric] using a(3) by (simp only:) (subst sint_of_int_eq, simp_all)
qed

lemma dc_inner2:
  fixes s :: lifted_globals and code d0 :: int
  assumes c: "16 \<le> code" "code < 30" and l: "0 \<le> d0" "d0 + 2 ^ (dist_extra ! nat code - 7) \<le> 256"
    and et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(dist, n) s. n < sint ((2 :: 32 signed word) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7)))
      (\<lambda>(dist, n). do {
          guard (\<lambda>s. dist < 256);
          guard (\<lambda>s. 0 \<le> 256 + dist);
          modify (dist_code_''_update (\<lambda>a. Arrays.update a (unat (0x100 + word_of_int dist :: 32 signed word))
            (SCAST(32 signed \<rightarrow> 8) (word_of_int code))));
          guard (\<lambda>s. 0 \<le> 2147483649 + n);
          guard (\<lambda>s. n < INT_MAX);
          guard (\<lambda>s. 7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))));
          guard (\<lambda>s. (2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648);
          guard (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654);
          return (dist + 1, n + 1)
        }) (d0, 0) :: (int \<times> int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (d0 + 2 ^ (dist_extra ! nat code - 7), 2 ^ (dist_extra ! nat code - 7)) \<and>
      (\<exists>A. t = dist_code_''_update (\<lambda>_. A) s \<and>
        (\<forall>i < 512. unat (A.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + 2 ^ (dist_extra ! nat code - 7)
           then nat code else unat (dist_code_'' s.[i]))))\<rbrace>"
proof -
  define e where "e = dist_extra ! nat code - 7"
  have c30: "16 \<le> nat code" "nat code < 30"
    using c by simp_all
  have e6: "e \<le> 6"
    unfolding e_def using dist_extra_le13[OF c30(2)] by simp
  have p32: "(2 :: int) ^ e \<le> 64"
    using power_increasing[of e 6 "2::int"] e6 by simp
  have E: "sint ((2 :: 32 signed word) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7)) = 2 ^ e"
    unfolding xd7(1)[OF et c30] e_def[symmetric] using e6 by (simp add: sint_pow2)
  have G: "7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))" "(2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648"
      "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654"
  proof -
    have p6: "(2::nat) ^ e \<le> 64"
      using power_increasing[of e 6 "2::nat"] e6 by simp
    show "7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))" "(2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648"
      "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654"
      unfolding xd7[OF et c30] e_def[symmetric] using p6 dist_extra_ge7[OF c30] dist_extra_le13[OF c30(2)] by simp_all
  qed
  have vc: "unat (SCAST(32 signed \<rightarrow> 8) (word_of_int code)) = nat code"
    using c by (simp add: unat_scast_small)
  define I where "I = (\<lambda>(len :: int, n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> 2 ^ e \<and> len = d0 + n \<and>
      (\<exists>A. t = dist_code_''_update (\<lambda>_. A) s \<and>
        (\<forall>i < 512. unat (A.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + nat n then nat code
           else unat (dist_code_'' s.[i])))))"
  have I_intro: "I (d0 + n, n) (dist_code_''_update (\<lambda>_. A) s)"
    if "0 \<le> n" "n \<le> 2 ^ e" "\<forall>i < 512. unat (A.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + nat n then nat code
           else unat (dist_code_'' s.[i]))"
    for n A
    unfolding I_def prod.case using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>((len :: int, n :: int), t :: lifted_globals). nat (2 ^ e - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I (d0 + 0, 0) (dist_code_''_update (\<lambda>_. dist_code_'' s) s)"
        by (rule I_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for v t
    proof -
      obtain len n where v: "v = (len, n)"
        by (cases v)
      obtain A where q: "0 \<le> n" "n \<le> 2 ^ e" "len = d0 + n" "t = dist_code_''_update (\<lambda>_. A) s"
          "\<forall>i < 512. unat (A.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + nat n then nat code
             else unat (dist_code_'' s.[i]))"
        using p(2) unfolding v I_def prod.case by blast
      have c1: "\<not> n < 2 ^ e"
        using p(1) E unfolding v prod.case q(4) by simp
      have ne: "n = 2 ^ e"
        using c1 q(2) by simp
      have nn: "nat n = 2 ^ e"
        unfolding ne by (simp add: nat_power_eq)
      show ?thesis
        unfolding v q(3) ne e_def[symmetric] using q(4) q(5)[unfolded nn] by blast
    qed
    subgoal premises p for v t
    proof -
      obtain len n where v: "v = (len, n)"
        by (cases v)
      obtain A where q: "0 \<le> n" "n \<le> 2 ^ e" "len = d0 + n" "t = dist_code_''_update (\<lambda>_. A) s"
          "\<forall>i < 512. unat (A.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + nat n then nat code
             else unat (dist_code_'' s.[i]))"
        using p(2) unfolding v I_def prod.case by blast
      have c1: "n < 2 ^ e"
        using p(1) E unfolding v prod.case q(4) by simp
      have l2: "d0 + 2 ^ e \<le> 256"
        using l(2) unfolding e_def .
      have k: "nat len = nat d0 + nat n" "256 + nat len < 512" "len < 256" "0 \<le> 256 + len" "0 \<le> len"
        using q(1,3) c1 l(1) l2 by simp_all
      have idx: "unat (0x100 + word_of_int len :: 32 signed word) = 256 + nat len"
      proof -
        have e: "(0x100 + word_of_int len :: 32 signed word) = of_int (256 + len)"
          by simp
        show ?thesis
          unfolding e using k unat_of_int_small[where 'a = "32 signed" and x = "256 + len"]
          by (simp add: nat_add_distrib)
      qed
      have nn: "nat (n + 1) = Suc (nat n)"
        using q(1) by simp
      define A' where "A' = Arrays.update A (256 + nat len) (SCAST(32 signed \<rightarrow> 8) (word_of_int code))"
      have A': "\<forall>i < 512. unat (A'.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + nat (n + 1) then nat code
             else unat (dist_code_'' s.[i]))"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 512"
        show "unat (A'.[i]) = (if 256 + nat d0 \<le> i \<and> i < 256 + nat d0 + nat (n + 1) then nat code
             else unat (dist_code_'' s.[i]))"
        proof (cases "i = 256 + nat len")
          case True
          then show ?thesis
            unfolding A'_def using k vc nn by simp
        next
          case False
          have "A'.[i] = A.[i]"
            unfolding A'_def using i False by simp
          then show ?thesis
            using q(5) i k nn False by simp
        qed
      qed
      have I': "I (len + 1, n + 1) (dist_code_''_update (\<lambda>_. A') s)"
      proof -
        have "I (d0 + (n + 1), n + 1) (dist_code_''_update (\<lambda>_. A') s)"
          by (rule I_intro) (use q(1) c1 A' in simp_all)
        then show ?thesis
          using q(3) by (simp add: algebra_simps)
      qed
      have meas: "nat (2 ^ e - (n + 1)) < nat (2 ^ e - n)"
        using c1 by simp
      have g: "0 \<le> 2147483649 + n" "n < INT_MAX"
        using q(1) c1 p32 by (simp_all add: INT_MAX_def)
      show ?thesis
        unfolding v prod.case q(4)
        apply runs_to_vcg
        using I' meas g k G unfolding A'_def idx by (simp_all add: comp_def)
    qed
    done
qed


lemma dc_outer2:
  fixes s :: lifted_globals
  assumes et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(code, dist) s. code < 30)
      (\<lambda>(code, dist). do {
          guard (\<lambda>s. 0 \<le> code);
          guard (\<lambda>s. nat dist < 16777216);
          guard (\<lambda>s. 0 \<le> dist);
          modify (base_dist_''_update (\<lambda>a. Arrays.update a (nat code) (word_of_int dist << 7)));
          guard (\<lambda>s. nat code < 30);
          guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])));
          guard (\<lambda>s. 7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))));
          guard (\<lambda>s. (2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648);
          guard (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654);
          guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
          (dist, n) \<leftarrow> whileLoop (\<lambda>(dist, n) s. n < sint ((2 :: 32 signed word) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7)))
            (\<lambda>(dist, n). do {
                guard (\<lambda>s. dist < 256);
                guard (\<lambda>s. 0 \<le> 256 + dist);
                modify (dist_code_''_update (\<lambda>a. Arrays.update a (unat (0x100 + word_of_int dist :: 32 signed word))
                  (SCAST(32 signed \<rightarrow> 8) (word_of_int code))));
                guard (\<lambda>s. 0 \<le> 2147483649 + n);
                guard (\<lambda>s. n < INT_MAX);
                guard (\<lambda>s. 7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))));
                guard (\<lambda>s. (2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648);
                guard (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654);
                return (dist + 1, n + 1)
              }) (dist, 0);
          return (code + 1, dist)
        }) (16, 2) :: (int \<times> int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (30, 256) \<and> (\<exists>A B. t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s) \<and>
       (\<forall>i < 512. unat (A.[i]) = (if 258 \<le> i then dc1 (i - 256) else unat (dist_code_'' s.[i]))) \<and>
       (\<forall>c < 30. sint (B.[c]) = (if 16 \<le> c then int (dsum2 c * 128) else sint (base_dist_'' s.[c]))))\<rbrace>"
proof -
  define J where "J = (\<lambda>(code :: int, d :: int) (t :: lifted_globals). 16 \<le> code \<and> code \<le> 30 \<and>
      d = int (dsum2 (nat code)) \<and>
      (\<exists>A B. t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s) \<and>
        (\<forall>i < 512. unat (A.[i]) = (if 258 \<le> i \<and> i < 256 + dsum2 (nat code) then dc1 (i - 256)
           else unat (dist_code_'' s.[i]))) \<and>
        (\<forall>c < 30. sint (B.[c]) = (if 16 \<le> c \<and> c < nat code then int (dsum2 c * 128)
           else sint (base_dist_'' s.[c])))))"
  have J_intro: "J (code, int (dsum2 (nat code))) (dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s))"
    if "16 \<le> code" "code \<le> 30"
      "\<forall>i < 512. unat (A.[i]) = (if 258 \<le> i \<and> i < 256 + dsum2 (nat code) then dc1 (i - 256)
           else unat (dist_code_'' s.[i]))"
      "\<forall>c < 30. sint (B.[c]) = (if 16 \<le> c \<and> c < nat code then int (dsum2 c * 128)
           else sint (base_dist_'' s.[c]))"
    for code A B
    unfolding J_def prod.case using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = J and
          R = "measure (\<lambda>((code :: int, d :: int), t :: lifted_globals). nat (30 - code))"])
    subgoal by simp
    subgoal
    proof -
      have "J (16, int (dsum2 (nat 16))) (dist_code_''_update (\<lambda>_. dist_code_'' s)
          (base_dist_''_update (\<lambda>_. base_dist_'' s) s))"
        by (rule J_intro) (simp_all add: dsum2_16)
      then show ?thesis
        by (simp add: dsum2_16)
    qed
    subgoal premises p for v t
    proof -
      obtain code d where v: "v = (code, d)"
        by (cases v)
      have c1: "\<not> code < 30"
        using p(1) unfolding v prod.case .
      obtain A B where q: "16 \<le> code" "code \<le> 30" "d = int (dsum2 (nat code))"
          "t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s)"
          "\<forall>i < 512. unat (A.[i]) = (if 258 \<le> i \<and> i < 256 + dsum2 (nat code) then dc1 (i - 256)
             else unat (dist_code_'' s.[i]))"
          "\<forall>c < 30. sint (B.[c]) = (if 16 \<le> c \<and> c < nat code then int (dsum2 c * 128)
             else sint (base_dist_'' s.[c]))"
        using p(2) unfolding v J_def prod.case by blast
      have ce: "code = 30"
        using c1 q(2) by simp
      have cn: "nat code = 30"
        unfolding ce by simp
      have A: "\<forall>i < 512. unat (A.[i]) = (if 258 \<le> i then dc1 (i - 256) else unat (dist_code_'' s.[i]))"
        using q(5) unfolding cn dsum2_30 by auto
      have B: "\<forall>c < 30. sint (B.[c]) = (if 16 \<le> c then int (dsum2 c * 128) else sint (base_dist_'' s.[c]))"
        using q(6) unfolding cn by auto
      have dv: "d = 256"
        using q(3) cn dsum2_30 by simp
      show ?thesis
        unfolding v dv ce using q(4) A B by blast
    qed
    subgoal premises p for v t
    proof -
      obtain code d where v: "v = (code, d)"
        by (cases v)
      have c1: "code < 30"
        using p(1) unfolding v prod.case .
      obtain A B where q: "16 \<le> code" "code \<le> 30" "d = int (dsum2 (nat code))"
          "t = dist_code_''_update (\<lambda>_. A) (base_dist_''_update (\<lambda>_. B) s)"
          "\<forall>i < 512. unat (A.[i]) = (if 258 \<le> i \<and> i < 256 + dsum2 (nat code) then dc1 (i - 256)
             else unat (dist_code_'' s.[i]))"
          "\<forall>c < 30. sint (B.[c]) = (if 16 \<le> c \<and> c < nat code then int (dsum2 c * 128)
             else sint (base_dist_'' s.[c]))"
        using p(2) unfolding v J_def prod.case by blast
      define c where "c = nat code"
      have cn: "nat code = c"
        unfolding c_def ..
      have cc: "16 \<le> c" "c < 30" "code = int c" "nat (code + 1) = Suc c"
        using q(1) c1 unfolding c_def by simp_all
      have ds: "dsum2 (Suc c) \<le> 256" "2 \<le> dsum2 c"
        using dsum2_le[of "Suc c"] dsum2_ge[of c] cc by simp_all
      have l2: "d + 2 ^ (dist_extra ! nat code - 7) \<le> 256"
      proof -
        have "int (dsum2 c + 2 ^ (dist_extra ! c - 7)) \<le> int 256"
          using ds(1) unfolding dsum2_Suc[OF cc(1)] by (simp only: of_nat_le_iff)
        then show ?thesis
          unfolding q(3) cn by simp
      qed
      have l0: "0 \<le> d"
        unfolding q(3) by simp
      have dl: "d < 2 ^ 24"
        using q(3) ds dsum2_le[of c] cc by (simp add: cn)
      have bl: "dist_code_'' t = A"
        unfolding q(4) by simp
      have c29n: "nat code < 30"
        using cc by simp
      have c30: "16 \<le> c" "c < 30"
        using cc by simp_all
      have xs: "IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))"
          "7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))" "(2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648"
          "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654"
      proof -
        have e13: "dist_extra ! c \<le> 13" "7 \<le> dist_extra ! c"
          using dist_extra_le13[OF c30(2)] dist_extra_ge7[OF c30] by simp_all
        have "(2::nat) ^ (dist_extra ! c - 7) \<le> 2 ^ 6"
          using power_increasing[of "dist_extra ! c - 7" 6 "2::nat"] e13 by simp
        then show "IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))"
          "7 \<le> sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1''])))" "(2::nat) ^ unat (UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) - 7) < 2147483648"
          "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat code) CHR ''1'']))) \<le> 2147483654"
          unfolding cn xd7[OF et c30] using xd(1)[OF et c30(2)] e13 by simp_all
      qed
      have ht: "heap_w32 t = heap_w32 s" "IS_VALID(32 word) t = IS_VALID(32 word) s"
        unfolding q(4) by simp_all
      have et1: "etabs_ok (base_dist_''_update (\<lambda>a. Arrays.update a (nat code) (word_of_int d << 7)) t)"
        using et unfolding q(4) by (simp add: etabs_ok_def etab_def)
      define B' where "B' = Arrays.update B c (word_of_int d << 7 :: 32 signed word)"
      have sv: "sint (word_of_int d << 7 :: 32 signed word) = d * 128"
        using l0 dl by (rule sint_shl7)
      have B': "\<forall>c' < 30. sint (B'.[c']) = (if 16 \<le> c' \<and> c' < nat (code + 1) then int (dsum2 c' * 128)
          else sint (base_dist_'' s.[c']))"
      proof (intro allI impI)
        fix c' :: nat
        assume a: "c' < 30"
        show "sint (B'.[c']) = (if 16 \<le> c' \<and> c' < nat (code + 1) then int (dsum2 c' * 128)
          else sint (base_dist_'' s.[c']))"
        proof (cases "c' = c")
          case True
          then show ?thesis
            unfolding B'_def using cc sv q(3) by (simp add: cn)
        next
          case False
          then have "B'.[c'] = B.[c']" "c \<noteq> c'"
            unfolding B'_def using a by simp_all
          then show ?thesis
            using q(6) a cc False by (simp add: cn less_Suc_eq)
        qed
      qed
      note L = dc_inner2[OF q(1) c1 l0 l2 et1]
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
                 using xs q(1) l0 dl c29n xd_ball[OF et] ht apply simp_all
        apply (rule runs_to_weaken[OF L])
        apply clarsimp
        subgoal premises r for A2
        proof -
          have A2: "\<forall>i < 512. unat (A2.[i]) = (if 256 + nat d \<le> i \<and> i < 256 + nat d + 2 ^ (dist_extra ! nat code - 7)
              then nat code else unat (A.[i]))"
            using r bl by simp
          have A2': "\<forall>i < 512. unat (A2.[i]) = (if 258 \<le> i \<and> i < 256 + dsum2 (nat (code + 1)) then dc1 (i - 256)
             else unat (dist_code_'' s.[i]))"
          proof (intro allI impI)
            fix i :: nat
            assume i: "i < 512"
            show "unat (A2.[i]) = (if 258 \<le> i \<and> i < 256 + dsum2 (nat (code + 1)) then dc1 (i - 256)
             else unat (dist_code_'' s.[i]))"
            proof (cases "256 + dsum2 c \<le> i \<and> i < 256 + dsum2 (Suc c)")
              case True
              have "dc1 (i - 256) = c"
                by (rule dc1_range) (use cc True in linarith)+
              then show ?thesis
                using A2 i True cc q(3) ds by (simp add: dsum2_Suc cn)
            next
              case False
              then show ?thesis
                using A2 i q(3) q(5) cc ds by (auto simp: dsum2_Suc cn)
            qed
          qed
          have dS: "d + 2 ^ (dist_extra ! nat code - 7) = int (dsum2 (nat (code + 1)))"
            unfolding q(3) cc(4) cn dsum2_Suc[OF cc(1)] by simp
          have "J (code + 1, int (dsum2 (nat (code + 1))))
              (dist_code_''_update (\<lambda>_. A2) (base_dist_''_update (\<lambda>_. B') s))"
            by (rule J_intro) (use q(1) c1 A2' B' in simp_all)
          moreover have "nat (30 - (code + 1)) < nat (30 - code)"
            using c1 by simp
          ultimately show ?thesis
            unfolding dS q(4) B'_def c_def by (simp add: comp_def)
        qed
        done
    qed
    done
qed


subsection \<open>The static trees\<close>

lemma blz_loop:
  fixes s :: lifted_globals
  shows "(whileLoop (\<lambda>bits s. bits \<le> 15)
      (\<lambda>bits. do {
          guard (\<lambda>s. 0 \<le> bits);
          modify (bl_count_''_update (\<lambda>a. Arrays.update a (nat bits) 0));
          return (bits + 1)
        }) 0 :: (int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result 16 \<and> (\<exists>C. t = bl_count_''_update (\<lambda>_. C) s \<and> (\<forall>b < 16. C.[b] = 0))\<rbrace>"
proof -
  define I where "I = (\<lambda>(k :: int) (t :: lifted_globals). 0 \<le> k \<and> k \<le> 16 \<and>
      (\<exists>C. t = bl_count_''_update (\<lambda>_. C) s \<and> (\<forall>b < nat k. C.[b] = 0)))"
  have I_intro: "I k (bl_count_''_update (\<lambda>_. C) s)" if "0 \<le> k" "k \<le> 16" "\<forall>b < nat k. C.[b] = 0" for k C
    unfolding I_def using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(k :: int, t :: lifted_globals). nat (16 - k))"])
    subgoal by simp
    subgoal
    proof -
      have "I 0 (bl_count_''_update (\<lambda>_. bl_count_'' s) s)"
        by (rule I_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for k t
    proof -
      obtain C where q: "0 \<le> k" "k \<le> 16" "t = bl_count_''_update (\<lambda>_. C) s" "\<forall>b < nat k. C.[b] = 0"
        using p(2) unfolding I_def by blast
      have k: "k = 16"
        using p(1) q(2) by simp
      show ?thesis
        using q(3) q(4) unfolding k by auto
    qed
    subgoal premises p for k t
    proof -
      obtain C where q: "0 \<le> k" "k \<le> 16" "t = bl_count_''_update (\<lambda>_. C) s" "\<forall>b < nat k. C.[b] = 0"
        using p(2) unfolding I_def by blast
      have k15: "k \<le> 15"
        using p(1) by simp
      have nk: "nat (k + 1) = Suc (nat k)" "nat k < 16"
        using q(1) k15 by simp_all
      have C': "\<forall>b < nat (k + 1). (Arrays.update C (nat k) 0).[b] = 0"
        using q(4) nk by (auto simp: less_Suc_eq)
      have I': "I (k + 1) (bl_count_''_update (\<lambda>_. Arrays.update C (nat k) 0) s)"
        by (rule I_intro) (use q(1) k15 C' in simp_all)
      have meas: "nat (16 - (k + 1)) < nat (16 - k)"
        using k15 by simp
      show ?thesis
        unfolding q(3)
        apply runs_to_vcg
        using I' meas q(1) by (simp_all add: comp_def)
    qed
    done
qed

lemma st_loop:
  fixes s :: lifted_globals and lo hi :: int and v :: "16 word" and b :: nat
  assumes r: "0 \<le> lo" "lo \<le> hi + 1" "hi < 288" and b: "b < 16"
    and bc: "unat (bl_count_'' s.[b]) + nat (hi + 1 - lo) < 2 ^ 16"
  shows "(whileLoop (\<lambda>n s. n \<le> hi)
      (\<lambda>n. do {
          guard (\<lambda>s. 0 \<le> 634 + n);
          modify (trees_''_update (fupdate (unat (0x27A + word_of_int n :: 32 signed word)) (Len_update (\<lambda>a. v))));
          guard (\<lambda>s. uint (bl_count_'' s.[b]) < INT_MAX);
          modify (bl_count_''_update (fupdate b (\<lambda>v. v + 1)));
          return (n + 1)
        }) lo :: (int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (hi + 1) \<and> (\<exists>T C. t = bl_count_''_update (\<lambda>_. C) (trees_''_update (\<lambda>_. T) s) \<and>
       (\<forall>i < 991. T.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat (hi + 1) then Len_update (\<lambda>a. v) (trees_'' s.[i])
          else trees_'' s.[i])) \<and>
       unat (C.[b]) = unat (bl_count_'' s.[b]) + nat (hi + 1 - lo) \<and>
       (\<forall>b' < 16. b' \<noteq> b \<longrightarrow> C.[b'] = bl_count_'' s.[b']))\<rbrace>"
proof -
  define I where "I = (\<lambda>(n :: int) (t :: lifted_globals). lo \<le> n \<and> n \<le> hi + 1 \<and>
      (\<exists>T C. t = bl_count_''_update (\<lambda>_. C) (trees_''_update (\<lambda>_. T) s) \<and>
       (\<forall>i < 991. T.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat n then Len_update (\<lambda>a. v) (trees_'' s.[i])
          else trees_'' s.[i])) \<and>
       unat (C.[b]) = unat (bl_count_'' s.[b]) + nat (n - lo) \<and>
       (\<forall>b' < 16. b' \<noteq> b \<longrightarrow> C.[b'] = bl_count_'' s.[b'])))"
  have I_intro: "I n (bl_count_''_update (\<lambda>_. C) (trees_''_update (\<lambda>_. T) s))"
    if "lo \<le> n" "n \<le> hi + 1"
      "\<forall>i < 991. T.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat n then Len_update (\<lambda>a. v) (trees_'' s.[i])
          else trees_'' s.[i])"
      "unat (C.[b]) = unat (bl_count_'' s.[b]) + nat (n - lo)"
      "\<forall>b' < 16. b' \<noteq> b \<longrightarrow> C.[b'] = bl_count_'' s.[b']"
    for n T C
    unfolding I_def using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: int, t :: lifted_globals). nat (hi + 1 - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I lo (bl_count_''_update (\<lambda>_. bl_count_'' s) (trees_''_update (\<lambda>_. trees_'' s) s))"
        by (rule I_intro) (use r in auto)
      then show ?thesis
        by simp
    qed
    subgoal premises p for n t
    proof -
      obtain T C where q: "lo \<le> n" "n \<le> hi + 1" "t = bl_count_''_update (\<lambda>_. C) (trees_''_update (\<lambda>_. T) s)"
          "\<forall>i < 991. T.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat n then Len_update (\<lambda>a. v) (trees_'' s.[i])
            else trees_'' s.[i])"
          "unat (C.[b]) = unat (bl_count_'' s.[b]) + nat (n - lo)"
          "\<forall>b' < 16. b' \<noteq> b \<longrightarrow> C.[b'] = bl_count_'' s.[b']"
        using p(2) unfolding I_def by blast
      have n: "n = hi + 1"
        using p(1) q(2) by simp
      show ?thesis
        using q(3-6) unfolding n by blast
    qed
    subgoal premises p for n t
    proof -
      obtain T C where q: "lo \<le> n" "n \<le> hi + 1" "t = bl_count_''_update (\<lambda>_. C) (trees_''_update (\<lambda>_. T) s)"
          "\<forall>i < 991. T.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat n then Len_update (\<lambda>a. v) (trees_'' s.[i])
            else trees_'' s.[i])"
          "unat (C.[b]) = unat (bl_count_'' s.[b]) + nat (n - lo)"
          "\<forall>b' < 16. b' \<noteq> b \<longrightarrow> C.[b'] = bl_count_'' s.[b']"
        using p(2) unfolding I_def by blast
      have nh: "n \<le> hi"
        using p(1) by simp
      have k: "nat (n + 1) = Suc (nat n)" "634 + nat n < 991" "0 \<le> n" "nat (n + 1 - lo) = Suc (nat (n - lo))"
        using q(1) nh r by simp_all
      have idx: "unat (0x27A + word_of_int n :: 32 signed word) = 634 + nat n"
      proof -
        have e: "(0x27A + word_of_int n :: 32 signed word) = of_int (634 + n)"
          by simp
        show ?thesis
          unfolding e using k nh r unat_of_int_small[where 'a = "32 signed" and x = "634 + n"]
          by (simp add: nat_add_distrib)
      qed
      have cb: "unat (C.[b]) < 2 ^ 16 - 1"
        using q(5) bc nh q(1) by simp
      have inc: "unat (C.[b] + 1) = unat (C.[b]) + 1"
      proof -
        have "unat (C.[b] + 1) = unat (C.[b]) + unat (1 :: 16 word)"
          by (rule unat_add_lem[THEN iffD1]) (use cb in simp)
        then show ?thesis
          by simp
      qed
      have gu: "uint (C.[b]) < INT_MAX"
      proof -
        have "int (unat (C.[b])) < int (2 ^ 16)"
          using cb by (simp only: of_nat_less_iff)
        then show ?thesis
          by (simp add: INT_MAX_def)
      qed
      define T' where "T' = fupdate (634 + nat n) (Len_update (\<lambda>a. v)) T"
      define C' where "C' = fupdate b (\<lambda>v. v + 1) C"
      have T': "\<forall>i < 991. T'.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat (n + 1) then Len_update (\<lambda>a. v) (trees_'' s.[i])
            else trees_'' s.[i])"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 991"
        show "T'.[i] = (if 634 + nat lo \<le> i \<and> i < 634 + nat (n + 1) then Len_update (\<lambda>a. v) (trees_'' s.[i])
            else trees_'' s.[i])"
        proof (cases "i = 634 + nat n")
          case True
          have "T.[i] = trees_'' s.[i]"
            using q(4) i True by simp
          then show ?thesis
          proof -
            have "nat lo \<le> nat n"
              using q(1) by simp
            then show ?thesis
              unfolding T'_def using True k q(1) r \<open>T.[i] = _\<close> by (simp add: arr_fupdate_same)
          qed
        next
          case False
          then have "T'.[i] = T.[i]"
            unfolding T'_def using i by (simp add: arr_fupdate_other)
          then show ?thesis
            using q(4) i k False by auto
        qed
      qed
      have C'b: "unat (C'.[b]) = unat (bl_count_'' s.[b]) + nat (n + 1 - lo)"
        unfolding C'_def using b inc q(5) k by (simp add: arr_fupdate_same)
      have C'o: "\<forall>b' < 16. b' \<noteq> b \<longrightarrow> C'.[b'] = bl_count_'' s.[b']"
        unfolding C'_def using q(6) by (simp add: arr_fupdate_other)
      have I0: "I (n + 1) (bl_count_''_update (\<lambda>_. C') (trees_''_update (\<lambda>_. T') s))"
        by (rule I_intro) (use q(1) nh T' C'b C'o in simp_all)
      have st: "bl_count_''_update (fupdate b (\<lambda>v. v + 1)) (trees_''_update (fupdate (634 + nat n) (Len_update (\<lambda>a. v))) t) =
          bl_count_''_update (\<lambda>_. C') (trees_''_update (\<lambda>_. T') s)"
        unfolding q(3) T'_def C'_def by (simp add: comp_def)
      have meas: "nat (hi + 1 - (n + 1)) < nat (hi + 1 - n)"
        using nh by simp
      have bt: "bl_count_'' (trees_''_update (fupdate (634 + nat n) (Len_update (\<lambda>a. v))) t) = C"
        unfolding q(3) by simp
      show ?thesis
        apply runs_to_vcg
        using I0 meas k gu bt unfolding idx st[symmetric] by simp_all
    qed
    done
qed

lemma code_of_fixed_dist: "k < 30 \<Longrightarrow> code_of fixed_dist_lens k = k"
proof -
  have "\<forall>k \<in> set [0..<30]. code_of fixed_dist_lens k = k"
    by eval
  then show "k < 30 \<Longrightarrow> code_of fixed_dist_lens k = k"
    by simp
qed

lemma fixed_dist_nth: "k < 30 \<Longrightarrow> fixed_dist_lens ! k = 5"
  by (simp add: fixed_dist_lens_def del: replicate_numeral)

lemma sd_loop:
  fixes s :: lifted_globals
  shows "(whileLoop (\<lambda>n s. n < 30)
      (\<lambda>n. do {
          guard (\<lambda>s. 0 \<le> 922 + n);
          modify (trees_''_update (fupdate (unat (0x39A + word_of_int n :: 32 signed word)) (Len_update (\<lambda>a. 5))));
          r \<leftarrow> gets_the (bi_reverse' (word_of_int n) 5);
          modify (trees_''_update (fupdate (unat (0x39A + word_of_int n :: 32 signed word))
            (Code_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r))));
          return (n + 1)
        }) 0 :: (int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result 30 \<and> (\<exists>T. t = trees_''_update (\<lambda>_. T) s \<and>
       (\<forall>i < 991. (922 \<le> i \<and> i < 952 \<longrightarrow> unat (Len (T.[i])) = 5 \<and>
            code_ok fixed_dist_lens (i - 922) (Code (T.[i]))) \<and>
         (\<not> (922 \<le> i \<and> i < 952) \<longrightarrow> T.[i] = trees_'' s.[i])))\<rbrace>"
proof -
  define P where "P = (\<lambda>(m :: nat) (T :: ct_data_C[991]). \<forall>i < 991. (922 \<le> i \<and> i < 922 + m \<longrightarrow> unat (Len (T.[i])) = 5 \<and>
            code_ok fixed_dist_lens (i - 922) (Code (T.[i]))) \<and>
         (\<not> (922 \<le> i \<and> i < 922 + m) \<longrightarrow> T.[i] = trees_'' s.[i]))"
  define I where "I = (\<lambda>(n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> 30 \<and>
      (\<exists>T. t = trees_''_update (\<lambda>_. T) s \<and> P (nat n) T))"
  have I_intro: "I n (trees_''_update (\<lambda>_. T) s)" if "0 \<le> n" "n \<le> 30" "P (nat n) T" for n T
    unfolding I_def using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: int, t :: lifted_globals). nat (30 - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I 0 (trees_''_update (\<lambda>_. trees_'' s) s)"
        by (rule I_intro) (auto simp: P_def)
      then show ?thesis
        by simp
    qed
    subgoal premises p for n t
    proof -
      obtain T where q: "0 \<le> n" "n \<le> 30" "t = trees_''_update (\<lambda>_. T) s" "P (nat n) T"
        using p(2) unfolding I_def by blast
      have n: "n = 30"
        using p(1) q(2) by simp
      show ?thesis
        using q(3) q(4) unfolding n P_def by auto
    qed
    subgoal premises p for n t
    proof -
      obtain T where q: "0 \<le> n" "n \<le> 30" "t = trees_''_update (\<lambda>_. T) s" "P (nat n) T"
        using p(2) unfolding I_def by blast
      have n30: "n < 30"
        using p(1) by simp
      define k where "k = nat n"
      have k: "k < 30" "nat (n + 1) = Suc k" "922 + k < 991" "n = int k"
        using q(1) n30 unfolding k_def by simp_all
      have idx: "unat (0x39A + word_of_int n :: 32 signed word) = 922 + k"
      proof -
        have e: "(0x39A + word_of_int n :: 32 signed word) = of_int (922 + n)"
          by simp
        show ?thesis
          unfolding e using q(1) n30 unat_of_int_small[where 'a = "32 signed" and x = "922 + n"]
          by (simp add: nat_add_distrib k_def)
      qed
      have un: "unat (word_of_int n :: 32 word) = k"
        using q(1) n30 unat_of_int_small[where 'a = 32 and x = n] by (simp add: k_def)
      define T1 where "T1 = fupdate (922 + k) (Len_update (\<lambda>a. 5)) T"
      obtain r where br: "bi_reverse' (word_of_int n) 5 (trees_''_update (\<lambda>_. T1) s) = Some r"
          "lsb_bits 5 (unat r) = msb_bits 5 k" "unat r < 2 ^ 5"
        using bi_reverse'_correct[of 5 "word_of_int n :: 32 word" "trees_''_update (\<lambda>_. T1) s"] un by auto
      have r16: "unat r < 2 ^ 16"
        using br(3) by simp
      have cok: "code_ok fixed_dist_lens k (UCAST(32 \<rightarrow> 16) r)"
        unfolding code_ok_def using br(2,3) r16 k
        by (simp add: unat_ucast_32_16 fixed_dist_nth code_bits_msb code_of_fixed_dist)
      define T' where "T' = fupdate (922 + k) (Code_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r)) T1"
      have P': "P (Suc k) T'"
        unfolding P_def
      proof (intro allI impI conjI)
        fix i :: nat
        assume i: "i < 991"
        {
          assume a: "922 \<le> i \<and> i < 922 + Suc k"
          show "unat (Len (T'.[i])) = 5" "code_ok fixed_dist_lens (i - 922) (Code (T'.[i]))"
          proof -
            have "unat (Len (T'.[i])) = 5 \<and> code_ok fixed_dist_lens (i - 922) (Code (T'.[i]))"
            proof (cases "i = 922 + k")
              case True
              then show ?thesis
                unfolding T'_def T1_def using k cok by (simp add: arr_fupdate_same)
            next
              case False
              then have "T'.[i] = T.[i]" "922 \<le> i \<and> i < 922 + k"
                unfolding T'_def T1_def using i a by (simp_all add: arr_fupdate_other)
              then show ?thesis
                using q(4) i unfolding P_def k_def by simp
            qed
            then show "unat (Len (T'.[i])) = 5" "code_ok fixed_dist_lens (i - 922) (Code (T'.[i]))"
              by simp_all
          qed
        }
        assume a: "\<not> (922 \<le> i \<and> i < 922 + Suc k)"
        then have "T'.[i] = T.[i]" "\<not> (922 \<le> i \<and> i < 922 + k)"
          unfolding T'_def T1_def using i by (auto simp: arr_fupdate_other)
        then show "T'.[i] = trees_'' s.[i]"
          using q(4) i unfolding P_def k_def by simp
      qed
      have I0: "I (n + 1) (trees_''_update (\<lambda>_. T') s)"
        by (rule I_intro) (use q(1) n30 P' k in simp_all)
      have st: "trees_''_update (fupdate (922 + k) (Code_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r)))
          (trees_''_update (fupdate (922 + k) (Len_update (\<lambda>a. 5))) t) = trees_''_update (\<lambda>_. T') s"
        unfolding q(3) T'_def T1_def by (simp add: comp_def)
      have t1: "trees_''_update (fupdate (922 + k) (Len_update (\<lambda>a. 5))) t = trees_''_update (\<lambda>_. T1) s"
        unfolding q(3) T1_def by (simp add: comp_def)
      have meas: "nat (30 - (n + 1)) < nat (30 - n)"
        using n30 by simp
      show ?thesis
        apply runs_to_vcg
         using q(1) unfolding idx t1 apply simp
        using br(1) apply simp
        apply runs_to_vcg
        using I0 meas unfolding st[unfolded t1] by (simp_all add: comp_def T'_def[symmetric])
    qed
    done
qed


subsection \<open>\<open>init_block\<close>\<close>

lemma fz_loop0:
  fixes s :: lifted_globals
  shows "(whileLoop (\<lambda>n s. n < 286)
      (\<lambda>n. do {
          guard (\<lambda>s. 0 \<le> n);
          modify (trees_''_update (fupdate (nat n) (Freq_update (\<lambda>a. 0))));
          return (n + 1)
        }) 0 :: (int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result 286 \<and> (\<exists>T. t = trees_''_update (\<lambda>_. T) s \<and>
       (\<forall>i < 991. T.[i] = (if i < 286 then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])))\<rbrace>"
proof -
  define I where "I = (\<lambda>(n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> 286 \<and>
      (\<exists>T. t = trees_''_update (\<lambda>_. T) s \<and>
       (\<forall>i < 991. T.[i] = (if i < nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i]))))"
  have I_intro: "I n (trees_''_update (\<lambda>_. T) s)"
    if "0 \<le> n" "n \<le> 286" "\<forall>i < 991. T.[i] = (if i < nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
    for n T
    unfolding I_def using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: int, t :: lifted_globals). nat (286 - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I 0 (trees_''_update (\<lambda>_. trees_'' s) s)"
        by (rule I_intro) simp_all
      then show ?thesis
        by simp
    qed
    subgoal premises p for n t
    proof -
      obtain T where q: "0 \<le> n" "n \<le> 286" "t = trees_''_update (\<lambda>_. T) s"
          "\<forall>i < 991. T.[i] = (if i < nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
        using p(2) unfolding I_def by blast
      have n: "n = 286"
        using p(1) q(2) by simp
      show ?thesis
        using q(3) q(4) unfolding n by auto
    qed
    subgoal premises p for n t
    proof -
      obtain T where q: "0 \<le> n" "n \<le> 286" "t = trees_''_update (\<lambda>_. T) s"
          "\<forall>i < 991. T.[i] = (if i < nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
        using p(2) unfolding I_def by blast
      have nl: "n < 286"
        using p(1) by simp
      have k: "nat (n + 1) = Suc (nat n)" "nat n < 991"
        using q(1) nl by simp_all
      define T' where "T' = fupdate (nat n) (Freq_update (\<lambda>a. 0)) T"
      have T': "\<forall>i < 991. T'.[i] = (if i < nat (n + 1) then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 991"
        show "T'.[i] = (if i < nat (n + 1) then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
        proof (cases "i = nat n")
          case True
          then show ?thesis
            unfolding T'_def using k q(4) by (simp add: arr_fupdate_same)
        next
          case False
          then have "T'.[i] = T.[i]"
            unfolding T'_def using i by (simp add: arr_fupdate_other)
          then show ?thesis
            using q(4) i k False by (auto simp: less_Suc_eq)
        qed
      qed
      have I0: "I (n + 1) (trees_''_update (\<lambda>_. T') s)"
        by (rule I_intro) (use q(1) nl T' in simp_all)
      have meas: "nat (286 - (n + 1)) < nat (286 - n)"
        using nl by simp
      show ?thesis
        unfolding q(3)
        apply runs_to_vcg
        using I0 meas q(1) unfolding T'_def by (simp_all add: comp_def)
    qed
    done
qed

lemma fz_loop:
  fixes s :: lifted_globals and ow :: "32 signed word" and oi N :: int
  assumes o: "ow = word_of_int oi" "0 \<le> oi" "0 \<le> N" "oi + N \<le> 991"
  shows "(whileLoop (\<lambda>n s. n < N)
      (\<lambda>n. do {
          guard (\<lambda>s. 0 \<le> oi + n);
          modify (trees_''_update (fupdate (unat (ow + word_of_int n)) (Freq_update (\<lambda>a. 0))));
          return (n + 1)
        }) 0 :: (int, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result N \<and> (\<exists>T. t = trees_''_update (\<lambda>_. T) s \<and>
       (\<forall>i < 991. T.[i] = (if nat oi \<le> i \<and> i < nat oi + nat N then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
          else trees_'' s.[i])))\<rbrace>"
proof -
  define I where "I = (\<lambda>(n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> N \<and>
      (\<exists>T. t = trees_''_update (\<lambda>_. T) s \<and>
       (\<forall>i < 991. T.[i] = (if nat oi \<le> i \<and> i < nat oi + nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
          else trees_'' s.[i]))))"
  have I_intro: "I n (trees_''_update (\<lambda>_. T) s)"
    if "0 \<le> n" "n \<le> N" "\<forall>i < 991. T.[i] = (if nat oi \<le> i \<and> i < nat oi + nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
          else trees_'' s.[i])"
    for n T
    unfolding I_def using that by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(n :: int, t :: lifted_globals). nat (N - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I 0 (trees_''_update (\<lambda>_. trees_'' s) s)"
        by (rule I_intro) (use o in auto)
      then show ?thesis
        by simp
    qed
    subgoal premises p for n t
    proof -
      obtain T where q: "0 \<le> n" "n \<le> N" "t = trees_''_update (\<lambda>_. T) s"
          "\<forall>i < 991. T.[i] = (if nat oi \<le> i \<and> i < nat oi + nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
            else trees_'' s.[i])"
        using p(2) unfolding I_def by blast
      have n: "n = N"
        using p(1) q(2) by simp
      show ?thesis
        using q(3) q(4) unfolding n by auto
    qed
    subgoal premises p for n t
    proof -
      obtain T where q: "0 \<le> n" "n \<le> N" "t = trees_''_update (\<lambda>_. T) s"
          "\<forall>i < 991. T.[i] = (if nat oi \<le> i \<and> i < nat oi + nat n then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
            else trees_'' s.[i])"
        using p(2) unfolding I_def by blast
      have nl: "n < N"
        using p(1) by simp
      have k: "nat (n + 1) = Suc (nat n)" "nat oi + nat n < 991" "0 \<le> oi + n"
        using q(1) nl o by simp_all
      have idx: "unat (ow + word_of_int n) = nat oi + nat n"
      proof -
        have e: "ow + word_of_int n = of_int (oi + n)"
          unfolding o(1) by simp
        show ?thesis
          unfolding e using k q(1) o unat_of_int_small[where 'a = "32 signed" and x = "oi + n"]
          by (simp add: nat_add_distrib)
      qed
      define T' where "T' = fupdate (nat oi + nat n) (Freq_update (\<lambda>a. 0)) T"
      have T': "\<forall>i < 991. T'.[i] = (if nat oi \<le> i \<and> i < nat oi + nat (n + 1) then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
            else trees_'' s.[i])"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 991"
        show "T'.[i] = (if nat oi \<le> i \<and> i < nat oi + nat (n + 1) then Freq_update (\<lambda>a. 0) (trees_'' s.[i])
            else trees_'' s.[i])"
        proof (cases "i = nat oi + nat n")
          case True
          then show ?thesis
            unfolding T'_def using k q(4) by (simp add: arr_fupdate_same)
        next
          case False
          then have "T'.[i] = T.[i]"
            unfolding T'_def using i by (simp add: arr_fupdate_other)
          then show ?thesis
            using q(4) i k False by auto
        qed
      qed
      have I0: "I (n + 1) (trees_''_update (\<lambda>_. T') s)"
        by (rule I_intro) (use q(1) nl T' in simp_all)
      have meas: "nat (N - (n + 1)) < nat (N - n)"
        using nl by simp
      show ?thesis
        unfolding q(3)
        apply runs_to_vcg
        using I0 meas k unfolding idx T'_def by (simp_all add: comp_def)
    qed
    done
qed

definition ib_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "ib_erase y = y\<lparr>trees_'' := ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' y.[i]), opt_len_'' := 0, static_len_'' := 0,
     last_lit_'' := 0, last_dist_'' := 0, last_flags_'' := 0, flags_'' := 0, flag_bit_'' := 0\<rparr>"

definition dyn_sym :: "nat \<Rightarrow> bool" where
  "dyn_sym i \<longleftrightarrow> i < 286 \<or> (573 \<le> i \<and> i < 603) \<or> (952 \<le> i \<and> i < 971)"

theorem init_block'_correct:
  fixes s :: lifted_globals
  shows "init_block' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> ib_erase t = ib_erase s \<and>
     (\<forall>i < 991. Freq (trees_'' t.[i]) = (if dyn_sym i then (if i = 256 then 1 else 0) else Freq (trees_'' s.[i]))) \<and>
     opt_len_'' t = 0 \<and> static_len_'' t = 0 \<and> last_lit_'' t = 0 \<and> last_dist_'' t = 0 \<and> last_flags_'' t = 0 \<and>
     flags_'' t = 0 \<and> flag_bit_'' t = 1\<rbrace>"
  unfolding init_block'_def ct_norm
  apply (rule runs_to_bind, rule runs_to_weaken[OF fz_loop0])
  apply clarsimp
  apply (rule runs_to_bind, rule runs_to_weaken[OF fz_loop[where ow = "0x23D" and oi = 573 and N = 30]])
      apply simp_all
  apply clarsimp
  apply (rule runs_to_bind, rule runs_to_weaken[OF fz_loop[where ow = "0x3B8" and oi = 952 and N = 19]])
      apply simp_all
  apply clarsimp
  subgoal premises p for T0 T1 T2
  proof -
    have v: "\<forall>i < 991. T2.[i] = (if dyn_sym i then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
      using p unfolding dyn_sym_def by auto
    define T3 where "T3 = fupdate (Suc UCHAR_MAX) (Freq_update (\<lambda>a. 1)) T2"
    have v3: "\<forall>i < 991. T3.[i] = (if i = 256 then Freq_update (\<lambda>a. 1) (trees_'' s.[i])
        else if dyn_sym i then Freq_update (\<lambda>a. 0) (trees_'' s.[i]) else trees_'' s.[i])"
      unfolding T3_def using v by (auto simp: UCHAR_MAX_def arr_fupdate_same arr_fupdate_other dyn_sym_def)
    have arr: "(ARRAY i. Freq_update (\<lambda>_. 0) (T3.[i]) :: ct_data_C[991]) = (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' s.[i]))"
      using v3 by (simp add: cart_eq)
    have fr: "\<forall>i < 991. Freq (T3.[i]) = (if dyn_sym i then (if i = 256 then 1 else 0) else Freq (trees_'' s.[i]))"
      using v3 by (auto simp: dyn_sym_def)
    show ?thesis
      apply runs_to_vcg
      using arr fr unfolding T3_def by (simp_all add: ib_erase_def comp_def)
  qed
  done


subsection \<open>\<open>ct_init\<close>\<close>

definition tables_ok :: "lifted_globals \<Rightarrow> bool" where
  "tables_ok s \<longleftrightarrow>
    (\<forall>l. 3 \<le> l \<longrightarrow> l \<le> 258 \<longrightarrow> unat (length_code_'' s.[l - 3]) = len_code l) \<and>
    (\<forall>c < 28. sint (base_length_'' s.[c]) = int (len_base ! c) - 3) \<and>
    (\<forall>d. 1 \<le> d \<longrightarrow> d \<le> 32768 \<longrightarrow>
       unat (if d - 1 < 256 then dist_code_'' s.[d - 1] else dist_code_'' s.[256 + (d - 1) div 128]) = dist_code d) \<and>
    (\<forall>c < 30. sint (base_dist_'' s.[c]) = int (dist_base ! c) - 1)"

definition static_ok :: "lifted_globals \<Rightarrow> bool" where
  "static_ok s \<longleftrightarrow>
    (\<forall>k < 288. unat (Len (trees_'' s.[634 + k])) = fixed_lit_lens ! k \<and>
       code_ok fixed_lit_lens k (Code (trees_'' s.[634 + k]))) \<and>
    (\<forall>k < 30. unat (Len (trees_'' s.[922 + k])) = 5 \<and> code_ok fixed_dist_lens k (Code (trees_'' s.[922 + k])))"

definition descs_ok :: "lifted_globals \<Rightarrow> bool" where
  "descs_ok s \<longleftrightarrow>
    dyn_tree_C (descs_'' s.[0]) = 0 \<and> static_tree_C (descs_'' s.[0]) = 0x27A \<and> extra_base_C (descs_'' s.[0]) = 0x101 \<and>
    elems_C (descs_'' s.[0]) = 0x11E \<and> max_length_C (descs_'' s.[0]) = 0xF \<and>
    dyn_tree_C (descs_'' s.[1]) = 0x23D \<and> static_tree_C (descs_'' s.[1]) = 0x39A \<and> extra_base_C (descs_'' s.[1]) = 0 \<and>
    elems_C (descs_'' s.[1]) = 0x1E \<and> max_length_C (descs_'' s.[1]) = 0xF \<and>
    dyn_tree_C (descs_'' s.[2]) = 0x3B8 \<and> static_tree_C (descs_'' s.[2]) = - 1 \<and> extra_base_C (descs_'' s.[2]) = 0 \<and>
    elems_C (descs_'' s.[2]) = 0x13 \<and> max_length_C (descs_'' s.[2]) = 7 \<and>
    extra_bits_C (descs_'' s.[0]) = ELP \<and> extra_bits_C (descs_'' s.[1]) = EDP \<and> extra_bits_C (descs_'' s.[2]) = EBP"

definition blk_init :: "lifted_globals \<Rightarrow> bool" where
  "blk_init s \<longleftrightarrow> (\<forall>i < 991. dyn_sym i \<longrightarrow> Freq (trees_'' s.[i]) = (if i = 256 then 1 else 0)) \<and>
     opt_len_'' s = 0 \<and> static_len_'' s = 0 \<and> last_lit_'' s = 0 \<and> last_dist_'' s = 0 \<and> last_flags_'' s = 0 \<and>
     flags_'' s = 0 \<and> flag_bit_'' s = 1"

definition ct_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "ct_erase y = y\<lparr>compressed_len_'' := 0, base_length_'' := undefined,
     length_code_'' := undefined, base_dist_'' := undefined, dist_code_'' := undefined, bl_count_'' := undefined,
     trees_'' := undefined, opt_len_'' := 0, static_len_'' := 0,
     last_lit_'' := 0, last_dist_'' := 0, last_flags_'' := 0, flags_'' := 0, flag_bit_'' := 0\<rparr>"

text \<open>\<open>ct_init\<close> returns early when the static trees are already initialised (\<open>trees[STATIC_DTREE].len \<noteq> 0\<close>),
  skipping \<open>init_block\<close>. It is therefore correct either on fresh tables or on fully initialised ones.\<close>
definition ct_ready :: "lifted_globals \<Rightarrow> bool" where
  "ct_ready s \<longleftrightarrow> Len (trees_'' s.[922]) = 0 \<or> (tables_ok s \<and> static_ok s \<and> blk_init s)"

lemma sint_256_shr7': "sint (256 >> 7 :: 32 signed word) = 2"
  by eval

lemma fixed_lit_nth:
  "k < 288 \<Longrightarrow> fixed_lit_lens ! k = (if k < 144 then 8 else if k < 256 then 9 else if k < 280 then 7 else 8)"
  unfolding fixed_lit_lens_def by (simp add: nth_append del: replicate_numeral; arith)

lemma fixed_bl_count:
  assumes "b \<le> 15"
  shows "bl_count fixed_lit_lens b = (if b = 7 then 24 else if b = 8 then 152 else if b = 9 then 112 else 0)"
proof -
  have "\<forall>b \<in> set [0..<16]. bl_count fixed_lit_lens b = (if b = 7 then 24 else if b = 8 then 152 else if b = 9 then 112 else 0)"
    by eval
  then show ?thesis
    using assms by simp
qed

lemma fixed_lit_le15: "\<forall>x \<in> set fixed_lit_lens. x \<le> 15"
  by (simp add: fixed_lit_lens_def del: replicate_numeral)

lemma ct_code_erase_eq:
  "Code_update (\<lambda>_. 0) x = Code_update (\<lambda>_. 0) y \<longleftrightarrow> Len x = Len y"
  by (simp add: ct_data_eq_iff)

lemma sd_view:
  assumes "\<forall>i < 991. 922 \<le> i \<and> i < 952 \<longrightarrow> code_ok fixed_dist_lens (i - 922) (Code (T.[i]))"
  shows "\<forall>k < 30. code_ok fixed_dist_lens k (Code (T.[922 + k]))"
proof (intro allI impI)
  fix k :: nat
  assume "k < 30"
  then show "code_ok fixed_dist_lens k (Code (T.[922 + k]))"
    using assms[rule_format, of "922 + k"] by simp
qed

lemma ct_final:
  fixes t X s :: lifted_globals
  assumes ib: "ib_erase t = ib_erase X"
    and fr: "\<forall>i < 991. Freq (trees_'' t.[i]) = (if dyn_sym i then (if i = 256 then 1 else 0) else Freq (trees_'' X.[i]))"
    and X: "tables_ok X" "static_ok X" "descs_ok X" "ct_erase X = ct_erase s"
    and b: "blk_init t" and c: "compressed_len_'' X = 0"
  shows "ct_erase t = ct_erase s \<and> tables_ok t \<and> static_ok t \<and> descs_ok t \<and> blk_init t \<and> compressed_len_'' t = 0"
proof -
  have sel: "length_code_'' t = length_code_'' X" "base_length_'' t = base_length_'' X"
      "dist_code_'' t = dist_code_'' X" "base_dist_'' t = base_dist_'' X" "descs_'' t = descs_'' X"
    using arg_cong[OF ib, of length_code_''] arg_cong[OF ib, of base_length_''] arg_cong[OF ib, of dist_code_'']
      arg_cong[OF ib, of base_dist_''] arg_cong[OF ib, of descs_'']
    by (simp_all add: ib_erase_def)
  have tr: "Freq_update (\<lambda>_. 0) (trees_'' t.[i]) = Freq_update (\<lambda>_. 0) (trees_'' X.[i])" if "i < 991" for i
  proof -
    have "(ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' t.[i]) :: ct_data_C[991]) = (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' X.[i]))"
      using arg_cong[OF ib, of trees_''] by (simp add: ib_erase_def)
    then show ?thesis
      using that by (simp add: cart_eq)
  qed
  have lc: "Len (trees_'' t.[i]) = Len (trees_'' X.[i])" if "i < 991" for i
    using arg_cong[OF tr[OF that], of Len] by simp
  have cc: "Code (trees_'' t.[i]) = Code (trees_'' X.[i])" if "i < 991" "\<not> (i < 286 \<or> (573 \<le> i \<and> i < 603) \<or> (952 \<le> i \<and> i < 971))" for i
    using fr[rule_format, OF that(1)] that(2) by (simp add: dyn_sym_def)
  have e: "ct_erase y = (ib_erase y)\<lparr>compressed_len_'' := 0, base_length_'' := undefined,
     length_code_'' := undefined, base_dist_'' := undefined, dist_code_'' := undefined, bl_count_'' := undefined,
     trees_'' := undefined\<rparr>" for y
    by (simp add: ct_erase_def ib_erase_def)
  have ce: "ct_erase t = ct_erase X"
    by (simp only: e ib)
  have st: "static_ok t"
    using X(2) unfolding static_ok_def using lc cc by simp
  have cl: "compressed_len_'' t = compressed_len_'' X"
    using arg_cong[OF ib, of compressed_len_''] by (simp add: ib_erase_def)
  show ?thesis
    using ce X(1,3,4) st b c cl unfolding tables_ok_def descs_ok_def sel by simp
qed

lemma tables_okI:
  fixes y :: lifted_globals
  assumes lc: "\<forall>i < 256. unat (length_code_'' y.[i]) = (if i = 255 then 28 else lc0 i)"
    and bl: "\<forall>c < 28. sint (base_length_'' y.[c]) = int (lsum c)"
    and d0: "\<forall>i < 256. unat (dist_code_'' y.[i]) = dc0 i"
    and d1: "\<forall>i < 512. 258 \<le> i \<longrightarrow> unat (dist_code_'' y.[i]) = dc1 (i - 256)"
    and bd: "\<forall>c < 30. sint (base_dist_'' y.[c]) = (if 16 \<le> c then int (dsum2 c * 128) else int (dsum c))"
  shows "tables_ok y"
proof -
  have L: "unat (length_code_'' y.[l - 3]) = len_code l" if "3 \<le> l" "l \<le> 258" for l
  proof (cases "l = 258")
    case True
    then show ?thesis
      using lc len_code_258 by simp
  next
    case False
    then have l255: "l - 3 < 255"
      using that by simp
    then show ?thesis
      using lc lc0_len_code[OF l255] that by simp
  qed
  have BL: "sint (base_length_'' y.[c]) = int (len_base ! c) - 3" if "c < 28" for c
  proof -
    have "len_base ! c = lsum c + 3"
      using lsum_base[OF that] by simp
    then show ?thesis
      using bl that by simp
  qed
  have D: "unat (if d - 1 < 256 then dist_code_'' y.[d - 1] else dist_code_'' y.[256 + (d - 1) div 128]) = dist_code d"
    if "1 \<le> d" "d \<le> 32768" for d
  proof (cases "d - 1 < 256")
    case True
    then show ?thesis
      using d0 dc0_dist_code[OF True] that by simp
  next
    case False
    have lo: "2 \<le> (d - 1) div 128"
      using div_le_mono[of 256 "d - 1" 128] False by simp
    have hi: "(d - 1) div 128 \<le> 255"
      using div_le_mono[of "d - 1" 32767 128] that by simp
    have "dc1 ((d - 1) div 128) = dist_code (d - 1 + 1)"
      by (rule dc1_dist_code) (use False that in simp_all)
    then show ?thesis
      using d1 lo hi False that by simp
  qed
  have BD: "sint (base_dist_'' y.[c]) = int (dist_base ! c) - 1" if "c < 30" for c
  proof (cases "16 \<le> c")
    case True
    have "dist_base ! c = dsum2 c * 128 + 1"
      using dsum2_base[OF True that] by simp
    then show ?thesis
      using bd that True by simp
  next
    case False
    have "dist_base ! c = dsum c + 1"
      using dsum_base[of c] False by simp
    then show ?thesis
      using bd that False by simp
  qed
  show ?thesis
    unfolding tables_ok_def using L BL D BD by blast
qed

theorem ct_init'_correct:
  fixes s :: lifted_globals
  assumes et: "etabs_ok s" and dk: "descs_ok s" and cr: "ct_ready s"
  shows "ct_init' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> ct_erase t = ct_erase s \<and> tables_ok t \<and> static_ok t \<and>
    descs_ok t \<and> blk_init t \<and> compressed_len_'' t = 0\<rbrace>"
proof -
  have sk: "tables_ok s \<and> static_ok s \<and> blk_init s" if "UCAST(16 \<rightarrow> 32 signed) (Len (trees_'' s.[922])) \<noteq> 0"
    using cr that unfolding ct_ready_def by auto
  note ET = etabs_ok_cong[THEN iffD2, OF _ _ et]
  have eq: "tables_ok (s\<lparr>compressed_len_'' := 0\<rparr>) = tables_ok s" "static_ok (s\<lparr>compressed_len_'' := 0\<rparr>) = static_ok s"
      "descs_ok (s\<lparr>compressed_len_'' := 0\<rparr>) = descs_ok s" "blk_init (s\<lparr>compressed_len_'' := 0\<rparr>) = blk_init s"
    by (simp_all add: tables_ok_def static_ok_def descs_ok_def blk_init_def)
  show ?thesis
  unfolding ct_init'_def ct_norm
  apply runs_to_vcg
  subgoal using sk by (simp add: ct_erase_def)
  subgoal using sk eq by simp
  subgoal using sk eq by simp
  subgoal using dk eq by simp
  subgoal using sk eq by simp
  apply (rule runs_to_weaken[OF lc_outer])
   apply (rule ET; simp)
  apply clarsimp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF dc_outer1])
   apply (rule ET; simp)
  apply clarsimp
  apply runs_to_vcg
  apply (simp only: sint_256_shr7 sint_256_shr7')?
  apply (rule runs_to_weaken[OF dc_outer2])
   apply (rule ET; simp)
  apply clarsimp
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF blz_loop])
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF st_loop[where lo = 0 and hi = 143 and v = 8 and b = 8]])
       apply simp
      apply simp
     apply simp
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF st_loop[where lo = 144 and hi = 255 and v = 9 and b = 9]])
       apply simp
      apply simp
     apply simp
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF st_loop[where lo = 256 and hi = 279 and v = 7 and b = 7]])
       apply simp
      apply simp
     apply simp
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF st_loop[where lo = 280 and hi = 287 and v = 8 and b = 8]])
       apply simp
      apply simp
     apply simp
    apply simp
   apply simp
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF gen_codes'_correct[where ls = fixed_lit_lens]])
         apply simp
        apply simp
       apply simp
      apply (rule nth_equalityI)
       apply (simp add: length_fixed)
      apply (simp add: fixed_lit_nth length_fixed)
     apply (rule fixed_lit_le15)
    apply (rule fixed_lit_kraft)
   apply (simp add: fixed_bl_count)
  apply clarsimp
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF sd_loop])
  apply clarsimp
  apply (rule runs_to_weaken[OF init_block'_correct])
  apply clarsimp
  apply (rule ct_final)
         apply assumption
        apply assumption
       apply (rule tables_okI)
           apply (simp add: comp_def)
          apply simp
         apply simp
        apply simp
       apply simp
      apply (simp add: static_ok_def ct_code_erase_eq fixed_lit_nth)
      apply (rule sd_view)
      apply simp
     using dk apply (simp add: descs_ok_def)
    apply (simp add: ct_erase_def)
   apply (simp add: blk_init_def)
  apply simp
  done
qed

end

end
