theory Zip_Gen_Codes
  imports Zip_Output
begin

section \<open>Canonical Huffman codes: \<open>gen_codes\<close>\<close>

text \<open>
  \<open>gen_codes\<close> stores, for every symbol with a nonzero code length, its canonical code in
  bit-reversed form, so that \<open>send_bits\<close> (least significant bit first) emits the code most
  significant bit first, i.e.\ as \<^const>\<open>code_bits\<close>.
\<close>

definition code_ok :: "nat list \<Rightarrow> nat \<Rightarrow> 16 word \<Rightarrow> bool" where
  "code_ok ls n c \<longleftrightarrow> unat c < 2 ^ (ls ! n) \<and> lsb_bits (ls ! n) (unat c) = code_bits ls n"

definition cnt :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "cnt ls b k = length (filter (\<lambda>j. ls ! j = b) [0..<k])"

lemma cnt_0 [simp]: "cnt ls b 0 = 0"
  by (simp add: cnt_def)

lemma cnt_Suc: "cnt ls b (Suc k) = cnt ls b k + (if ls ! k = b then 1 else 0)"
  by (simp add: cnt_def)

lemma code_of_cnt: "code_of ls k = next_code ls (ls ! k) + cnt ls (ls ! k) k"
  by (simp add: code_of_def cnt_def)

lemma unat_of_int_small:
  assumes "0 \<le> x" "x < 2 ^ LENGTH('a)"
  shows "unat (of_int x :: 'a::len word) = nat x"
proof -
  have e: "(of_int x :: 'a word) = of_nat (nat x)"
    using assms(1) by simp
  have "nat x < 2 ^ LENGTH('a)"
    using assms by (simp add: nat_less_iff)
  then show ?thesis
    unfolding e by (simp add: unat_of_nat)
qed

lemma unat_ucast_16_32s: "unat (UCAST(16 \<rightarrow> 32 signed) x) = unat x"
  using unat_lt2p[of x] by (simp add: unat_ucast)

lemma unat_ucast_16_32: "unat (UCAST(16 \<rightarrow> 32) x) = unat x"
  using unat_lt2p[of x] by (simp add: unat_ucast)

lemma unat_ucast_32_16: "unat x < 2 ^ 16 \<Longrightarrow> unat (UCAST(32 \<rightarrow> 16) x) = unat x"
  by (simp add: unat_ucast)

context gzip_core_global_addresses
begin

subsection \<open>First loop: the smallest code of each length\<close>

lemma gc_loop1:
  fixes s :: lifted_globals
  assumes bl: "\<forall>b \<le> 15. unat (bl_count_'' s.[b]) = bl_count ls b" and kr: "kraft_ok ls"
  shows "(whileLoop (\<lambda>(bits, code, next_code) s. bits \<le> 15)
      (\<lambda>(bits, code, next_code). do {
          guard (\<lambda>s. unat (UCAST(16 \<rightarrow> 32 signed) code +
             UCAST(16 \<rightarrow> 32 signed) (bl_count_'' s.[unat (word_of_int bits - 1 :: 32 signed word)])) < 1073741824);
          guard (\<lambda>s. - INT_MAX - 1 \<le> uint code + uint (bl_count_'' s.[unat (word_of_int bits - 1 :: 32 signed word)]));
          x \<leftarrow> guard (\<lambda>s. uint code + uint (bl_count_'' s.[unat (word_of_int bits - 1 :: 32 signed word)]) \<le> INT_MAX);
          guard (\<lambda>s. 0 < bits);
          code \<leftarrow> gets (\<lambda>s. code * 2 + bl_count_'' s.[unat (word_of_int bits - 1 :: 32 signed word)] * 2);
          return (bits + 1, code, Arrays.update next_code (nat bits) code)
        }) (1, 0, nc0) :: (int \<times> 16 word \<times> 16 word[16], lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. t = s \<and> (\<exists>c nc. r = Result (16, c, nc) \<and>
      (\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b))\<rbrace>"
proof -
  have nc_le: "next_code ls l + bl_count ls l \<le> 2 ^ l" for l
    using kr by (simp add: kraft_ok_def)
  define I where "I = (\<lambda>(bits :: int, code :: 16 word, nc :: 16 word[16]) (t :: lifted_globals). 1 \<le> bits \<and> bits \<le> 16 \<and>
      unat code = next_code ls (nat bits - 1) \<and> t = s \<and>
      (\<forall>b. 1 \<le> b \<longrightarrow> b < nat bits \<longrightarrow> unat (nc.[b]) = next_code ls b))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>((bits :: int, code :: 16 word, nc :: 16 word[16]), t :: lifted_globals). nat (16 - bits))"])
    subgoal by simp
    subgoal
      unfolding I_def by simp
    subgoal premises p for v t
    proof -
      obtain bits code nc where v: "v = (bits, code, nc)"
        by (cases v) auto
      have c: "\<not> bits \<le> 15"
        using p(1) unfolding v by simp
      have Iv: "1 \<le> bits \<and> bits \<le> 16 \<and> unat code = next_code ls (nat bits - 1) \<and> t = s \<and>
            (\<forall>b. 1 \<le> b \<longrightarrow> b < nat bits \<longrightarrow> unat (nc.[b]) = next_code ls b)"
        using p(2) unfolding v I_def by simp
      then have q: "bits \<le> 16" "t = s"
          "\<forall>b. 1 \<le> b \<longrightarrow> b < nat bits \<longrightarrow> unat (nc.[b]) = next_code ls b"
        by simp_all
      have b16: "bits = 16"
        using c q(1) by simp
      have r2: "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b"
        using q(3) unfolding b16 by simp
      show ?thesis
        unfolding v b16 using r2 q(2) by simp
    qed
    subgoal premises p for v t
    proof -
      obtain bits code nc where v: "v = (bits, code, nc)"
        by (cases v) auto
      have c: "bits \<le> 15"
        using p(1) unfolding v by simp
      have Iv: "1 \<le> bits \<and> bits \<le> 16 \<and> unat code = next_code ls (nat bits - 1) \<and> t = s \<and>
            (\<forall>b. 1 \<le> b \<longrightarrow> b < nat bits \<longrightarrow> unat (nc.[b]) = next_code ls b)"
        using p(2) unfolding v I_def by simp
      then have i: "1 \<le> bits" "bits \<le> 15" "unat code = next_code ls (nat bits - 1)"
        "t = s"
        "\<forall>b. 1 \<le> b \<longrightarrow> b < nat bits \<longrightarrow> unat (nc.[b]) = next_code ls b"
        using c by simp_all
      define l where "l = nat bits - 1"
      have l: "l \<le> 14" "nat bits = Suc l"
        using i(1,2) by (auto simp: l_def)
      have idx: "unat (word_of_int bits - 1 :: 32 signed word) = l"
      proof -
        have e: "(word_of_int bits - 1 :: 32 signed word) = of_int (bits - 1)"
          by simp
        show ?thesis
          unfolding e using i(1,2) unat_of_int_small[where 'a = "32 signed" and x = "bits - 1"]
          by (simp add: l_def nat_diff_distrib)
      qed
      define bb where "bb = bl_count_'' s.[l]"
      have bv: "unat bb = bl_count ls l"
        using bl l unfolding bb_def by simp
      have sum: "next_code ls l + bl_count ls l \<le> 2 ^ 14"
        using nc_le[of l] power_increasing[of l 14 "2::nat"] l by simp
      have cv: "unat code = next_code ls l"
        using i(3) by (simp add: l_def)
      have g1: "unat (UCAST(16 \<rightarrow> 32 signed) code + UCAST(16 \<rightarrow> 32 signed) bb) = unat code + unat bb"
      proof -
        have "unat (UCAST(16 \<rightarrow> 32 signed) code + UCAST(16 \<rightarrow> 32 signed) bb) =
            unat (UCAST(16 \<rightarrow> 32 signed) code) + unat (UCAST(16 \<rightarrow> 32 signed) bb)"
          by (rule unat_add_lem[THEN iffD1]) (use sum cv bv in \<open>simp add: unat_ucast_16_32s\<close>)
        then show ?thesis
          by (simp only: unat_ucast_16_32s)
      qed
      have nv: "unat (code * 2 + bb * 2) = next_code ls (Suc l)"
      proof -
        have e: "code * 2 + bb * 2 = (of_nat (2 * (unat code + unat bb)) :: 16 word)"
          by (simp add: algebra_simps)
        have "2 * (unat code + unat bb) < 2 ^ 16"
          using sum cv bv by simp
        then have "unat (of_nat (2 * (unat code + unat bb)) :: 16 word) = 2 * (unat code + unat bb)"
          by (intro unat_of_nat_eq) simp
        then show ?thesis
          unfolding e using cv bv by simp
      qed
      have ui: "uint code + uint bb = int (next_code ls l + bl_count ls l)"
      proof -
        have "int (unat code) + int (unat bb) = int (next_code ls l + bl_count ls l)"
          by (simp only: cv bv of_nat_add)
        then show ?thesis
          by (simp only: int_unat)
      qed
      have ui2: "0 \<le> uint code + uint bb" "uint code + uint bb \<le> 16384"
        unfolding ui using sum by simp_all
      have ui3: "- 2147483648 \<le> uint code + uint bb"
        using ui2(1) by linarith
      have n1: "nat (bits + 1) = Suc (Suc l)"
        using l i(1) by simp
      have a: "\<forall>b. 1 \<le> b \<longrightarrow> b < Suc (Suc l) \<longrightarrow>
          unat ((Arrays.update nc (Suc l) (code * 2 + bb * 2)).[b]) = next_code ls b"
      proof (intro allI impI)
        fix b :: nat
        assume b: "1 \<le> b" "b < Suc (Suc l)"
        show "unat ((Arrays.update nc (Suc l) (code * 2 + bb * 2)).[b]) = next_code ls b"
        proof (cases "b = Suc l")
          case True
          then show ?thesis
            using nv l by simp
        next
          case False
          have "b < nat bits" "b < 16" "Suc l \<noteq> b"
            using b l False by simp_all
          then show ?thesis
            using i(5) b by simp
        qed
      qed
      have I': "I (bits + 1, code * 2 + bb * 2, Arrays.update nc (Suc l) (code * 2 + bb * 2)) s"
        apply (simp only: I_def prod.case)
        apply (intro conjI)
        subgoal using i(1) by simp
        subgoal using i(2) by simp
        subgoal using nv n1 by simp
        subgoal by (rule refl)
        unfolding n1 by (rule a)
      have meas: "nat (16 - (bits + 1)) < nat (16 - bits)"
        using i(2) by simp
      show ?thesis
        unfolding v i(4) prod.case
        apply runs_to_vcg
        using I' meas i(1,2) g1 sum cv bv ui2 ui3
        by (simp_all add: INT_MAX_def idx l(2) comp_def flip: bb_def)
    qed
    done
qed

subsection \<open>Second loop: assign the codes\<close>

lemma gc_loop2:
  fixes s :: lifted_globals and tree m :: int
  assumes tm: "0 \<le> tree" "0 \<le> m" "tree + m < 991"
    and ls: "ls = map (\<lambda>k. unat (len_C (trees_'' s.[nat tree + k]))) [0..<Suc (nat m)]"
    and l15: "\<forall>x \<in> set ls. x \<le> 15" and kr: "kraft_ok ls"
    and nc0: "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (ncz.[b]) = next_code ls b"
  shows "(whileLoop (\<lambda>(n, next_code) s. n \<le> m)
      (\<lambda>(n, next_code). do {
          guard (\<lambda>s. tree + n < 991);
          guard (\<lambda>s. 0 \<le> tree + n);
          len \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int tree + word_of_int n :: 32 signed word)])));
          next_code \<leftarrow> condition (\<lambda>s. len = 0)
            (return next_code)
            (do {
               guard (\<lambda>s. len < 16);
               guard (\<lambda>s. 0 \<le> len);
               r \<leftarrow> gets_the (bi_reverse' (UCAST(16 \<rightarrow> 32) (next_code.[nat len])) len);
               modify (trees_''_update (fupdate (unat (word_of_int tree + word_of_int n :: 32 signed word))
                 (code_C_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r))));
               guard (\<lambda>s. uint (next_code.[nat len]) < INT_MAX);
               return (fupdate (nat len) (\<lambda>v. v + 1) next_code)
             });
          guard (\<lambda>s. 0 \<le> 2147483649 + n);
          guard (\<lambda>s. n < INT_MAX);
          return (n + 1, next_code)
        }) (0, ncz) :: (int \<times> 16 word[16], lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. (\<exists>nc. r = Result (m + 1, nc)) \<and> (\<exists>tr. t = trees_''_update (\<lambda>_. tr) s \<and>
      (\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])) \<and>
      (\<forall>i < 991. (i < nat tree \<or> nat tree + nat m < i) \<longrightarrow> tr.[i] = trees_'' s.[i]) \<and>
      (\<forall>k \<le> nat m. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))))\<rbrace>"
proof -
  have len_ls: "length ls = Suc (nat m)"
    using ls by simp
  have ls_nth: "k \<le> nat m \<Longrightarrow> ls ! k = unat (len_C (trees_'' s.[nat tree + k]))" for k
    using ls by (simp del: upt_Suc add: nth_map_upt)
  define I where "I = (\<lambda>(n :: int, nc :: 16 word[16]) (t :: lifted_globals). 0 \<le> n \<and> n \<le> m + 1 \<and>
    (\<exists>tr. t = trees_''_update (\<lambda>_. tr) s \<and>
      (\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])) \<and>
      (\<forall>i < 991. (i < nat tree \<or> nat tree + nat n \<le> i) \<longrightarrow> tr.[i] = trees_'' s.[i]) \<and>
      (\<forall>k < nat n. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))) \<and>
      (\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b + cnt ls b (nat n))))"
  have I_intro: "I (n', nc) (trees_''_update (\<lambda>_. tr) s)"
    if "0 \<le> n'" "n' \<le> m + 1"
      "\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])"
      "\<forall>i < 991. (i < nat tree \<or> nat tree + nat n' \<le> i) \<longrightarrow> tr.[i] = trees_'' s.[i]"
      "\<forall>k < nat n'. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))"
      "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b + cnt ls b (nat n')"
    for n' tr nc
    unfolding I_def prod.case
    apply (intro conjI)
      apply (rule that(1))
     apply (rule that(2))
    apply (rule exI[of _ tr])
    using that(3-6) by blast
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((n :: int, nc :: 16 word[16]), t :: lifted_globals). nat (m + 1 - n))"])
    subgoal by simp
    subgoal
    proof -
      have "I (0, ncz) (trees_''_update (\<lambda>_. trees_'' s) s)"
        by (rule I_intro) (use tm nc0 in simp_all)
      then show ?thesis
        by simp
    qed
    subgoal premises p for v t
    proof -
      obtain n nc where v: "v = (n, nc)"
        by (cases v)
      obtain tr where q: "0 \<le> n" "n \<le> m + 1" "t = trees_''_update (\<lambda>_. tr) s"
        and ce: "\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])"
        and out: "\<forall>i < 991. (i < nat tree \<or> nat tree + nat n \<le> i) \<longrightarrow> tr.[i] = trees_'' s.[i]"
        and cd: "\<forall>k < nat n. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))"
        using p(2) unfolding I_def v by blast
      have n: "n = m + 1"
        using p(1) q(2) v by simp
      have nn: "nat n = Suc (nat m)"
        using n tm by simp
      have out': "\<forall>i < 991. (i < nat tree \<or> nat tree + nat m < i) \<longrightarrow> tr.[i] = trees_'' s.[i]"
        using out unfolding nn by (simp add: Suc_le_eq)
      have cd': "\<forall>k \<le> nat m. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))"
        using cd unfolding nn by (simp add: less_Suc_eq_le)
      show ?thesis
        unfolding v n using q(3) ce out' cd' by blast
    qed
    subgoal premises p for v t
    proof -
      obtain n nc where v: "v = (n, nc)"
        by (cases v)
      obtain tr where i: "0 \<le> n" "n \<le> m + 1" "t = trees_''_update (\<lambda>_. tr) s"
        and ce: "\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])"
        and out: "\<forall>i < 991. (i < nat tree \<or> nat tree + nat n \<le> i) \<longrightarrow> tr.[i] = trees_'' s.[i]"
        and cd: "\<forall>k < nat n. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))"
        and nv: "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b + cnt ls b (nat n)"
        using p(2) unfolding I_def v by blast
      have nm: "n \<le> m"
        using p(1) v by simp
      have tt: "trees_'' t = tr"
        unfolding i(3) by simp_all
      define k where "k = nat n"
      have k: "k \<le> nat m" "nat (n + 1) = Suc k" "nat tree + k < 991"
        using i(1) nm tm by (auto simp: k_def)
      have idx: "unat (word_of_int tree + word_of_int n :: 32 signed word) = nat tree + k"
      proof -
        have e: "(word_of_int tree + word_of_int n :: 32 signed word) = of_int (tree + n)"
          by simp
        show ?thesis
          unfolding e using i(1) nm tm unat_of_int_small[where 'a = "32 signed" and x = "tree + n"]
          by (simp add: k_def nat_add_distrib)
      qed
      have lenC: "len_C (tr.[nat tree + k]) = len_C (trees_'' s.[nat tree + k])"
        using arg_cong[OF ce[rule_format, OF k(3)], of len_C] by simp
      have lenv: "uint (len_C (trees_'' t.[nat tree + k])) = int (ls ! k)"
        unfolding tt lenC ls_nth[OF k(1)] by simp
      have kl: "k < length ls"
        using k len_ls by simp
      have meas: "nat (m + 1 - (n + 1)) < nat (m + 1 - n)"
        using nm by simp
      have g: "0 \<le> 2147483649 + n" "n < INT_MAX" "tree + n < 991" "0 \<le> tree + n"
        using i(1) nm tm by (simp_all add: INT_MAX_def)
      show ?thesis
      proof (cases "ls ! k = 0")
        case True
        have out2: "\<forall>i < 991. (i < nat tree \<or> nat tree + nat (n + 1) \<le> i) \<longrightarrow> tr.[i] = trees_'' s.[i]"
          using out unfolding k(2) k_def[symmetric] by auto
        have cd2: "\<forall>k' < nat (n + 1). ls ! k' \<noteq> 0 \<longrightarrow> code_ok ls k' (code_C (tr.[nat tree + k']))"
          using cd True unfolding k(2) k_def[symmetric] by (auto simp: less_Suc_eq)
        have nv2: "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b + cnt ls b (nat (n + 1))"
          using nv True unfolding k(2) k_def[symmetric] by (auto simp: cnt_Suc)
        have I': "I (n + 1, nc) t"
          unfolding i(3) by (rule I_intro) (use i(1) nm ce out2 cd2 nv2 in simp_all)
        have z: "uint (len_C (trees_'' t.[nat tree + k])) = 0"
          unfolding lenv True by simp
        show ?thesis
          unfolding v prod.case
          apply runs_to_vcg
          using I' meas g z unfolding idx by simp_all
      next
        case False
        define L where "L = ls ! k"
        have L: "1 \<le> L" "L \<le> 15"
          using False l15 nth_mem[OF kl] unfolding L_def by auto
        have cof: "code_of ls k = unat (nc.[L])"
          using nv L by (simp add: code_of_cnt L_def k_def)
        have col: "code_of ls k < 2 ^ L"
          using code_of_less[OF kr kl False] by (simp add: L_def)
        have col15: "code_of ls k < 2 ^ 15"
          using col power_increasing[of L 15 "2::nat"] L by simp
        obtain r where br: "bi_reverse' (UCAST(16 \<rightarrow> 32) (nc.[L])) (int L) t = Some r"
            "lsb_bits L (unat r) = msb_bits L (code_of ls k)" "unat r < 2 ^ L"
          using bi_reverse'_correct[of "int L" "UCAST(16 \<rightarrow> 32) (nc.[L])" t] L
          by (auto simp: unat_ucast_16_32 cof)
        have r16: "unat r < 2 ^ 16"
          using br(3) power_increasing[of L 16 "2::nat"] L by simp
        have cok: "code_ok ls k (UCAST(32 \<rightarrow> 16) r)"
          unfolding code_ok_def using br(2,3) r16
          by (simp add: unat_ucast_32_16 L_def code_bits_msb)
        have gu: "uint (nc.[L]) < INT_MAX"
        proof -
          have "unat (nc.[L]) < 2 ^ 15"
            using cof col15 by simp
          then have "int (unat (nc.[L])) < int (2 ^ 15)"
            by (simp only: of_nat_less_iff)
          then show ?thesis
            by (simp add: INT_MAX_def)
        qed
        have inc: "unat (nc.[L] + 1) = unat (nc.[L]) + 1"
        proof -
          have "unat (nc.[L] + 1) = unat (nc.[L]) + unat (1 :: 16 word)"
            by (rule unat_add_lem[THEN iffD1]) (use cof col15 in simp)
          then show ?thesis
            by simp
        qed
        define tr' where "tr' = fupdate (nat tree + k) (code_C_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r)) tr"
        define nc' where "nc' = fupdate L (\<lambda>v. v + 1) nc"
        have tr'_same: "tr'.[nat tree + k] = code_C_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r) (tr.[nat tree + k])"
          unfolding tr'_def using k(3) by (simp add: arr_fupdate_same)
        have tr'_other: "i < 991 \<Longrightarrow> i \<noteq> nat tree + k \<Longrightarrow> tr'.[i] = tr.[i]" for i
          unfolding tr'_def by (simp add: arr_fupdate_other)
        have nc'_same: "nc'.[L] = nc.[L] + 1"
          unfolding nc'_def using L by (simp add: arr_fupdate_same)
        have nc'_other: "b < 16 \<Longrightarrow> b \<noteq> L \<Longrightarrow> nc'.[b] = nc.[b]" for b
          unfolding nc'_def by (simp add: arr_fupdate_other)
        have ce': "\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr'.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])"
        proof (intro allI impI)
          fix i :: nat
          assume i991: "i < 991"
          show "code_C_update (\<lambda>_. 0) (tr'.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])"
          proof (cases "i = nat tree + k")
            case True
            then show ?thesis
              using ce i991 tr'_same by simp
          next
            case False
            then show ?thesis
              using ce i991 tr'_other by simp
          qed
        qed
        have out': "\<forall>i < 991. (i < nat tree \<or> nat tree + nat (n + 1) \<le> i) \<longrightarrow> tr'.[i] = trees_'' s.[i]"
          using out tr'_other unfolding k(2) k_def[symmetric] by auto
        have cd': "\<forall>k' < nat (n + 1). ls ! k' \<noteq> 0 \<longrightarrow> code_ok ls k' (code_C (tr'.[nat tree + k']))"
          unfolding k(2)
        proof (intro allI impI)
          fix k'
          assume a: "k' < Suc k" "ls ! k' \<noteq> 0"
          show "code_ok ls k' (code_C (tr'.[nat tree + k']))"
          proof (cases "k' = k")
            case True
            then show ?thesis
              using cok tr'_same by simp
          next
            case False
            then have "tr'.[nat tree + k'] = tr.[nat tree + k']"
              using a k(3) tr'_other by simp
            then show ?thesis
              using cd a False by (simp add: k_def)
          qed
        qed
        have nv': "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc'.[b]) = next_code ls b + cnt ls b (nat (n + 1))"
          unfolding k(2)
        proof (intro allI impI)
          fix b :: nat
          assume b: "1 \<le> b" "b \<le> 15"
          show "unat (nc'.[b]) = next_code ls b + cnt ls b (Suc k)"
          proof (cases "b = L")
            case True
            then show ?thesis
              using nv b nc'_same inc by (simp add: cnt_Suc L_def k_def)
          next
            case False
            then show ?thesis
              using nv b nc'_other[of b] by (simp add: cnt_Suc L_def k_def)
          qed
        qed
        have I0: "I (n + 1, nc') (trees_''_update (\<lambda>_. tr') s)"
          by (rule I_intro) (use i(1) nm ce' out' cd' nv' in simp_all)
        have st: "trees_''_update (fupdate (nat tree + k) (code_C_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r))) t =
          trees_''_update (\<lambda>_. tr') s"
          unfolding i(3) tr'_def by (simp add: comp_def)
        have I': "I (n + 1, fupdate L (\<lambda>v. v + 1) nc) (trees_''_update (fupdate (nat tree + k) (code_C_update (\<lambda>a. UCAST(32 \<rightarrow> 16) r))) t)"
          unfolding st nc'_def[symmetric] by (rule I0)
        have lv: "uint (len_C (trees_'' t.[nat tree + k])) = int L"
          unfolding lenv L_def ..
        have nz: "int L \<noteq> 0" "int L < 16" "0 \<le> int L"
          using L by simp_all
        have lu: "unat (len_C (tr.[nat tree + k])) = L"
        proof -
          have "nat (uint (len_C (tr.[nat tree + k]))) = L"
            using lv tt by simp
          then show ?thesis
            by (simp only: nat_uint_eq)
        qed
        show ?thesis
          unfolding v prod.case
          apply runs_to_vcg
          using I' meas g nz br(1) gu lu unfolding idx lv
                 apply (simp_all add: tt)
          apply runs_to_vcg
          using I' meas gu lu apply (simp_all add: tt)?
          done
      qed
    qed
    done
qed

subsection \<open>\<open>gen_codes\<close>\<close>

text \<open>
  Given the code lengths \<open>ls\<close> of the symbols \<open>0..max_code\<close> of the tree at offset \<open>tree\<close>,
  and \<open>bl_count\<close> holding their length counts, \<open>gen_codes\<close> sets the code of every symbol
  with nonzero length to its bit-reversed canonical code; it changes nothing else in
  \<open>trees\<close> and, apart from \<open>trees\<close>, only its scratch array \<open>next_code\<close>.
\<close>

theorem gen_codes'_correct:
  fixes s :: lifted_globals and tree m :: int
  assumes tm: "0 \<le> tree" "0 \<le> m" "tree + m < 991"
    and ls: "ls = map (\<lambda>k. unat (len_C (trees_'' s.[nat tree + k]))) [0..<Suc (nat m)]"
    and l15: "\<forall>x \<in> set ls. x \<le> 15" and kr: "kraft_ok ls"
    and bl: "\<forall>b \<le> 15. unat (bl_count_'' s.[b]) = bl_count ls b"
  shows "gen_codes' tree m \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> (\<exists>tr. t = trees_''_update (\<lambda>_. tr) s \<and>
      (\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr.[i]) = code_C_update (\<lambda>_. 0) (trees_'' s.[i])) \<and>
      (\<forall>i < 991. (i < nat tree \<or> nat tree + nat m < i) \<longrightarrow> tr.[i] = trees_'' s.[i]) \<and>
      (\<forall>k \<le> nat m. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr.[nat tree + k]))))\<rbrace>"
  unfolding gen_codes'_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF gc_loop1[OF bl kr]])
  subgoal premises p for nz r t
  proof -
    obtain c nc where r: "r = Result (16, c, nc)" and t: "t = s"
      and nv: "\<forall>b. 1 \<le> b \<longrightarrow> b \<le> 15 \<longrightarrow> unat (nc.[b]) = next_code ls b"
      using p by blast
    note L2 = gc_loop2[OF tm ls l15 kr nv]
    show ?thesis
      unfolding r t
      apply simp
      apply (rule runs_to_bind, rule runs_to_weaken[OF L2])
      apply runs_to_vcg
      by auto
  qed
  done

end

end
