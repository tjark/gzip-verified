theory Unzip_Total_Header
  imports Unzip_Total_Top
begin

section \<open>The trailer on any input\<close>

context gzip_all_global_addresses
begin

lemma trailer_loopT:
  fixes buf0 :: "8 word[24]"
  assumes rd: "rd_ok cs q s"
  shows "whileLoop (\<lambda>(buf, i) s. i < 8)
     (\<lambda>(buf, i). do {
        c \<leftarrow> get_byte';
        guard (\<lambda>_. 0 \<le> i);
        return (Arrays.update buf (nat i) c, i + 1)
      }) (buf0, 0) \<bullet> s \<lbrace>\<lambda>r t. \<exists>buf. r = Result (buf, 8) \<and> (\<forall>j<8. buf.[j] = pbyte8 cs (q + j)) \<and> dec_frame s t \<and>
        rd_ok cs (q + 8) t\<rbrace>"
proof -
  define I where "I = (\<lambda>(buf :: 8 word[24], i :: int) (t :: lifted_globals). \<exists>k. i = int k \<and> k \<le> 8 \<and>
    rd_ok cs (q + k) t \<and> (\<forall>j<k. buf.[j] = pbyte8 cs (q + j)) \<and> dec_frame s t)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((buf, i), t). nat (8 - i))"])
    subgoal by simp
    subgoal unfolding I_def using rd by simp
    subgoal for r t
      unfolding I_def by (cases r) (auto simp: not_less)
    subgoal for r t
    proof -
      assume c: "(case r of (buf, i) \<Rightarrow> \<lambda>s. i < 8) t" and inv: "I r t"
      obtain buf i where r: "r = (buf, i)"
        by (cases r)
      obtain k where k: "i = int k" "k \<le> 8" and rdk: "rd_ok cs (q + k) t" and bk: "\<forall>j<k. buf.[j] = pbyte8 cs (q + j)"
        and fr: "dec_frame s t"
        using inv unfolding I_def r by auto
      have k8: "k < 8"
        using c k r by simp
      show ?thesis
        unfolding r
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF get_byte'_correct[OF rdk]])
        apply clarsimp
        apply runs_to_vcg
        subgoal using k by simp
        subgoal for t'
        proof -
          assume r1: "rd_ok cs (Suc (q + k)) t'" and f1: "dec_frame t t'"
          have nk: "nat i = k"
            using k by simp
          have bu: "\<forall>j<Suc k. (Arrays.update buf k (pbyte8 cs (q + k))).[j] = pbyte8 cs (q + j)"
            using bk k8 by (auto simp: less_Suc_eq)
          show ?thesis
            unfolding I_def
            apply (simp only: prod.case)
            apply (rule exI[of _ "Suc k"])
            using r1 dec_frame_trans[OF fr f1] bu k k8 nk by simp
        qed
        subgoal using k k8 by simp
        done
    qed
    done
qed



subsection \<open>The trailer, conversely\<close>

definition w32_of :: "byte list \<Rightarrow> 32 word" where
  "w32_of xs = ((UCAST(8 \<rightarrow> 32) (xs ! 0) || (UCAST(8 \<rightarrow> 32) (xs ! 1) << 8)) || (UCAST(8 \<rightarrow> 32) (xs ! 2) << 16)) ||
     (UCAST(8 \<rightarrow> 32) (xs ! 3) << 24)"

lemma w32_bytes:
  fixes a b c d :: byte
  defines "w \<equiv> ((UCAST(8 \<rightarrow> 32) a || (UCAST(8 \<rightarrow> 32) b << 8)) || (UCAST(8 \<rightarrow> 32) c << 16)) || (UCAST(8 \<rightarrow> 32) d << 24)"
  shows "UCAST(32 \<rightarrow> 8) w = a" "UCAST(32 \<rightarrow> 8) (drop_bit 8 w) = b"
    "UCAST(32 \<rightarrow> 8) (drop_bit 16 w) = c" "UCAST(32 \<rightarrow> 8) (drop_bit 24 w) = d"
  unfolding w_def by (rule bit_word_eqI; auto simp: bit_simps dest: bit_imp_le_length)+

lemma le32_w32_of:
  assumes l: "length xs = 4"
  shows "le32 (w32_of xs) = xs"
proof -
  have u: "[0..<4] = [0, 1, 2, 3 :: nat]"
    by (simp add: upt_rec)
  have x: "xs = [xs ! 0, xs ! 1, xs ! 2, xs ! 3]"
    by (rule nth_equalityI) (use l in \<open>auto simp: less_Suc_eq numeral_eq_Suc nth_Cons'\<close>)
  have "le32 (w32_of xs) = [xs ! 0, xs ! 1, xs ! 2, xs ! 3]"
    unfolding le32_def u w32_of_def using w32_bytes[of "xs ! 0" "xs ! 1" "xs ! 2" "xs ! 3"] by simp
  then show ?thesis
    using x by simp
qed

lemma ulg_of_u32_inj:
  fixes a b :: "32 word"
  assumes "(ulg_of_u32 a :: ulg) = ulg_of_u32 b"
  shows "a = b"
proof -
  have "unat (ulg_of_u32 a :: ulg) = unat (ulg_of_u32 b :: ulg)"
    using assms by (rule arg_cong)
  then have "unat a = unat b"
    by (simp add: unat_ucast_up_simp)
  then show ?thesis
    by (rule word_unat_eq_iff[THEN iffD2])
qed



lemma trailer_conv:
  fixes buf :: "8 word[24]"
  assumes b: "\<forall>j<8. buf.[j] = cs ! (q + j)" and ql: "q + 8 \<le> length cs"
    and xc: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[0]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[Suc 0]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[2]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[3]) << 8)) << 16) =
      ulg_of_u32 c"
    and xl: "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[4]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[5]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[6]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[7]) << 8)) << 16)) (int n)"
  shows "take 4 (drop q cs) = le32 c" "take 4 (drop (q + 4) cs) = le32 (word_of_nat n)"
proof -
  define w1 where "w1 = w32_of (take 4 (drop q cs))"
  define w2 where "w2 = w32_of (take 4 (drop (q + 4) cs))"
  have l1: "take 4 (drop q cs) = le32 w1" and l2: "take 4 (drop (q + 4) cs) = le32 w2"
    using le32_w32_of[of "take 4 (drop q cs)"] le32_w32_of[of "take 4 (drop (q + 4) cs)"] ql
    by (simp_all add: w1_def w2_def)
  note tc = trailer_check[OF b ql l1 l2]
  have "ulg_of_u32 w1 = ulg_of_u32 c"
    using tc(1) xc by simp
  then have "w1 = c"
    by (rule ulg_of_u32_inj)
  then show "take 4 (drop q cs) = le32 c"
    using l1 by simp
  have "ulg_of_u32 w2 = ulg_of_u32 (word_of_nat n)"
    using tc(2) xl len_eq_of_nat[of n] by (metis word_uint_eq_iff)
  then have "w2 = word_of_nat n"
    by (rule ulg_of_u32_inj)
  then show "take 4 (drop (q + 4) cs) = le32 (word_of_nat n)"
    using l2 by simp
qed

end

end
