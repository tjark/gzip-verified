theory Unzip_Huft_Entry
  imports Unzip_Huft_Sort Huft_Table
begin

section \<open>\<open>huft_entry\<close>: entering one code\<close>

subsection \<open>Bits of reversed numbers\<close>

lemma bit_bits_nat: "bit (bits_nat xs) b \<longleftrightarrow> b < length xs \<and> xs ! b"
proof (induction xs arbitrary: b)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases b)
    case 0
    then show ?thesis by (cases x) (simp_all add: bit_iff_odd)
  next
    case (Suc b')
    have "bit (of_bool x + 2 * bits_nat xs) (Suc b') = bit (bits_nat xs) b'"
      by (cases x) (simp_all add: bit_Suc)
    then show ?thesis
      using Cons Suc by simp
  qed
qed

lemma bit_rv: "bit (rv k c) b \<longleftrightarrow> b < k \<and> bit c (k - Suc b)"
  by (auto simp: rv_def bit_bits_nat msb_bits_def)

lemma rv_xor: "rv k (a XOR b) = rv k a XOR rv k b"
  by (rule bit_eqI) (auto simp: bit_rv bit_xor_iff)

lemma rv_pow: "t < k \<Longrightarrow> rv k (2 ^ t) = 2 ^ (k - Suc t)"
  by (rule bit_eqI) (auto simp: bit_rv bit_exp_iff)

lemma rv_0 [simp]: "rv k 0 = 0"
  by (rule bit_eqI) (simp add: bit_rv)

text \<open>Clearing the low \<open>t\<close> bits.\<close>

definition clr :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "clr t c = c div 2 ^ t * 2 ^ t"

lemma bit_clr: "bit (clr t c) b \<longleftrightarrow> t \<le> b \<and> bit c b"
  by (auto simp: clr_def bit_simps simp flip: push_bit_eq_mult drop_bit_eq_div)

lemma clr_0 [simp]: "clr 0 c = c"
  by (simp add: clr_def)

lemma clr_step: "bit c t \<Longrightarrow> clr (Suc t) c = clr t c XOR 2 ^ t"
  by (rule bit_eqI) (auto simp: bit_clr bit_xor_iff bit_exp_iff)

lemma clr_incr:
  assumes "\<forall>u < t. bit c u" "\<not> bit c t"
  shows "c + 1 = clr t c XOR 2 ^ t"
proof -
  have "c = clr t c + (2 ^ t - 1)"
  proof -
    have "c mod 2 ^ t = 2 ^ t - 1"
    proof -
      have "take_bit t c = mask t"
        using assms(1) by (intro bit_eqI) (auto simp: bit_take_bit_iff bit_mask_iff)
      then show ?thesis
        by (simp add: take_bit_eq_mod mask_eq_exp_minus_1)
    qed
    moreover have "c div 2 ^ t * 2 ^ t + c mod 2 ^ t = c"
      by (rule div_mult_mod_eq)
    ultimately show ?thesis
      by (simp add: clr_def)
  qed
  moreover have "clr t c XOR 2 ^ t = clr t c + 2 ^ t"
  proof -
    have "\<not> bit (clr t c) t"
      using assms(2) by (simp add: bit_clr)
    then have "clr t c AND 2 ^ t = 0"
      by (intro bit_eqI) (auto simp: bit_and_iff bit_exp_iff)
    then show ?thesis
      by (simp add: disjunctive_add_eq_xor)
  qed
  moreover have "0 < (2::nat) ^ t"
    by simp
  ultimately show ?thesis
    by linarith
qed

lemma clr_all:
  fixes c :: nat
  assumes "\<forall>u < k. bit c u" "c < 2 ^ k"
  shows "clr k c = 0"
  using assms(2) by (simp add: clr_def)

lemma all_ones:
  fixes c :: nat
  assumes "\<forall>u < k. bit c u" "c < 2 ^ k"
  shows "c + 1 = 2 ^ k"
proof -
  have "take_bit k c = mask k"
    using assms(1) by (intro bit_eqI) (auto simp: bit_take_bit_iff bit_mask_iff)
  then have "c = 2 ^ k - 1"
    using assms(2) by (simp add: take_bit_eq_mod mask_eq_exp_minus_1)
  then show ?thesis
    by simp
qed

lemma rv_less32:
  assumes "k \<le> 16"
  shows "rv k c < 2 ^ 32"
proof -
  have "(2::nat) ^ k \<le> 2 ^ 32"
    using assms by (intro power_increasing) simp_all
  then show ?thesis
    using rv_less[of k c] by linarith
qed

lemma word_and_exp_ne0:
  assumes "b < 32"
  shows "((of_nat x :: 32 word) AND 2 ^ b \<noteq> 0) \<longleftrightarrow> bit x b"
  using assms by (simp add: and_exp_eq_0_iff_not_bit bit_of_nat_iff)

lemma pow_shiftr1:
  assumes "Suc e < 32"
  shows "(2::32 word) ^ Suc e >> 1 = 2 ^ e"
  using assms by (intro bit_eqI) (auto simp: bit_simps)

lemma one_shiftr1: "(1::32 word) >> 1 = 0"
  by simp

context gzip_all_global_addresses
begin

subsection \<open>The reversed increment\<close>

lemma bwinc_loop:
  fixes s :: lifted_globals
  assumes k: "1 \<le> k" "k \<le> 16" and c: "c < 2 ^ k" and i: "hb_i_'' s = of_nat (rv k c)"
  shows "(whileLoop (\<lambda>j s. hb_i_'' s AND j \<noteq> 0)
      (\<lambda>j. do { modify (hb_i_''_update (\<lambda>a. a XOR j)); return (j >> 1) }) (2 ^ (k - 1))
      :: (32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>j. r = Result j \<and> t = s\<lparr>hb_i_'' := hb_i_'' t\<rparr> \<and>
       hb_i_'' t XOR j = of_nat (if c + 1 < 2 ^ k then rv k (c + 1) else 0)\<rbrace>"
proof -
  define I where "I = (\<lambda>(j :: 32 word) (t :: lifted_globals). \<exists>tt \<le> k. (\<forall>u < tt. bit c u) \<and>
    hb_i_'' t = of_nat (rv k (clr tt c)) \<and> j = (if tt < k then 2 ^ (k - Suc tt) else 0) \<and>
    t = s\<lparr>hb_i_'' := hb_i_'' t\<rparr>)"
  have jw: "(2 :: 32 word) ^ b = of_nat (2 ^ b)" for b
    by simp
  have cond: "(hb_i_'' t AND j \<noteq> 0) \<longleftrightarrow> tt < k \<and> bit c tt"
    if "hb_i_'' t = of_nat (rv k (clr tt c))" "j = (if tt < k then 2 ^ (k - Suc tt) else 0)" for t j tt
  proof (cases "tt < k")
    case True
    have "(hb_i_'' t AND j \<noteq> 0) \<longleftrightarrow> bit (rv k (clr tt c)) (k - Suc tt)"
      using that True k by (simp add: word_and_exp_ne0)
    also have "\<dots> \<longleftrightarrow> bit c tt"
      using True by (simp add: bit_rv bit_clr Suc_diff_Suc)
    finally show ?thesis
      using True by simp
  qed (use that in simp)
  show ?thesis
  proof (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(j, t). unat j)"])
    show "wf (measure (\<lambda>(j, t). unat j))"
      by simp
    show "I (2 ^ (k - 1)) s"
      unfolding I_def using i k by (intro exI[of _ 0]) (simp add: Suc_diff_Suc)
  next
    fix j t assume nc: "\<not> (hb_i_'' t AND j \<noteq> 0)" and inv: "I j t"
    obtain tt where tt: "tt \<le> k" "\<forall>u < tt. bit c u" "hb_i_'' t = of_nat (rv k (clr tt c))"
      "j = (if tt < k then 2 ^ (k - Suc tt) else 0)" "t = s\<lparr>hb_i_'' := hb_i_'' t\<rparr>"
      using inv unfolding I_def by blast
    have nb: "\<not> (tt < k \<and> bit c tt)"
      using nc cond[OF tt(3,4)] by simp
    show "\<exists>j'. Result j = Result j' \<and> t = s\<lparr>hb_i_'' := hb_i_'' t\<rparr> \<and>
        hb_i_'' t XOR j' = of_nat (if c + 1 < 2 ^ k then rv k (c + 1) else 0)"
    proof (cases "tt < k")
      case True
      then have nbit: "\<not> bit c tt"
        using nb by simp
      have inc: "c + 1 = clr tt c XOR 2 ^ tt"
        by (rule clr_incr[OF tt(2) nbit])
      have lt: "c + 1 < 2 ^ k"
      proof (rule ccontr)
        assume "\<not> c + 1 < 2 ^ k"
        then have "c = 2 ^ k - 1"
          using c by simp
        moreover have "bit (mask k :: nat) tt"
          using True by (simp add: bit_mask_iff)
        ultimately have "bit c tt"
          by (simp add: mask_eq_exp_minus_1)
        then show False
          using nbit by simp
      qed
      have "hb_i_'' t XOR j = of_nat (rv k (clr tt c) XOR rv k (2 ^ tt))"
        using tt(3,4) True rv_pow[OF True] by (simp add: of_nat_xor_eq)
      also have "\<dots> = of_nat (rv k (c + 1))"
        unfolding inc rv_xor ..
      finally show ?thesis
        using lt tt(5) by simp
    next
      case False
      then have tk: "tt = k"
        using tt(1) by simp
      then have "c + 1 = 2 ^ k"
        using all_ones tt(2) c by simp
      moreover have "clr k c = 0"
        using clr_all tt(2) c tk by simp
      ultimately show ?thesis
        using tt(3,4,5) tk by simp
    qed
  next
    fix j t assume cnd: "hb_i_'' t AND j \<noteq> 0" and inv: "I j t"
    obtain tt where tt: "tt \<le> k" "\<forall>u < tt. bit c u" "hb_i_'' t = of_nat (rv k (clr tt c))"
      "j = (if tt < k then 2 ^ (k - Suc tt) else 0)" "t = s\<lparr>hb_i_'' := hb_i_'' t\<rparr>"
      using inv unfolding I_def by blast
    have b: "tt < k" "bit c tt"
      using cnd cond[OF tt(3,4)] by simp_all
    have jv: "j = 2 ^ (k - Suc tt)"
      using tt(4) b by simp
    have nx: "hb_i_'' t XOR j = of_nat (rv k (clr (Suc tt) c))"
      using tt(3) jv rv_pow[OF b(1)] clr_step[OF b(2)] by (simp add: of_nat_xor_eq rv_xor)
    have js: "j >> 1 = (if Suc tt < k then 2 ^ (k - Suc (Suc tt)) else 0)"
    proof (cases "Suc tt < k")
      case True
      then have "k - Suc tt = Suc (k - Suc (Suc tt))"
        by simp
      moreover have "Suc (k - Suc (Suc tt)) < 32"
        using True k by simp
      ultimately show ?thesis
        using jv True pow_shiftr1 by simp
    next
      case False
      then have "k - Suc tt = 0"
        by simp
      then show ?thesis
        using jv False by simp
    qed
    have j0: "j \<noteq> 0"
      using cnd by auto
    have "unat (j >> 1) < unat j"
      using j0 by (simp add: shiftr_div_2n' unat_gt_0)
    moreover have "I (j >> 1) (hb_i_''_update (\<lambda>a. a XOR j) t)"
      unfolding I_def using tt b nx js
      by (intro exI[of _ "Suc tt"]) (auto simp: less_Suc_eq)
    ultimately show "do { modify (hb_i_''_update (\<lambda>a. a XOR j)); return (j >> 1) } \<bullet> t
        \<lbrace>\<lambda>r ta. \<forall>b. r = Result b \<longrightarrow> I b ta \<and> ((b, ta), j, t) \<in> measure (\<lambda>(j, t). unat j)\<rbrace>"
      by runs_to_vcg
  qed
qed


end

subsection \<open>Small signed words\<close>

lemma sint_of_nat_small:
  assumes "x < 2 ^ 31"
  shows "sint (of_nat x :: 32 signed word) = int x"
proof -
  have "uint (of_nat x :: 32 signed word) = int x"
    using assms by (simp add: uint_nat unat_of_nat_eq)
  then show ?thesis
    using assms by (simp add: sint_uint signed_take_bit_int_eq_self)
qed

lemma unat_of_nat_small32:
  "x < 2 ^ 32 \<Longrightarrow> unat (of_nat x :: 32 signed word) = x"
  by (simp add: unat_of_nat_eq)

lemma sle_of_nat_small:
  "x < 2 ^ 31 \<Longrightarrow> y < 2 ^ 31 \<Longrightarrow> (of_nat x :: 32 signed word) \<le>s of_nat y \<longleftrightarrow> x \<le> y"
  by (simp add: word_sle_eq sint_of_nat_small)

lemma sless_of_nat_small:
  "x < 2 ^ 31 \<Longrightarrow> y < 2 ^ 31 \<Longrightarrow> (of_nat x :: 32 signed word) <s of_nat y \<longleftrightarrow> x < y"
  by (simp add: word_sless_alt sint_of_nat_small)

lemma of_nat_sub_signed:
  "y \<le> x \<Longrightarrow> (of_nat x :: 32 signed word) - of_nat y = of_nat (x - y)"
  by (simp add: of_nat_diff)

lemma pow_signed: "w < 31 \<Longrightarrow> sint ((2 :: 32 signed word) ^ w) = 2 ^ w"
proof -
  assume w: "w < 31"
  have "(2 :: 32 signed word) ^ w = of_nat (2 ^ w)"
    by simp
  moreover have "(2::nat) ^ w < 2 ^ 31"
    using w by (intro power_strict_increasing) simp_all
  ultimately show ?thesis
    using sint_of_nat_small[of "2 ^ w"] by simp
qed

lemma and_pow_minus1: "unat ((i :: 32 word) AND 2 ^ w - 1) = unat i mod 2 ^ w"
  using unat_and_mask_mod[of i w] by (simp add: mask_eq_exp_minus_1)

context gzip_all_global_addresses
begin

subsection \<open>Splitting \<open>huft_entry\<close>\<close>

definition entry_head :: "(huft_C, lifted_globals) res_monad" where
  "entry_head = do {
       r \<leftarrow> unknown;
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_k_'' s) - sint (hb_w_'' s));
     guard (\<lambda>s. sint (hb_k_'' s) - sint (hb_w_'' s) \<le> INT_MAX);
     r \<leftarrow> gets (\<lambda>s. b_C_update (\<lambda>r. SCAST(32 signed \<rightarrow> 8) (hb_k_'' s) - SCAST(32 signed \<rightarrow> 8) (hb_w_'' s)) r);
     condition (\<lambda>s. hb_n_'' s \<le> hb_p_'' s)
       (return (e_C_update (\<lambda>_. 0x63) r))
       (do {
       guard (\<lambda>s. hb_p_'' s < 0x120);
     condition (\<lambda>s. hb_v_'' s.[unat (hb_p_'' s)] < hb_s_'' s)
       (do {
       r \<leftarrow> gets (\<lambda>s. e_C_update (\<lambda>a. if hb_v_'' s.[unat (hb_p_'' s)] < 0x100 then SCAST(32 signed \<rightarrow> 8) 0x10 else SCAST(32 signed \<rightarrow> 8) 0xF) r);
     r \<leftarrow> gets (\<lambda>s. n_C_update (\<lambda>r. UCAST(32 \<rightarrow> 16) (hb_v_'' s.[unat (hb_p_'' s)])) r);
     modify (hb_p_''_update (\<lambda>a. a + 1));
     return r
     })
       (do {
       guard (\<lambda>s. IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s)));
     guard (\<lambda>s. IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s)));
     r \<leftarrow> gets (\<lambda>s. e_C_update (\<lambda>r. UCAST(16 \<rightarrow> 8) (heap_w16 s (hb_e_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s)))) r);
     r \<leftarrow> gets (\<lambda>s. n_C_update (\<lambda>r. heap_w16 s (hb_d_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s))) r);
     modify (hb_p_''_update (\<lambda>a. a + 1));
     return r
     })
     })
   }"

definition entry_tail :: "huft_C \<Rightarrow> (unit, lifted_globals) res_monad" where
  "entry_tail r = do {
     guard (\<lambda>s. 0 \<le>s hb_k_'' s - hb_w_'' s);
     guard (\<lambda>s. (2::nat) ^ unat (hb_k_'' s - hb_w_'' s) < 2147483648);
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_k_'' s) - sint (hb_w_'' s));
     guard (\<lambda>s. sint (hb_k_'' s) - sint (hb_w_'' s) \<le> INT_MAX);
     guard (\<lambda>s. 0 \<le>s hb_w_'' s);
     guard (\<lambda>s. hb_w_'' s <s 0x20);
     f \<leftarrow> gets (\<lambda>s. 2 ^ unat (hb_k_'' s - hb_w_'' s));
     j \<leftarrow> gets (\<lambda>s. hb_i_'' s >> unat (hb_w_'' s));
     j \<leftarrow> whileLoop (\<lambda>j s. j < hb_z_'' s)
       (\<lambda>j. do {
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (hb_q_'' s + j)));
     modify (\<lambda>s. heap_huft_C_update (\<lambda>h. h(huft_pool_'' s +\<^sub>p uint (hb_q_'' s + j) := r)) s);
     return (j + f)
     }) j;
     guard (\<lambda>s. 0 \<le>s hb_k_'' s - 1);
     guard (\<lambda>s. (2::nat) ^ unat (hb_k_'' s - 1) < 2147483648);
     guard (\<lambda>s. - INT_MAX - 1 < sint (hb_k_'' s));
     guard (\<lambda>s. sint (hb_k_'' s) \<le> INT_MAX + 1);
     j \<leftarrow> gets (\<lambda>s. 2 ^ unat (hb_k_'' s - 1));
     j \<leftarrow> whileLoop (\<lambda>j s. hb_i_'' s && j \<noteq> 0)
       (\<lambda>j. do {
       modify (hb_i_''_update (\<lambda>a. a xor j));
     return (j >> 1)
     }) j;
     modify (hb_i_''_update (\<lambda>a. a xor j));
     guard (\<lambda>s. hb_h_'' s <s 0x11);
     guard (\<lambda>s. 0 \<le>s hb_h_'' s);
     guard (\<lambda>s. - INT_MAX - 1 < sint ((2::32 signed word) ^ unat (hb_w_'' s)));
     guard (\<lambda>s. sint ((2::32 signed word) ^ unat (hb_w_'' s)) \<le> INT_MAX + 1);
     guard (\<lambda>s. 0 \<le>s hb_w_'' s);
     guard (\<lambda>s. (2::nat) ^ unat (hb_w_'' s) < 2147483648);
     whileLoop (\<lambda>_ s. hb_i_'' s && 2 ^ unat (hb_w_'' s) - 1 \<noteq> hb_x_'' s.[unat (hb_h_'' s)])
       (\<lambda>_. do {
       guard (\<lambda>s. - INT_MAX - 1 < sint (hb_h_'' s));
     guard (\<lambda>s. sint (hb_h_'' s) \<le> INT_MAX + 1);
     modify (hb_h_''_update (\<lambda>a. a - 1));
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_w_'' s) - sint (hb_l_'' s));
     guard (\<lambda>s. sint (hb_w_'' s) - sint (hb_l_'' s) \<le> INT_MAX);
     modify (\<lambda>s. hb_w_''_update (\<lambda>a. a - hb_l_'' s) s);
     guard (\<lambda>s. hb_h_'' s <s 0x11);
     guard (\<lambda>s. 0 \<le>s hb_h_'' s);
     guard (\<lambda>s. - INT_MAX - 1 < sint ((2::32 signed word) ^ unat (hb_w_'' s)));
     guard (\<lambda>s. sint ((2::32 signed word) ^ unat (hb_w_'' s)) \<le> INT_MAX + 1);
     guard (\<lambda>s. 0 \<le>s hb_w_'' s);
     guard (\<lambda>s. (2::nat) ^ unat (hb_w_'' s) < 2147483648)
     }) ()
   }"

lemma huft_entry_split: "huft_entry' = do { r \<leftarrow> entry_head; entry_tail r }"
  unfolding huft_entry'_def entry_head_def entry_tail_def by (simp add: bind_assoc)


text \<open>The value of the entry: \<open>(e, n)\<close>.\<close>

definition hval :: "lifted_globals \<Rightarrow> nat \<times> nat" where
  "hval s = (if hb_n_'' s \<le> hb_p_'' s then (99, 0) else
     let v = hb_v_'' s.[unat (hb_p_'' s)] in
     if v < hb_s_'' s then (if v < 0x100 then 16 else 15, unat (UCAST(32 \<rightarrow> 16) v))
     else (unat (UCAST(16 \<rightarrow> 8) (heap_w16 s (hb_e_'' s +\<^sub>p uint (v - hb_s_'' s)))),
           unat (heap_w16 s (hb_d_'' s +\<^sub>p uint (v - hb_s_'' s)))))"

lemma scast_small: "SCAST(32 signed \<rightarrow> 8) (of_nat k) = (of_nat k :: 8 word)"
  by (rule bit_eqI) (auto simp: bit_simps)

lemma scast_sub_small:
  assumes "w < k" "k \<le> 16"
  shows "unat (SCAST(32 signed \<rightarrow> 8) (of_nat k) - SCAST(32 signed \<rightarrow> 8) (of_nat w)) = k - w"
proof -
  have e: "(of_nat k :: 8 word) - of_nat w = of_nat (k - w)"
    using assms(1) by (metis of_nat_diff less_imp_le)
  have "unat (of_nat (k - w) :: 8 word) = k - w"
    by (rule unat_of_nat_eq) (use assms in simp)
  then show ?thesis
    by (simp only: scast_small e)
qed

lemma entry_head_correct:
  assumes kw: "hb_k_'' s = of_nat k" "hb_w_'' s = of_nat w" "w < k" "k \<le> 16"
    and p: "hb_p_'' s < hb_n_'' s \<Longrightarrow> hb_p_'' s < 0x120"
    and g: "hb_p_'' s < hb_n_'' s \<Longrightarrow> \<not> hb_v_'' s.[unat (hb_p_'' s)] < hb_s_'' s \<Longrightarrow>
      IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s)) \<and>
      IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' s.[unat (hb_p_'' s)] - hb_s_'' s))"
  shows "entry_head \<bullet> s \<lbrace>\<lambda>r t. \<exists>rr. r = Result rr \<and>
     (\<exists>n' t'. ent_of rr = (fst (hval s), k - w, n', t') \<and> (hb_p_'' s < hb_n_'' s \<longrightarrow> n' = snd (hval s))) \<and>
     t = s\<lparr>hb_p_'' := (if hb_p_'' s < hb_n_'' s then hb_p_'' s + 1 else hb_p_'' s)\<rparr>\<rbrace>"
proof -
  have sk: "sint (hb_k_'' s) = int k" "sint (hb_w_'' s) = int w"
    using kw by (simp_all add: sint_of_nat_small)
  have b: "unat (SCAST(32 signed \<rightarrow> 8) (hb_k_'' s) - SCAST(32 signed \<rightarrow> 8) (hb_w_'' s)) = k - w"
    using scast_sub_small[OF kw(3,4)] kw by simp
  show ?thesis
    unfolding entry_head_def
    apply runs_to_vcg
    using sk b p g kw(3,4) by (auto simp: hval_def ent_of_def INT_MAX_def Let_def not_le)
qed


lemma ptr_add_inj_huft:
  fixes p :: "huft_C ptr"
  assumes "p +\<^sub>p int i = p +\<^sub>p int j" "i < 0x40000" "j < 0x40000"
  shows "i = j"
proof -
  have e: "(word_of_nat i :: addr) * 8 = word_of_nat j * 8"
    using assms(1) by (simp add: ptr_add_def)
  have "(word_of_nat (i * 8) :: addr) = word_of_nat (j * 8)"
    using e by (metis of_nat_mult of_nat_numeral)
  then have "take_bit LENGTH(addr_bitsize) (i * 8) = take_bit LENGTH(addr_bitsize) (j * 8)"
    by (simp only: word_of_nat_eq_iff)
  moreover have "take_bit LENGTH(addr_bitsize) (i * 8) = i * 8" "take_bit LENGTH(addr_bitsize) (j * 8) = j * 8"
    using assms(2,3) by (simp_all add: take_bit_nat_eq_self_iff)
  ultimately show ?thesis
    by simp
qed

lemma pool_of_heap_upd:
  assumes x0: "x0 < 0x40000" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x0)"
  shows "pool_of (heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int x0 := r)) u) = (pool_of u)(x0 := Some (ent_of r))"
proof
  fix x
  let ?u = "heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int x0 := r)) u"
  have v: "IS_VALID(huft_C) ?u = IS_VALID(huft_C) u" "huft_pool_'' ?u = huft_pool_'' u"
    by simp_all
  show "pool_of ?u x = ((pool_of u)(x0 := Some (ent_of r))) x"
  proof (cases "x = x0")
    case True
    then show ?thesis
      using x0 v by (simp add: pool_of_def)
  next
    case False
    show ?thesis
    proof (cases "x < 0x40000")
      case True
      then have "huft_pool_'' u +\<^sub>p int x \<noteq> huft_pool_'' u +\<^sub>p int x0"
        using ptr_add_inj_huft x0(1) False by blast
      then have "heap_huft_C ?u (huft_pool_'' u +\<^sub>p int x) = heap_huft_C u (huft_pool_'' u +\<^sub>p int x)"
        by simp
      then show ?thesis
        using False v by (simp add: pool_of_def)
    next
      case False
      then show ?thesis
        using \<open>x \<noteq> x0\<close> v by (simp add: pool_of_def)
    qed
  qed
qed


definition incv :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "incv k c = (if c + 1 < 2 ^ k then rv k (c + 1) else 0)"

lemma fill_set:
  fixes J0 F Z tt :: nat
  assumes "J0 < F" "Z \<le> J0 + tt * F" "tt = 0 \<or> J0 + (tt - 1) * F < Z"
  shows "(\<exists>t' < tt. j = J0 + t' * F) \<longleftrightarrow> j < Z \<and> j mod F = J0"
proof
  assume "\<exists>t' < tt. j = J0 + t' * F"
  then obtain t' where t': "t' < tt" "j = J0 + t' * F"
    by blast
  have "J0 + t' * F \<le> J0 + (tt - 1) * F"
    using t'(1) by (intro add_left_mono mult_right_mono) simp_all
  moreover have "J0 + (tt - 1) * F < Z"
    using assms(3) t'(1) by auto
  ultimately have "j < Z"
    using t'(2) by linarith
  moreover have "j mod F = J0"
    using t'(2) assms(1) by simp
  ultimately show "j < Z \<and> j mod F = J0"
    by simp
next
  assume a: "j < Z \<and> j mod F = J0"
  define t' where "t' = j div F"
  have j: "j = J0 + t' * F"
    using a div_mult_mod_eq[of j F] by (simp add: t'_def)
  have "t' < tt"
  proof (rule ccontr)
    assume "\<not> t' < tt"
    then have "tt \<le> t'"
      by simp
    then have "tt * F \<le> t' * F"
      by (rule mult_right_mono) simp
    then show False
      using assms(2) a j by linarith
  qed
  then show "\<exists>t' < tt. j = J0 + t' * F"
    using j by blast
qed

definition pool_valid :: "lifted_globals \<Rightarrow> bool" where
  "pool_valid u \<longleftrightarrow> (\<forall>x < 0x40000. IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x))"

definition bmatch :: "lifted_globals \<Rightarrow> 32 word \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "bmatch u iv L h \<longleftrightarrow> unat iv mod 2 ^ (h * L) = unat (hb_x_'' u.[h])"

lemma bcond:
  assumes "hb_w_'' x = of_nat (h * L)" "hb_h_'' x = of_nat h" "hb_x_'' x = hb_x_'' s" "h * L < 31" "h < 17"
  shows "(hb_i_'' x AND 2 ^ unat (hb_w_'' x) - 1 \<noteq> hb_x_'' x.[unat (hb_h_'' x)]) \<longleftrightarrow>
    \<not> bmatch s (hb_i_'' x) L h"
proof -
  have uw1: "unat (hb_w_'' x) = h * L"
    unfolding assms(1) by (rule unat_of_nat_eq) (use assms(4) in simp)
  have uw2: "unat (hb_h_'' x) = h"
    unfolding assms(2) by (rule unat_of_nat_eq) (use assms(5) in simp)
  have e1: "(hb_i_'' x AND 2 ^ unat (hb_w_'' x) - 1 = hb_x_'' x.[unat (hb_h_'' x)]) \<longleftrightarrow>
      unat (hb_i_'' x AND 2 ^ unat (hb_w_'' x) - 1) = unat (hb_x_'' x.[unat (hb_h_'' x)])"
    by (rule word_unat_eq_iff)
  have e2: "unat (hb_i_'' x AND 2 ^ unat (hb_w_'' x) - 1) = unat (hb_i_'' x) mod 2 ^ (h * L)"
    by (simp only: and_pow_minus1 uw1)
  have e3: "unat (hb_x_'' x.[unat (hb_h_'' x)]) = unat (hb_x_'' s.[h])"
    by (simp only: assms(3) uw2)
  show ?thesis
    unfolding e1 e2 e3 bmatch_def ..
qed

definition te_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "te_erase y = y\<lparr>heap_huft_C := undefined, hb_i_'' := 0, hb_h_'' := 0, hb_w_'' := 0\<rparr>"

lemma te_erase_upd [simp]:
  "te_erase (heap_huft_C_update f y) = te_erase y" "te_erase (hb_i_''_update f1 y) = te_erase y"
  "te_erase (hb_h_''_update f2 y) = te_erase y" "te_erase (hb_w_''_update f3 y) = te_erase y"
  by (simp_all add: te_erase_def)

lemma te_erase_eq:
  assumes "te_erase y = te_erase s"
  shows "y = s\<lparr>heap_huft_C := heap_huft_C y, hb_i_'' := hb_i_'' y, hb_h_'' := hb_h_'' y, hb_w_'' := hb_w_'' y\<rparr>"
proof -
  have "y = (te_erase y)\<lparr>heap_huft_C := heap_huft_C y, hb_i_'' := hb_i_'' y, hb_h_'' := hb_h_'' y, hb_w_'' := hb_w_'' y\<rparr>"
    by (simp add: te_erase_def)
  also have "\<dots> = (te_erase s)\<lparr>heap_huft_C := heap_huft_C y, hb_i_'' := hb_i_'' y, hb_h_'' := hb_h_'' y, hb_w_'' := hb_w_'' y\<rparr>"
    by (simp only: assms)
  also have "\<dots> = s\<lparr>heap_huft_C := heap_huft_C y, hb_i_'' := hb_i_'' y, hb_h_'' := hb_h_'' y, hb_w_'' := hb_w_'' y\<rparr>"
    by (simp add: te_erase_def)
  finally show ?thesis .
qed

lemma entry_tail_correct:
  fixes s :: lifted_globals
  assumes kw: "hb_k_'' s = of_nat k" "hb_w_'' s = of_nat w" "hb_h_'' s = of_nat H" "hb_l_'' s = of_nat L"
      "w = H * L" "1 \<le> L" "w < k" "k \<le> 16" "H \<le> 16"
    and z: "unat (hb_z_'' s) = 2 ^ zb" "k \<le> w + zb" "zb \<le> 16"
    and q: "unat (hb_q_'' s) = q" "q + 2 ^ zb \<le> 0x40000"
    and pv: "pool_valid s"
    and i: "hb_i_'' s = of_nat (rv k c)" "c < 2 ^ k"
    and x0: "hb_x_'' s.[0] = 0"
  shows "entry_tail r \<bullet> s \<lbrace>\<lambda>res t. res = Result () \<and>
     pool_of t = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod 2 ^ (k - w) = rv k c div 2 ^ w)
       then Some (ent_of r) else pool_of s x) \<and>
     hb_i_'' t = of_nat (incv k c) \<and>
     (\<exists>h'. h' \<le> H \<and> hb_h_'' t = of_nat h' \<and> hb_w_'' t = of_nat (h' * L) \<and> bmatch s (hb_i_'' t) L h' \<and>
        (\<forall>h''. h' < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (hb_i_'' t) L h'')) \<and>
     t = s\<lparr>heap_huft_C := heap_huft_C t, hb_i_'' := hb_i_'' t, hb_h_'' := hb_h_'' t, hb_w_'' := hb_w_'' t\<rparr> \<and>
     pool_valid t\<rbrace>"
proof -
  have kw': "k - w \<le> 16" "w < 32"
    using kw(7,8) by simp_all
  have hkw: "hb_k_'' s - hb_w_'' s = of_nat (k - w)"
    unfolding kw(1,2) using kw(7) by (metis of_nat_sub_signed less_imp_le)
  have ukw: "unat (hb_k_'' s - hb_w_'' s) = k - w"
    unfolding hkw by (rule unat_of_nat_eq) (use kw' in simp)
  have uw: "unat (hb_w_'' s) = w"
    unfolding kw(2) by (rule unat_of_nat_eq) (use kw(7,8) in simp)
  have sk1: "sint (hb_k_'' s) = int k" "sint (hb_w_'' s) = int w"
    unfolding kw(1,2) by (rule sint_of_nat_small, use kw(7,8) in simp)+
  have sk3: "sint (hb_k_'' s - hb_w_'' s) = int (k - w)"
    unfolding hkw by (rule sint_of_nat_small) (use kw' in simp)
  note sk = sk1 sk3
  have pkw: "(2::nat) ^ (k - w) < 2147483648"
  proof -
    have "(2::nat) ^ (k - w) \<le> 2 ^ 16"
      using kw' by (intro power_increasing) simp_all
    then show ?thesis
      by simp
  qed
  define F where "F = (2::nat) ^ (k - w)"
  define J0 where "J0 = rv k c div 2 ^ w"
  have J0F: "J0 < F"
  proof -
    have "rv k c < 2 ^ w * 2 ^ (k - w)"
      using rv_less[of k c] kw(7) by (simp flip: power_add)
    then show ?thesis
      by (simp add: J0_def F_def div_less_iff_less_mult mult.commute)
  qed
  have Fz: "F \<le> 2 ^ zb"
    using z kw(7) unfolding F_def by (intro power_increasing) simp_all
  have uj0: "unat (hb_i_'' s >> unat (hb_w_'' s)) = J0"
    using i uw rv_less32[OF kw(8)] by (simp add: shiftr_div_2n' unat_of_nat_eq J0_def)
  have uF: "unat ((2 :: 32 word) ^ unat (hb_k_'' s - hb_w_'' s)) = F"
    using ukw kw' by (simp add: F_def unat_power_lower)
  show ?thesis
    unfolding entry_tail_def
    apply runs_to_vcg
    subgoal using sk by (simp add: word_sle_eq)
    subgoal using ukw pkw by simp
    subgoal using sk kw(7,8) by (simp add: INT_MAX_def)
    subgoal using sk kw(7,8) by (simp add: INT_MAX_def)
    subgoal using sk by (simp add: word_sle_eq)
    subgoal using sk kw' by (simp add: word_sless_alt)
    apply (rule runs_to_whileLoop_res'[where
          I = "\<lambda>j u. \<exists>tt. unat j = J0 + tt * F \<and> (tt = 0 \<or> J0 + (tt - 1) * F < 2 ^ zb) \<and>
            u = s\<lparr>heap_huft_C := heap_huft_C u\<rparr> \<and>
            pool_of u = (\<lambda>x. if x < 0x40000 \<and> (\<exists>t' < tt. x = q + (J0 + t' * F)) then Some (ent_of r) else pool_of s x)"
          and R = "measure (\<lambda>(j, u). 2 ^ zb + F - unat j)"])
    subgoal by simp
    subgoal using uj0 by (intro exI[of _ 0]) simp
    prefer 2
    subgoal premises bp for j u
    proof -
      obtain tt where tt: "unat j = J0 + tt * F" "tt = 0 \<or> J0 + (tt - 1) * F < 2 ^ zb"
        "u = s\<lparr>heap_huft_C := heap_huft_C u\<rparr>"
        "pool_of u = (\<lambda>x. if x < 0x40000 \<and> (\<exists>t' < tt. x = q + (J0 + t' * F)) then Some (ent_of r) else pool_of s x)"
        using bp(2) by blast
      have sel: "hb_z_'' u = hb_z_'' s" "hb_q_'' u = hb_q_'' s" "huft_pool_'' u = huft_pool_'' s"
        "hb_k_'' u = hb_k_'' s" "hb_w_'' u = hb_w_'' s"
        by (subst tt(3), simp)+
      have valid: "IS_VALID(huft_C) u = IS_VALID(huft_C) s"
        by (subst tt(3)) simp
      have jz: "unat j < 2 ^ zb"
        using bp(1) sel z(1) by (simp add: word_less_nat_alt)
      have x0: "q + unat j < 0x40000"
        using jz q(2) by simp
      have uqn: "unat (hb_q_'' u + j) = q + unat j"
        using sel q(1) x0 by (simp add: unat_add_lem[THEN iffD1])
      have uq: "uint (hb_q_'' u + j) = int (q + unat j)"
      proof -
        have "uint (hb_q_'' u + j) = int (unat (hb_q_'' u + j))"
          by (rule uint_nat)
        then show ?thesis
          using uqn by simp
      qed
      have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (q + unat j))"
        using pv x0 unfolding pool_valid_def by blast
      then have vx: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int (q + unat j))"
        by (simp only: valid sel)
      have pu: "pool_of (heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int (q + unat j) := r)) u) =
          (\<lambda>x. if x < 0x40000 \<and> (\<exists>t' < Suc tt. x = q + (J0 + t' * F)) then Some (ent_of r) else pool_of s x)"
      proof -
        have "pool_of (heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int (q + unat j) := r)) u) =
            (pool_of u)(q + unat j := Some (ent_of r))"
          by (rule pool_of_heap_upd[OF x0 vx])
        then show ?thesis
          using tt(4) tt(1) x0 by (auto simp: fun_eq_iff less_Suc_eq)
      qed
      have FF: "unat ((2 :: 32 word) ^ unat (hb_k_'' u - hb_w_'' u)) = F"
        using uF sel by simp
      have b16: "(2::nat) ^ zb \<le> 2 ^ 16"
        using z(3) by (intro power_increasing) simp_all
      have "unat j + unat ((2 :: 32 word) ^ unat (hb_k_'' u - hb_w_'' u)) < 2 ^ LENGTH(32)"
        using FF jz Fz b16 by simp
      then have "unat (j + 2 ^ unat (hb_k_'' u - hb_w_'' u)) = unat j + unat ((2 :: 32 word) ^ unat (hb_k_'' u - hb_w_'' u))"
        by (rule unat_add_lem[THEN iffD1])
      then have nj: "unat (j + 2 ^ unat (hb_k_'' u - hb_w_'' u)) = J0 + Suc tt * F"
        using FF tt(1) by simp
      have nu: "heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int (q + unat j) := r)) u =
          s\<lparr>heap_huft_C := heap_huft_C (heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int (q + unat j) := r)) u)\<rparr>"
        by (subst tt(3)) simp
      show ?thesis
        apply runs_to_vcg
        subgoal using vx uq by simp
        subgoal
          unfolding uq
          using nj pu nu jz tt(1) sel by (intro exI[of _ "Suc tt"]) simp
        subgoal
          using nj tt(1) sel jz J0F by simp
        done
    qed
    subgoal premises pr for jj u
    proof -
      obtain tt where tt: "unat jj = J0 + tt * F" "tt = 0 \<or> J0 + (tt - 1) * F < 2 ^ zb"
        "u = s\<lparr>heap_huft_C := heap_huft_C u\<rparr>"
        "pool_of u = (\<lambda>x. if x < 0x40000 \<and> (\<exists>t' < tt. x = q + (J0 + t' * F)) then Some (ent_of r) else pool_of s x)"
        using pr(2) by blast
      have sel: "hb_z_'' u = hb_z_'' s" "hb_q_'' u = hb_q_'' s" "huft_pool_'' u = huft_pool_'' s"
        "hb_k_'' u = hb_k_'' s" "hb_w_'' u = hb_w_'' s" "hb_i_'' u = hb_i_'' s" "hb_h_'' u = hb_h_'' s"
        "hb_l_'' u = hb_l_'' s" "hb_x_'' u = hb_x_'' s"
        by (subst tt(3), simp)+
      have Zj: "2 ^ zb \<le> unat jj"
        using pr(1) sel z(1) by (simp add: word_less_nat_alt)
      have pool: "pool_of u = (\<lambda>x. if x < 0x40000 \<and> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod 2 ^ (k - w) = rv k c div 2 ^ w)
          then Some (ent_of r) else pool_of s x)"
      proof -
        have fs: "(\<exists>t' < tt. j = J0 + t' * F) \<longleftrightarrow> j < 2 ^ zb \<and> j mod F = J0" for j
          by (rule fill_set[OF J0F]) (use Zj tt(1,2) in simp_all)
        have eqv: "(\<exists>t' < tt. x = q + (J0 + t' * F)) \<longleftrightarrow> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod F = J0)" for x
        proof (cases "q \<le> x")
          case True
          have l: "(\<exists>t' < tt. x = q + (J0 + t' * F)) \<longleftrightarrow> (\<exists>t' < tt. x - q = J0 + t' * F)"
            using True by (metis add_diff_cancel_left' le_add_diff_inverse)
          have r: "(\<exists>j < 2 ^ zb. x = q + j \<and> j mod F = J0) \<longleftrightarrow> x - q < 2 ^ zb \<and> (x - q) mod F = J0"
            using True by (metis add_diff_cancel_left' le_add_diff_inverse)
          show ?thesis
            using l r fs[of "x - q"] by blast
        next
          case False
          then have "\<not> (\<exists>t' < tt. x = q + (J0 + t' * F))" "\<not> (\<exists>j < 2 ^ zb. x = q + j \<and> j mod F = J0)"
            by simp_all
          then show ?thesis
            by blast
        qed
        show ?thesis
          unfolding tt(4)
          apply (fold F_def J0_def)
          using eqv by (simp add: fun_eq_iff)
      qed
      have k1: "1 \<le> k"
        using kw(7) by simp
      have hk1: "hb_k_'' u - 1 = of_nat (k - 1)"
        unfolding sel kw(1) using k1 by (metis of_nat_sub_signed of_nat_1)
      have uk1: "unat (hb_k_'' u - 1) = k - 1"
        unfolding hk1 by (rule unat_of_nat_eq) (use kw(8) in simp)
      have sk1: "sint (hb_k_'' u - 1) = int (k - 1)"
        unfolding hk1 by (rule sint_of_nat_small) (use kw(8) in simp)
      have p31: "(2::nat) ^ (k - 1) < 2147483648"
      proof -
        have "(2::nat) ^ (k - 1) \<le> 2 ^ 16"
          using kw(8) by (intro power_increasing) simp_all
        then show ?thesis
          by simp
      qed
      have iu: "hb_i_'' u = of_nat (rv k c)"
        using sel i by simp
      have bw: "(whileLoop (\<lambda>j s. hb_i_'' s AND j \<noteq> 0)
          (\<lambda>j. do { modify (hb_i_''_update (\<lambda>a. a XOR j)); return (j >> 1) }) (2 ^ (k - 1))
          :: (32 word, lifted_globals) res_monad) \<bullet> u
        \<lbrace>\<lambda>r t. \<exists>j. r = Result j \<and> t = u\<lparr>hb_i_'' := hb_i_'' t\<rparr> \<and>
           hb_i_'' t XOR j = of_nat (if c + 1 < 2 ^ k then rv k (c + 1) else 0)\<rbrace>"
        by (rule bwinc_loop[OF k1 kw(8) i(2) iu])
      show ?thesis
        apply (simp only: case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal using sk1 by (simp add: word_sle_eq)
        subgoal using uk1 p31 by simp
        subgoal using sel sk kw(8) by (simp add: INT_MAX_def)
        subgoal using sel sk kw(8) by (simp add: INT_MAX_def)
        apply (simp only: uk1)
        apply (rule runs_to_weaken[OF bw])
        apply clarsimp
        subgoal premises bq for v t1
        proof -
          have t1: "t1 = u\<lparr>hb_i_'' := hb_i_'' t1\<rparr>"
            using bq by simp
          let ?t2 = "hb_i_''_update (\<lambda>a. a XOR v) t1"
          have i2: "hb_i_'' ?t2 = of_nat (incv k c)"
            using bq by (simp add: incv_def)
          have sel2: "hb_h_'' ?t2 = of_nat H" "hb_w_'' ?t2 = of_nat w" "hb_l_'' ?t2 = of_nat L"
            "hb_x_'' ?t2 = hb_x_'' s" "pool_of ?t2 = pool_of u" "IS_VALID(huft_C) ?t2 = IS_VALID(huft_C) s"
            "huft_pool_'' ?t2 = huft_pool_'' s"
          proof -
            have f1: "hb_h_'' t1 = hb_h_'' u" "hb_w_'' t1 = hb_w_'' u" "hb_l_'' t1 = hb_l_'' u"
              "hb_x_'' t1 = hb_x_'' u" "heap_huft_C t1 = heap_huft_C u" "IS_VALID(huft_C) t1 = IS_VALID(huft_C) u"
              "huft_pool_'' t1 = huft_pool_'' u"
              by (subst t1, simp)+
            have f2: "IS_VALID(huft_C) u = IS_VALID(huft_C) s"
              by (subst tt(3), simp)
            show "hb_h_'' ?t2 = of_nat H" "hb_w_'' ?t2 = of_nat w" "hb_l_'' ?t2 = of_nat L"
              "hb_x_'' ?t2 = hb_x_'' s" "IS_VALID(huft_C) ?t2 = IS_VALID(huft_C) s"
              "huft_pool_'' ?t2 = huft_pool_'' s"
              using f1 f2 sel kw(2,3,4) by simp_all
            show "pool_of ?t2 = pool_of u"
              unfolding pool_of_def using f1 by (simp add: fun_eq_iff)
          qed
          have HL: "H * L < 16" "w < 31"
            using kw(5,7,8) by simp_all
          have Hs: "H < 2 ^ 31" "H * L < 2 ^ 31"
            using kw(9) HL by simp_all
          have pwi: "(2::int) ^ w < 2147483648" "(2::nat) ^ w < 2147483648"
          proof -
            have "(2::int) ^ w < 2 ^ 31" "(2::nat) ^ w < 2 ^ 31"
              using HL(2) by (intro power_strict_increasing; simp)+
            then show "(2::int) ^ w < 2147483648" "(2::nat) ^ w < 2147483648"
              by simp_all
          qed
          define BI where "BI = (\<lambda>(_ :: unit) (x :: lifted_globals). \<exists>h'. h' \<le> H \<and>
              x = ?t2\<lparr>hb_h_'' := of_nat h', hb_w_'' := of_nat (h' * L)\<rparr> \<and>
              (\<forall>h''. h' < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (of_nat (incv k c)) L h''))"
          show ?thesis
            apply runs_to_vcg
            subgoal using sel2 kw(9) sint_of_nat_small[of H] by (simp add: word_sless_alt)
            subgoal using sel2 kw(9) by (simp add: word_sle_eq sint_of_nat_small)
            subgoal
            proof -
              have p0: "(0::int) < 2 ^ w"
                by simp
              show ?thesis
                using sel2 HL by (simp add: unat_of_nat_eq pow_signed INT_MAX_def) (use p0 in linarith)
            qed
            subgoal using sel2 HL pwi by (simp add: unat_of_nat_eq pow_signed INT_MAX_def)
            subgoal using sel2 HL by (simp add: word_sle_eq sint_of_nat_small)
            subgoal using sel2 HL pwi by (simp add: unat_of_nat_eq)
            apply (rule runs_to_whileLoop_res'[where I = BI and R = "measure (\<lambda>(_, x). unat (hb_h_'' x))"])
            subgoal by simp
            subgoal
            proof -
              have e0: "?t2\<lparr>hb_h_'' := hb_h_'' ?t2, hb_w_'' := hb_w_'' ?t2\<rparr> = ?t2"
                by simp
              have e: "?t2 = ?t2\<lparr>hb_h_'' := of_nat H, hb_w_'' := of_nat (H * L)\<rparr>"
                using e0 by (simp only: sel2(1,2) kw(5))
              show ?thesis
              proof -
                have triv: "\<forall>h''. H < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (of_nat (incv k c)) L h''"
                proof (intro allI impI)
                  fix h'' :: nat
                  assume "H < h'' \<and> h'' \<le> H"
                  then have False
                    by linarith
                  then show "\<not> bmatch s (of_nat (incv k c)) L h''" ..
                qed
                show ?thesis
                  unfolding BI_def using e triv by blast
              qed
            qed
            subgoal premises pe for a x
            proof -
              obtain h' where h': "h' \<le> H" "x = ?t2\<lparr>hb_h_'' := of_nat h', hb_w_'' := of_nat (h' * L)\<rparr>"
                "\<forall>h''. h' < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (of_nat (incv k c)) L h''"
                using pe(2) unfolding BI_def by blast
              have hx0: "hb_w_'' x = of_nat (h' * L)" "hb_h_'' x = of_nat h'" "hb_x_'' x = hb_x_'' ?t2"
                "hb_i_'' x = hb_i_'' ?t2" "heap_huft_C x = heap_huft_C ?t2" "huft_pool_'' x = huft_pool_'' ?t2"
                "IS_VALID(huft_C) x = IS_VALID(huft_C) ?t2"
                using h'(2) by simp_all
              have hx: "hb_w_'' x = of_nat (h' * L)" "hb_h_'' x = of_nat h'" "hb_x_'' x = hb_x_'' s"
                "hb_i_'' x = of_nat (incv k c)"
                using hx0 sel2 i2 by simp_all
              have "h' * L \<le> H * L"
                using h'(1) by (rule mult_le_mono1)
              then have hl: "h' * L < 31" "h' < 17"
                using h'(1) HL kw(9) by linarith+
              have bm: "bmatch s (hb_i_'' x) L h'"
                using pe(1) bcond[OF hx(1,2,3) hl] by blast
              have px: "pool_of x = pool_of u"
              proof -
                have "pool_of x = pool_of ?t2"
                  unfolding pool_of_def by (simp only: hx0(5,6,7))
                then show ?thesis
                  using sel2 by simp
              qed
              have ex: "te_erase x = te_erase s"
              proof -
                have "te_erase x = te_erase ?t2"
                  by (subst h'(2)) simp
                also have "\<dots> = te_erase t1"
                  by simp
                also have "\<dots> = te_erase (u\<lparr>hb_i_'' := hb_i_'' t1\<rparr>)"
                  by (rule arg_cong[OF t1])
                also have "\<dots> = te_erase u"
                  by simp
                also have "\<dots> = te_erase (s\<lparr>heap_huft_C := heap_huft_C u\<rparr>)"
                  by (rule arg_cong[OF tt(3)])
                also have "\<dots> = te_erase s"
                  by simp
                finally show ?thesis .
              qed
              have pvx: "pool_valid x"
                using pv unfolding pool_valid_def using hx0(6,7) sel2 by simp
              show ?thesis
                using px pool hx bm h'(1,3) te_erase_eq[OF ex] pvx by auto
            qed
            subgoal premises pb for a x
            proof -
              obtain h' where h': "h' \<le> H" "x = ?t2\<lparr>hb_h_'' := of_nat h', hb_w_'' := of_nat (h' * L)\<rparr>"
                "\<forall>h''. h' < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (of_nat (incv k c)) L h''"
                using pb(2) unfolding BI_def by blast
              have hx0: "hb_w_'' x = of_nat (h' * L)" "hb_h_'' x = of_nat h'" "hb_x_'' x = hb_x_'' ?t2"
                "hb_i_'' x = hb_i_'' ?t2" "hb_l_'' x = hb_l_'' ?t2"
                using h'(2) by simp_all
              have hx: "hb_w_'' x = of_nat (h' * L)" "hb_h_'' x = of_nat h'" "hb_x_'' x = hb_x_'' s"
                "hb_i_'' x = of_nat (incv k c)" "hb_l_'' x = of_nat L"
                using hx0 sel2 i2 by simp_all
              have "h' * L \<le> H * L"
                using h'(1) by (rule mult_le_mono1)
              then have hl: "h' * L < 31" "h' < 17"
                using h'(1) HL kw(9) by linarith+
              have nb: "\<not> bmatch s (hb_i_'' x) L h'"
                using pb(1) bcond[OF hx(1,2,3) hl] by blast
              have h0: "h' \<noteq> 0"
              proof
                assume "h' = 0"
                then have "bmatch s (hb_i_'' x) L h'"
                  using x0 by (simp add: bmatch_def)
                then show False
                  using nb by simp
              qed
              have L31: "L < 31"
                using h0 hl(1) by (metis Suc_pred le_add1 le_less_trans mult_Suc mult.commute
                    not_gr_zero)
              have sh: "sint (hb_h_'' x) = int h'" "sint (hb_w_'' x) = int (h' * L)" "sint (hb_l_'' x) = int L"
              proof -
                show "sint (hb_h_'' x) = int h'"
                  unfolding hx(2) by (rule sint_of_nat_small) (use hl in simp)
                show "sint (hb_w_'' x) = int (h' * L)"
                  unfolding hx(1) by (rule sint_of_nat_small) (use hl in simp)
                show "sint (hb_l_'' x) = int L"
                  unfolding hx(5) by (rule sint_of_nat_small) (use L31 in simp)
              qed
              have hm1: "hb_h_'' x - 1 = of_nat (h' - 1)"
              proof -
                have "(of_nat h' :: 32 signed word) - of_nat 1 = of_nat (h' - 1)"
                  by (rule of_nat_sub_signed) (use h0 in simp)
                then show ?thesis
                  unfolding hx(2) by (simp only: of_nat_1)
              qed
              have shm1: "sint (hb_h_'' x - 1) = int (h' - 1)"
                unfolding hm1 by (rule sint_of_nat_small) (use hl in simp)
              have wl: "h' * L - L = (h' - 1) * L"
                by (simp add: diff_mult_distrib)
              have wm: "hb_w_'' x - hb_l_'' x = of_nat ((h' - 1) * L)"
              proof -
                have "L \<le> h' * L"
                  using h0 by simp
                then have "(of_nat (h' * L) :: 32 signed word) - of_nat L = of_nat (h' * L - L)"
                  by (rule of_nat_sub_signed)
                then show ?thesis
                  unfolding hx(1,5) wl .
              qed
              have hl1: "(h' - 1) * L < 31"
                using hl(1) h0 by (metis le_less_trans mult_le_mono1 diff_le_self)
              have uwm: "unat (hb_w_'' x - hb_l_'' x) = (h' - 1) * L"
                unfolding wm by (rule unat_of_nat_eq) (use hl1 in simp)
              have swm: "sint (hb_w_'' x - hb_l_'' x) = int ((h' - 1) * L)"
                unfolding wm by (rule sint_of_nat_small) (use hl1 in simp)
              have pw: "(2::int) ^ ((h' - 1) * L) < 2147483648" "(2::nat) ^ ((h' - 1) * L) < 2147483648"
                "(0::int) < 2 ^ ((h' - 1) * L)"
              proof -
                have "(2::int) ^ ((h' - 1) * L) < 2 ^ 31" "(2::nat) ^ ((h' - 1) * L) < 2 ^ 31"
                  using hl1 by (intro power_strict_increasing; simp)+
                then show "(2::int) ^ ((h' - 1) * L) < 2147483648" "(2::nat) ^ ((h' - 1) * L) < 2147483648"
                  by simp_all
                show "(0::int) < 2 ^ ((h' - 1) * L)"
                  by simp
              qed
              have dsl: "sint (hb_w_'' x) - sint (hb_l_'' x) = int ((h' - 1) * L)"
              proof -
                have "L \<le> h' * L"
                  using h0 by simp
                then have "int (h' * L) - int L = int (h' * L - L)"
                  by (simp add: of_nat_diff)
                then show ?thesis
                  using sh wl by simp
              qed
              show ?thesis
                apply runs_to_vcg
                subgoal using sh hl by (simp add: INT_MAX_def)
                subgoal using sh hl by (simp add: INT_MAX_def)
                subgoal
                proof -
                  have "0 \<le> int ((h' - 1) * L)"
                    by (rule of_nat_0_le_iff)
                  then show ?thesis
                    unfolding dsl INT_MAX_def by linarith
                qed
                subgoal
                proof -
                  have "int ((h' - 1) * L) < 31"
                    using hl1 by linarith
                  then show ?thesis
                    unfolding dsl INT_MAX_def by linarith
                qed
                subgoal using shm1 by (simp add: word_sless_alt) (use hl in linarith)
                subgoal using shm1 by (simp add: word_sle_eq)
                subgoal
                proof -
                  have "sint ((2::32 signed word) ^ unat (hb_w_'' x - hb_l_'' x)) = 2 ^ ((h' - 1) * L)"
                    using uwm pow_signed hl1 by simp
                  moreover have "(0::int) < 2 ^ ((h' - 1) * L)"
                    by simp
                  ultimately show ?thesis
                    unfolding INT_MAX_def by linarith
                qed
                subgoal using uwm pw hl1 by (simp add: pow_signed INT_MAX_def)
                subgoal using swm by (simp add: word_sle_eq)
                subgoal using uwm pw by simp
                subgoal
                proof -
                  have ns: "hb_w_''_update (\<lambda>a. a - hb_l_'' x) (hb_h_''_update (\<lambda>a. a - 1) x) =
                      x\<lparr>hb_h_'' := of_nat (h' - 1), hb_w_'' := of_nat ((h' - 1) * L)\<rparr>"
                    using hm1 wm by simp
                  also have "\<dots> = ?t2\<lparr>hb_h_'' := of_nat (h' - 1), hb_w_'' := of_nat ((h' - 1) * L)\<rparr>"
                    by (subst h'(2)) simp
                  finally have st: "hb_w_''_update (\<lambda>a. a - hb_l_'' x) (hb_h_''_update (\<lambda>a. a - 1) x) =
                      ?t2\<lparr>hb_h_'' := of_nat (h' - 1), hb_w_'' := of_nat ((h' - 1) * L)\<rparr>" .
                  have nb': "\<not> bmatch s (of_nat (incv k c)) L h'"
                    using nb hx(4) by simp
                  have "\<forall>h''. h' - 1 < h'' \<and> h'' \<le> H \<longrightarrow> \<not> bmatch s (of_nat (incv k c)) L h''"
                  proof (intro allI impI)
                    fix h'' assume a: "h' - 1 < h'' \<and> h'' \<le> H"
                    show "\<not> bmatch s (of_nat (incv k c)) L h''"
                    proof (cases "h'' = h'")
                      case True
                      then show ?thesis using nb' by simp
                    next
                      case False
                      then have "h' < h''"
                        using a h0 by linarith
                      then show ?thesis
                        using h'(3) a by blast
                    qed
                  qed
                  then show ?thesis
                    unfolding BI_def using st h'(1) by (intro exI[of _ "h' - 1"]) simp
                qed
                subgoal
                proof -
                  have "unat (hb_h_'' x - 1) = h' - 1"
                    unfolding hm1 by (rule unat_of_nat_eq) (use hl in simp)
                  moreover have "unat (hb_h_'' x) = h'"
                    unfolding hx(2) by (rule unat_of_nat_eq) (use hl in simp)
                  ultimately show ?thesis
                    using h0 by simp
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed

end

end
