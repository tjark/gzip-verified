theory Unzip_Huft_Tables
  imports Unzip_Huft_Entry
begin

section \<open>\<open>huft_tables\<close>: creating the tables for a code\<close>

context gzip_all_global_addresses
begin

subsection \<open>The size of a new table\<close>

text \<open>
  \<open>if (j < z) while (++j < z) { if ((f <<= 1) <= *++xp) break; f -= *xp; }\<close>, started after the
  first \<open>++j\<close>: the state is \<open>(f, j + 1, xp)\<close> for the old \<open>j\<close>.
\<close>

lemma floop_new:
  fixes s :: lifted_globals and f0 j0 xp0 :: "32 word"
  assumes z: "unat (hb_z_'' s) = Z" "W + Z \<le> 16"
    and c: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' s.[k']) = cc k'" "\<And>k'. cc k' \<le> 2 ^ 16"
    and j0: "unat j0 < Z" and xp0: "unat xp0 = W + unat j0" and f0: "unat f0 \<le> 2 ^ unat j0"
  defines "RR \<equiv> fl cc W Z (unat f0) (unat j0)"
  shows "(whileLoop (\<lambda>(f, j, xp) s. j < hb_z_'' s)
        (\<lambda>(f, j, xp). do {
          f \<leftarrow> return (f * 2);
          xp \<leftarrow> return (xp + 1);
          guard (\<lambda>_. xp < 0x11);
          condition (\<lambda>s. f \<le> hb_c_'' s.[unat xp]) (throw j) skip;
          liftE (do { f \<leftarrow> gets (\<lambda>s. f - hb_c_'' s.[unat xp]); return (f, j + 1, xp) })
        })
        (f0, j0 + 1, xp0) :: (32 word, 32 word \<times> 32 word \<times> 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r u. u = s \<and> (\<forall>v. r = Result v \<longrightarrow> fst (snd v) = of_nat RR) \<and> (\<forall>e. r = Exn e \<longrightarrow> e = of_nat RR)\<rbrace>"
proof -
  have Z16: "Z \<le> 16"
    using z by simp
  define LI where "LI = (\<lambda>(v :: 32 word \<times> 32 word \<times> 32 word) (t :: lifted_globals). t = s \<and>
    (case v of (f, J, xp) \<Rightarrow> 1 \<le> unat J \<and> unat J \<le> Z \<and> unat xp = W + (unat J - 1) \<and>
       unat f \<le> 2 ^ (unat J - 1) \<and> fl cc W Z (unat f) (unat J - 1) = RR))"
  have uj0: "unat (j0 + 1) = Suc (unat j0)"
    using j0 Z16 by (simp add: unat_add_lem[THEN iffD1])
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = "\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> LI v t) \<and>
        (\<forall>e. r = Exn e \<longrightarrow> t = s \<and> e = of_nat RR)"
        and R = "measure (\<lambda>((f :: 32 word, J :: 32 word, xp :: 32 word), t :: lifted_globals). Z - unat J)"])
    subgoal by simp
    subgoal unfolding LI_def RR_def using j0 xp0 f0 uj0 by simp
    apply (simp only: split_paired_all prod.case)
    subgoal premises pe for f J xp t
    proof -
      have I: "t = s" "1 \<le> unat J" "unat J \<le> Z" "fl cc W Z (unat f) (unat J - 1) = RR"
        using pe unfolding LI_def by simp_all
      have nz: "\<not> J < hb_z_'' s"
        using pe I(1) by simp
      then have JZ: "unat J = Z"
        using I(3) z(1) by (simp add: word_less_nat_alt)
      have nlt: "\<not> Suc (unat J - 1) < Z"
        using JZ I(2) by simp
      have "fl cc W Z (unat f) (unat J - 1) = Suc (unat J - 1)"
        by (subst fl.simps) (use nlt in simp)
      then have "RR = Suc (unat J - 1)"
        using I(4) by simp
      then have "RR = unat J"
        using I(2) by simp
      then show ?thesis
        using I(1) by simp
    qed
    subgoal by simp
    apply (simp only: split_paired_all prod.case)
    subgoal premises bp for f J xp t
    proof -
      have I: "t = s" "1 \<le> unat J" "unat J \<le> Z" "unat xp = W + (unat J - 1)" "unat f \<le> 2 ^ (unat J - 1)"
        "fl cc W Z (unat f) (unat J - 1) = RR"
        using bp unfolding LI_def by simp_all
      have lt: "unat J < Z"
        using bp I(1) z(1) by (simp add: word_less_nat_alt)
      have "unat J \<noteq> 0"
        using I(2) by simp
      then obtain jo where J: "unat J = Suc jo"
        using not0_implies_Suc by blast
      have I4: "unat xp = W + jo" and I5: "unat f \<le> 2 ^ jo" and I6: "fl cc W Z (unat f) jo = RR"
        using I(4,5,6) J by simp_all
      have uj: "unat (J + 1) = Suc (unat J)"
        using lt Z16 by (simp add: unat_add_lem[THEN iffD1])
      have ux: "unat (xp + 1) = W + Suc jo"
        using I4 lt z(2) J by (simp add: unat_add_lem[THEN iffD1])
      have fj: "(2::nat) ^ jo \<le> 2 ^ 16"
        using lt Z16 J by (intro power_increasing) simp_all
      have f16: "unat f \<le> 2 ^ 16"
        using I5 fj by (rule le_trans)
      have uf: "unat (f * 2) = 2 * unat f"
      proof -
        have "unat f * unat (2::32 word) < 2 ^ LENGTH(32)"
          using f16 by simp
        then show ?thesis
          by (simp add: unat_mult_lem[THEN iffD1])
      qed
      have sj: "Suc jo < Z"
        using lt J by simp
      have cx: "unat (hb_c_'' s.[unat (xp + 1)]) = cc (W + Suc jo)"
        using ux c(1)[of "W + Suc jo"] sj z(2) by simp
      show ?thesis
        unfolding I(1)
        apply runs_to_vcg
        subgoal using ux z(2) sj by (simp add: word_less_nat_alt)
        subgoal premises p
        proof -
          have le: "2 * unat f \<le> cc (W + Suc jo)"
            using p uf cx by (simp add: word_le_nat_alt)
          have "fl cc W Z (unat f) jo = Suc jo"
            by (subst fl.simps) (use sj le in simp)
          then have "RR = Suc jo"
            using I6 by simp
          then show ?thesis
            using J by (metis word_unat.Rep_inverse)
        qed
        subgoal premises p
        proof -
          have gt: "cc (W + Suc jo) < 2 * unat f"
            using p uf cx by (simp add: word_le_nat_alt)
          have nf: "unat (f * 2 - hb_c_'' s.[unat (xp + 1)]) = 2 * unat f - cc (W + Suc jo)"
            using gt uf cx by (simp add: unat_sub word_le_nat_alt)
          have fl1: "fl cc W Z (unat f) jo = fl cc W Z (2 * unat f - cc (W + Suc jo)) (Suc jo)"
            by (subst fl.simps) (use sj gt in simp)
          have "2 * unat f - cc (W + Suc jo) \<le> 2 ^ Suc jo"
            using I5 by simp
          then show ?thesis
            unfolding LI_def using I6 uj ux nf fl1 sj J lt by simp
        qed
        subgoal using uj lt by simp
        done
    qed
    done
qed

subsection \<open>Splitting the loop body of \<open>huft_tables\<close>\<close>

definition tables_pre :: "(int, 32 word, lifted_globals) exn_monad" where
  "tables_pre = do {
       liftE (do {
       guard (\<lambda>s. 0 \<le> 2147483649 + sint (hb_h_'' s));
     guard (\<lambda>s. sint (hb_h_'' s) < INT_MAX)
     });
     modify (hb_h_''_update (\<lambda>a. a + 1));
     liftE (do {
       guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_w_'' s) + sint (hb_l_'' s));
     guard (\<lambda>s. sint (hb_w_'' s) + sint (hb_l_'' s) \<le> INT_MAX)
     });
     modify (\<lambda>s. hb_w_''_update (\<lambda>a. a + hb_l_'' s) s);
     liftE (do {
       guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_g_'' s) - sint (hb_w_'' s));
     guard (\<lambda>s. sint (hb_g_'' s) - sint (hb_w_'' s) \<le> INT_MAX)
     });
     modify (\<lambda>s. s\<lparr>hb_z_'' := SCAST(32 signed \<rightarrow> 32) (hb_g_'' s) - SCAST(32 signed \<rightarrow> 32) (hb_w_'' s)\<rparr>);
     modify (\<lambda>s. hb_z_''_update (\<lambda>a. if SCAST(32 signed \<rightarrow> 32) (hb_l_'' s) < a then SCAST(32 signed \<rightarrow> 32) (hb_l_'' s) else a) s);
     liftE (do {
       guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_k_'' s) - sint (hb_w_'' s));
     guard (\<lambda>s. sint (hb_k_'' s) - sint (hb_w_'' s) \<le> INT_MAX)
     });
     gets (\<lambda>s. SCAST(32 signed \<rightarrow> 32) (hb_k_'' s) - SCAST(32 signed \<rightarrow> 32) (hb_w_'' s))
   }"

definition tables_jsel :: "32 word \<Rightarrow> 32 word \<Rightarrow> (int, 32 word, lifted_globals) exn_monad" where
  "tables_jsel a j = do {
     guard (\<lambda>s. (2::nat) ^ unat j < 2147483648);
     f \<leftarrow> return ((2::32 word) ^ unat j);
     liftE (condition (\<lambda>s. a + 1 < f)
       (do {
       xp \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 32) (hb_k_'' s));
     condition (\<lambda>s. j < hb_z_'' s)
       (finally (do {
       (f, j, xp) \<leftarrow> whileLoop (\<lambda>(f, j, xp) s. j < hb_z_'' s)
       (\<lambda>(f, j, xp). do {
          f \<leftarrow> return (f * 2);
          xp \<leftarrow> return (xp + 1);
          guard (\<lambda>_. xp < 0x11);
          condition (\<lambda>s. f \<le> hb_c_'' s.[unat xp]) (throw j) skip;
          liftE (do { f \<leftarrow> gets (\<lambda>s. f - hb_c_'' s.[unat xp]); return (f, j + 1, xp) })
        }) (f - (a + 1), j + 1, xp);
     return j
     }))
       (return j)
     })
       (return j))
   }"

definition tables_rest :: "32 word \<Rightarrow> huft_C \<Rightarrow> (int, huft_C, lifted_globals) exn_monad" where
  "tables_rest j r = do {
     guard (\<lambda>s. (2::nat) ^ unat j < 2147483648);
     modify (hb_z_''_update (\<lambda>old. (2::32 word) ^ unat j));
     size \<leftarrow> gets (\<lambda>s. hb_z_'' s + 1);
     ret \<leftarrow> liftE (huft_alloc' size);
     modify (hb_q_''_update (\<lambda>old. ret));
     condition (\<lambda>s. hb_q_'' s = 0)
       (do { liftE (condition (\<lambda>s. hb_h_'' s \<noteq> 0) skip skip); throw 3 })
       skip;
     liftE (do {
       condition (\<lambda>s. hb_t_'' s = 0)
       (do {
       guard (\<lambda>s. IS_VALID(32 word) s (hb_r_'' s));
       modify (\<lambda>s. heap_w32_update (\<lambda>h. h(hb_r_'' s := hb_q_'' s + 1)) s)
       })
       (do {
       guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (hb_t_'' s)));
     modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint (hb_t_'' s) := t_C_update (\<lambda>a. hb_q_'' s + 1) (a (huft_pool_'' s +\<^sub>p uint (hb_t_'' s))))) s)
     });
     modify (\<lambda>s. s\<lparr>hb_t_'' := hb_q_'' s\<rparr>);
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (hb_t_'' s)));
     modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint (hb_t_'' s) := t_C_update (\<lambda>a. 0) (a (huft_pool_'' s +\<^sub>p uint (hb_t_'' s))))) s);
     modify (hb_q_''_update (\<lambda>a. a + 1));
     guard (\<lambda>s. hb_h_'' s <s 0x10);
     guard (\<lambda>s. 0 \<le>s hb_h_'' s);
     modify (\<lambda>s. hb_u_''_update (\<lambda>a. Arrays.update a (unat (hb_h_'' s)) (hb_q_'' s)) s);
     r \<leftarrow> condition (\<lambda>s. hb_h_'' s \<noteq> 0)
       (do {
       modify (\<lambda>s. hb_x_''_update (\<lambda>a. Arrays.update a (unat (hb_h_'' s)) (hb_i_'' s)) s);
     guard (\<lambda>s. 0 \<le>s hb_w_'' s - hb_l_'' s);
     guard (\<lambda>s. hb_w_'' s - hb_l_'' s <s 0x20);
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_w_'' s) - sint (hb_l_'' s));
     guard (\<lambda>s. sint (hb_w_'' s) - sint (hb_l_'' s) \<le> INT_MAX);
     r \<leftarrow> gets (\<lambda>s. t_C_update (\<lambda>r. hb_q_'' s) (b_C_update (\<lambda>r. SCAST(32 signed \<rightarrow> 8) (hb_l_'' s)) (e_C_update (\<lambda>v. 0x10 + UCAST(32 \<rightarrow> 8) j) r)));
     j \<leftarrow> gets (\<lambda>s. hb_i_'' s >> unat (hb_w_'' s - hb_l_'' s));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (hb_u_'' s.[unat (hb_h_'' s - 1)] + j)));
     guard (\<lambda>s. hb_h_'' s - 1 <s 0x10);
     guard (\<lambda>s. 0 \<le>s hb_h_'' s - 1);
     guard (\<lambda>s. sint (hb_h_'' s) \<le> INT_MAX + 1);
     modify (\<lambda>s. heap_huft_C_update (\<lambda>h. h(huft_pool_'' s +\<^sub>p uint (hb_u_'' s.[unat (hb_h_'' s - 1)] + j) := r)) s);
     return r
     })
       (return r);
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_w_'' s) + sint (hb_l_'' s));
     guard (\<lambda>s. sint (hb_w_'' s) + sint (hb_l_'' s) \<le> INT_MAX);
     return r
     })
   }"

lemma huft_tables_split:
  "huft_tables' a = do {
     r \<leftarrow> unknown;
     guard (\<lambda>s. - INT_MAX - 1 \<le> sint (hb_w_'' s) + sint (hb_l_'' s));
     guard (\<lambda>s. sint (hb_w_'' s) + sint (hb_l_'' s) \<le> INT_MAX);
     finally (do {
       r \<leftarrow> whileLoop (\<lambda>r s. hb_w_'' s + hb_l_'' s <s hb_k_'' s)
         (\<lambda>r. do { j \<leftarrow> tables_pre; j \<leftarrow> tables_jsel a j; tables_rest j r }) r;
       throw 0
     })
   }"
  unfolding huft_tables'_def tables_pre_def tables_jsel_def tables_rest_def by (simp add: bind_assoc)

definition pre_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "pre_erase y = y\<lparr>hb_h_'' := 0, hb_w_'' := 0, hb_z_'' := 0\<rparr>"

lemma pre_erase_upd [simp]:
  "pre_erase (hb_h_''_update f y) = pre_erase y" "pre_erase (hb_w_''_update f1 y) = pre_erase y"
  "pre_erase (hb_z_''_update f2 y) = pre_erase y"
  by (simp_all add: pre_erase_def)

lemma tables_pre_correct:
  fixes s :: lifted_globals
  assumes hw: "hb_h_'' s = word_of_int H" "hb_w_'' s = word_of_int (H * int L)" "hb_l_'' s = of_nat L"
      "hb_k_'' s = of_nat k" "-1 \<le> H" "H \<le> 14" "1 \<le> L" "L \<le> 16" "k \<le> 16"
    and g: "hb_g_'' s = of_nat G" "k \<le> G" "G \<le> 16"
    and d': "int d' = (H + 1) * int L" "d' < k"
  shows "tables_pre \<bullet> s \<lbrace>\<lambda>r t. r = Result (of_nat (k - d')) \<and> pre_erase t = pre_erase s \<and>
    hb_h_'' t = word_of_int (H + 1) \<and> hb_w_'' t = of_nat d' \<and> unat (hb_z_'' t) = min (G - d') L\<rbrace>"
proof -
  have sint_small: "sint (word_of_int x :: 32 signed word) = x" if "-2147483648 \<le> x" "x < 2147483648" for x
    using sint_of_int_eq[where x = x and 'a = "32 signed"] that by simp
  have HL0: "-1 * int L \<le> H * int L" "H * int L \<le> 14 * int L"
    using hw(5,6) by (intro mult_right_mono; simp)+
  have HL: "- 16 \<le> H * int L" "H * int L \<le> 224"
    using HL0 hw(7,8) by linarith+
  have sh: "sint (hb_h_'' s) = H"
    unfolding hw(1) by (rule sint_small) (use hw(5,6) in simp_all)
  have sw: "sint (hb_w_'' s) = H * int L"
    unfolding hw(2) by (rule sint_small) (use HL in simp_all)
  have sl: "sint (hb_l_'' s) = int L"
    using hw(3,8) sint_of_nat_small by simp
  have sk: "sint (hb_k_'' s) = int k"
    using hw(4,9) sint_of_nat_small by simp
  have sg: "sint (hb_g_'' s) = int G"
    using g sint_of_nat_small by simp
  have dk: "d' \<le> G" "d' \<le> 16"
    using d'(2) g hw(9) by simp_all
  have wl: "hb_w_'' s + hb_l_'' s = of_nat d'"
  proof -
    have "hb_w_'' s + hb_l_'' s = word_of_int (H * int L + int L)"
      unfolding hw(2,3) by (simp only: of_int_add of_int_of_nat_eq)
    also have "H * int L + int L = int d'"
      using d'(1) by (simp add: algebra_simps)
    finally show ?thesis
      by simp
  qed
  have swl: "sint (hb_w_'' s + hb_l_'' s) = int d'"
    unfolding wl using sint_of_nat_small[of d'] dk by simp
  have hh: "hb_h_'' s + 1 = word_of_int (H + 1)"
    unfolding hw(1) by simp
  have zz: "SCAST(32 signed \<rightarrow> 32) (hb_g_'' s) - SCAST(32 signed \<rightarrow> 32) (hb_w_'' s + hb_l_'' s) = of_nat (G - d')"
    unfolding wl g(1) using dk by (simp add: of_nat_diff)
  have ll: "SCAST(32 signed \<rightarrow> 32) (hb_l_'' s) = of_nat L"
    unfolding hw(3) by simp
  have jj: "SCAST(32 signed \<rightarrow> 32) (hb_k_'' s) - SCAST(32 signed \<rightarrow> 32) (hb_w_'' s + hb_l_'' s) = of_nat (k - d')"
    unfolding wl hw(4) using d'(2) by (simp add: of_nat_diff)
  have f1: "(of_nat k :: 32 word) - of_nat d' = of_nat (k - d')"
    using d'(2) by (metis of_nat_diff less_imp_le)
  have f2: "(of_nat G :: 32 word) - of_nat d' = of_nat (G - d')"
    using dk by (metis of_nat_diff)
  have f3: "sint (of_nat d' :: 32 signed word) = int d'" "sint (of_nat k :: 32 signed word) = int k"
    using dk hw(9) sint_of_nat_small by simp_all
  have f4: "sint (of_nat G :: 32 signed word) = int G"
    using g sint_of_nat_small by simp
  have uG: "unat (of_nat (G - d') :: 32 word) = G - d'" "unat (of_nat L :: 32 word) = L"
    using g hw(8) by (simp_all add: unat_of_nat_eq)
  show ?thesis
    unfolding tables_pre_def
    apply runs_to_vcg
    subgoal using sh hw(5,6) by simp
    subgoal using sh hw(6) by (simp add: INT_MAX_def)
    subgoal using sw sl HL hw(8) by (simp add: INT_MAX_def)
    subgoal using sw sl HL hw(8) by (simp add: INT_MAX_def)
    subgoal using sg swl g dk by (simp add: INT_MAX_def)
    subgoal using sg swl g dk by (simp add: INT_MAX_def)
    using f1 f2 f3 f4 uG hw(1,3,4,9) g(1) wl d'(2) dk
    by (simp_all add: INT_MAX_def word_less_nat_alt min_def)
qed

lemma tables_jsel_correct:
  fixes t :: lifted_globals and a :: "32 word"
  assumes z: "unat (hb_z_'' t) = Z0" "d' + Z0 \<le> 16"
    and c: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' t.[k']) = cc k'" "\<And>k'. cc k' \<le> 2 ^ 16"
    and k: "d' < k" "k \<le> 16" and kk: "hb_k_'' t = of_nat k"
    and aa: "unat a < 2 ^ 16"
  shows "tables_jsel a (of_nat (k - d')) \<bullet> t
    \<lbrace>\<lambda>r u. r = Result (of_nat (tsize cc d' Z0 k (unat a))) \<and> u = t\<rbrace>"
proof -
  let ?J = "k - d'"
  have J16: "?J \<le> 16"
    using k by simp
  have uj: "unat (of_nat ?J :: 32 word) = ?J"
    using J16 by (simp add: unat_of_nat_eq)
  have pJ: "(2::nat) ^ ?J \<le> 2 ^ 16"
    using J16 by (intro power_increasing) simp_all
  have uf: "unat ((2::32 word) ^ ?J) = 2 ^ ?J"
    using J16 by (simp add: unat_power_lower)
  have ua1: "unat (a + 1) = unat a + 1"
    using aa by (simp add: unat_add_lem[THEN iffD1])
  have lt_iff: "(a + 1 < (2::32 word) ^ ?J) \<longleftrightarrow> unat a + 1 < 2 ^ ?J"
    using ua1 uf by (simp add: word_less_nat_alt)
  have jz_iff: "((of_nat ?J :: 32 word) < hb_z_'' t) \<longleftrightarrow> ?J < Z0"
    using uj z(1) by (simp add: word_less_nat_alt)
  have xk: "SCAST(32 signed \<rightarrow> 32) (hb_k_'' t) = of_nat k"
    unfolding kk by simp
  show ?thesis
    unfolding tables_jsel_def
    apply runs_to_vcg
    subgoal using uj pJ by simp
    subgoal premises p
    proof -
      have a1: "unat a + 1 < 2 ^ ?J" and jz: "?J < Z0"
        using p lt_iff jz_iff uj by simp_all
      have f0: "unat ((2::32 word) ^ ?J - (a + 1)) = 2 ^ ?J - (unat a + 1)"
        using a1 uf ua1 by (simp add: unat_sub word_less_nat_alt less_imp_le)
      have fl2: "(whileLoop (\<lambda>(f, j, xp) s. j < hb_z_'' s)
        (\<lambda>(f, j, xp). do {
          f \<leftarrow> return (f * 2);
          xp \<leftarrow> return (xp + 1);
          guard (\<lambda>_. xp < 0x11);
          condition (\<lambda>s. f \<le> hb_c_'' s.[unat xp]) (throw j) skip;
          liftE (do { f \<leftarrow> gets (\<lambda>s. f - hb_c_'' s.[unat xp]); return (f, j + 1, xp) })
        })
        ((2::32 word) ^ ?J - (a + 1), of_nat ?J + 1, of_nat k) :: (32 word, 32 word \<times> 32 word \<times> 32 word, lifted_globals) exn_monad) \<bullet> t
        \<lbrace>\<lambda>r u. u = t \<and> (\<forall>v. r = Result v \<longrightarrow> fst (snd v) = of_nat (fl cc d' Z0 (unat ((2::32 word) ^ ?J - (a + 1))) (unat (of_nat ?J :: 32 word)))) \<and>
          (\<forall>e. r = Exn e \<longrightarrow> e = of_nat (fl cc d' Z0 (unat ((2::32 word) ^ ?J - (a + 1))) (unat (of_nat ?J :: 32 word))))\<rbrace>"
        by (rule floop_new[OF z c]) (use uj jz k f0 in \<open>simp_all add: unat_of_nat_eq\<close>)
      show ?thesis
        apply (simp only: xk uj)
        apply (rule runs_to_weaken[OF fl2])
        using a1 jz f0 uj by (auto simp: tsize_def)
    qed
    subgoal using lt_iff jz_iff uj by (simp add: tsize_def)
    subgoal using lt_iff uj by (simp add: tsize_def)
    done
qed

subsection \<open>Creating a table\<close>

definition tab_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "tab_erase y = y\<lparr>heap_huft_C := undefined, hb_h_'' := 0, hb_w_'' := 0, hb_z_'' := 0, hb_q_'' := 0,
     huft_used_'' := 0, heap_w32 := (heap_w32 y)(hb_r_'' y := 0), hb_u_'' := undefined, hb_x_'' := undefined, hb_t_'' := 0\<rparr>"

text \<open>The state after creating the table for a code of length \<open>k\<close> one level below \<open>H\<close>.\<close>

definition newtab :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "newtab s t H L zb used pc \<longleftrightarrow>
     hb_h_'' t = word_of_int (H + 1) \<and> hb_w_'' t = of_nat (nat ((H + 1) * int L)) \<and>
     unat (hb_z_'' t) = 2 ^ zb \<and> unat (hb_q_'' t) = used + 2 \<and> unat (huft_used_'' t) = used + 1 + 2 ^ zb \<and> used + 1 + 2 ^ zb \<le> 0x3FFFF \<and>
     hb_u_'' t = Arrays.update (hb_u_'' s) (nat (H + 1)) (of_nat (used + 2)) \<and> unat (hb_t_'' t) = used + 1 \<and>
     (H = -1 \<longrightarrow> unat (huft_t t) = used + 2 \<and> hb_x_'' t = hb_x_'' s) \<and>
     (0 \<le> H \<longrightarrow> huft_t t = huft_t s \<and>
        hb_x_'' t = Arrays.update (hb_x_'' s) (nat (H + 1)) (hb_i_'' s) \<and>
        (\<exists>n. pool_of t pc = Some (16 + zb, L, n, used + 2))) \<and>
     (\<forall>x. x \<noteq> used + 1 \<and> (0 \<le> H \<longrightarrow> x \<noteq> pc \<and> x \<noteq> unat (hb_t_'' s)) \<longrightarrow> pool_of t x = pool_of s x) \<and>
     tab_erase t = tab_erase s \<and> pool_valid t"

lemma tab_erase_upd [simp]:
  "tab_erase (heap_huft_C_update f y) = tab_erase y" "tab_erase (hb_h_''_update f1 y) = tab_erase y"
  "tab_erase (hb_w_''_update f2 y) = tab_erase y" "tab_erase (hb_z_''_update f3 y) = tab_erase y"
  "tab_erase (hb_q_''_update f4 y) = tab_erase y" "tab_erase (huft_used_''_update f5 y) = tab_erase y"
  "tab_erase (hb_u_''_update f7 y) = tab_erase y"
  "tab_erase (hb_x_''_update f8 y) = tab_erase y" "tab_erase (hb_t_''_update f9 y) = tab_erase y"
  by (simp_all add: tab_erase_def)

lemma tab_erase_w32 [simp]: "p = hb_r_'' y \<Longrightarrow> tab_erase (heap_w32_update (\<lambda>h. h(p := v)) y) = tab_erase y"
  by (cases y) (simp add: tab_erase_def fun_eq_iff)

lemma pool_of_cong:
  assumes "heap_huft_C t = heap_huft_C s" "huft_pool_'' t = huft_pool_'' s" "IS_VALID(huft_C) t = IS_VALID(huft_C) s"
  shows "pool_of t = pool_of s"
  unfolding pool_of_def using assms by (simp add: fun_eq_iff)

lemma pool_valid_cong:
  assumes "huft_pool_'' t = huft_pool_'' s" "IS_VALID(huft_C) t = IS_VALID(huft_C) s" "pool_valid s"
  shows "pool_valid t"
  using assms by (simp add: pool_valid_def)

lemma pool_of_two:
  assumes h: "heap_huft_C t = (heap_huft_C u)(huft_pool_'' u +\<^sub>p int x1 := r1, huft_pool_'' u +\<^sub>p int x2 := r2)"
    and p: "huft_pool_'' t = huft_pool_'' u" "IS_VALID(huft_C) t = IS_VALID(huft_C) u"
    and x: "x1 < 0x40000" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x1)"
      "x2 < 0x40000" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x2)"
  shows "pool_of t = (pool_of u)(x1 := Some (ent_of r1), x2 := Some (ent_of r2))"
proof -
  let ?m = "heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int x1 := r1)) u"
  let ?n = "heap_huft_C_update (\<lambda>h. h(huft_pool_'' ?m +\<^sub>p int x2 := r2)) ?m"
  have tn: "pool_of t = pool_of ?n"
    by (rule pool_of_cong) (use h p in \<open>simp_all add: fun_eq_iff\<close>)
  have m: "pool_of ?m = (pool_of u)(x1 := Some (ent_of r1))"
    by (rule pool_of_heap_upd) (use x in simp_all)
  have n: "pool_of ?n = (pool_of ?m)(x2 := Some (ent_of r2))"
    by (rule pool_of_heap_upd) (use x in simp_all)
  show ?thesis
    using tn m n by simp
qed

lemma pool_of_three:
  assumes h: "heap_huft_C t = (heap_huft_C u)(huft_pool_'' u +\<^sub>p int x0 := r0, huft_pool_'' u +\<^sub>p int x1 := r1, huft_pool_'' u +\<^sub>p int x2 := r2)"
    and p: "huft_pool_'' t = huft_pool_'' u" "IS_VALID(huft_C) t = IS_VALID(huft_C) u"
    and x: "x0 < 0x40000" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x0)"
      "x1 < 0x40000" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x1)"
      "x2 < 0x40000" "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int x2)"
  shows "pool_of t = (pool_of u)(x0 := Some (ent_of r0), x1 := Some (ent_of r1), x2 := Some (ent_of r2))"
proof -
  let ?m = "heap_huft_C_update (\<lambda>h. h(huft_pool_'' u +\<^sub>p int x0 := r0)) u"
  have "heap_huft_C t = (heap_huft_C ?m)(huft_pool_'' ?m +\<^sub>p int x1 := r1, huft_pool_'' ?m +\<^sub>p int x2 := r2)"
    using h by (simp add: fun_eq_iff)
  moreover have "huft_pool_'' t = huft_pool_'' ?m" "IS_VALID(huft_C) t = IS_VALID(huft_C) ?m"
    using p by simp_all
  ultimately have "pool_of t = (pool_of ?m)(x1 := Some (ent_of r1), x2 := Some (ent_of r2))"
    by (rule pool_of_two) (use x in simp_all)
  moreover have "pool_of ?m = (pool_of u)(x0 := Some (ent_of r0))"
    by (rule pool_of_heap_upd) (use x in simp_all)
  ultimately show ?thesis
    by simp
qed

lemma newtab_sub_intro:
  assumes H0: "0 \<le> H"
    and f: "hb_h_'' t = word_of_int (H + 1)" "hb_w_'' t = of_nat (nat ((H + 1) * int L))"
      "unat (hb_z_'' t) = 2 ^ zb" "unat (hb_q_'' t) = used + 2" "unat (huft_used_'' t) = used + 1 + 2 ^ zb"
      "hb_u_'' t = Arrays.update (hb_u_'' s) (nat (H + 1)) (of_nat (used + 2))"
      "huft_t t = huft_t s" "hb_x_'' t = Arrays.update (hb_x_'' s) (nat (H + 1)) (hb_i_'' s)"
      "unat (hb_t_'' t) = used + 1"
    and h: "heap_huft_C t = (heap_huft_C s)(huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s)) := rz,
      huft_pool_'' s +\<^sub>p int (used + 1) := ra, huft_pool_'' s +\<^sub>p int pc := rb)"
    and p: "huft_pool_'' t = huft_pool_'' s" "IS_VALID(huft_C) t = IS_VALID(huft_C) s"
    and e: "fst (ent_of rb) = 16 + zb" "fst (snd (ent_of rb)) = L" "snd (snd (snd (ent_of rb))) = used + 2"
    and b: "used + 1 < 0x40000" "pc < used + 1" "unat (hb_t_'' s) < 0x40000"
    and pv: "pool_valid s"
    and te: "tab_erase t = tab_erase s"
    and nb: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
  shows "newtab s t H L zb used pc"
proof -
  have v: "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (used + 1))" "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int pc)"
    "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s)))"
  proof -
    have "pc < 0x40000"
      using b by simp
    then show "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (used + 1))" "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int pc)"
      "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s)))"
      using b pv unfolding pool_valid_def by blast+
  qed
  have pT: "pool_of t = (pool_of s)(unat (hb_t_'' s) := Some (ent_of rz), used + 1 := Some (ent_of ra), pc := Some (ent_of rb))"
    by (rule pool_of_three[OF h p]) (use b v in simp_all)
  have rb: "\<exists>n. ent_of rb = (16 + zb, L, n, used + 2)"
    using e by (cases "ent_of rb") auto
  have "pool_valid t"
    by (rule pool_valid_cong[OF p pv])
  then show ?thesis
    unfolding newtab_def using H0 f te pT rb nb by auto
qed

lemma tables_rest_correct:
  fixes s u :: lifted_globals
  assumes pe: "pre_erase u = pre_erase s"
    and hu: "hb_h_'' u = word_of_int (H + 1)" "hb_w_'' u = of_nat d'" "int d' = (H + 1) * int L"
      "-1 \<le> H" "H \<le> 14" "1 \<le> L" "L \<le> 16" "hb_l_'' s = of_nat L" "hb_w_'' s = word_of_int (H * int L)"
    and zb: "zb \<le> L" and d16: "d' < 16"
    and used: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF"
    and pv: "pool_valid s"
    and par: "0 \<le> H \<Longrightarrow> unat (hb_u_'' s.[nat H]) + 2 ^ L \<le> used + 1"
    and ii: "0 \<le> H \<Longrightarrow> unat (hb_i_'' s) < 2 ^ d'"
    and fit: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
    and ht: "H = -1 \<Longrightarrow> hb_t_'' s = 0" "0 \<le> H \<Longrightarrow> hb_t_'' s \<noteq> 0 \<and> unat (hb_t_'' s) \<le> used"
    and vr: "IS_VALID(32 word) s (hb_r_'' s)"
  defines "pc \<equiv> unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L)"
  shows "tables_rest (of_nat zb) r \<bullet> u \<lbrace>\<lambda>res t. (\<exists>r'. res = Result r') \<and> newtab s t H L zb used pc\<rbrace>"
proof -
  have sel: "hb_l_'' u = hb_l_'' s" "huft_used_'' u = huft_used_'' s" "hb_u_'' u = hb_u_'' s"
    "hb_x_'' u = hb_x_'' s" "hb_i_'' u = hb_i_'' s" "huft_pool_'' u = huft_pool_'' s"
    "heap_huft_C u = heap_huft_C s" "huft_t u = huft_t s"
    "IS_VALID(huft_C) u = IS_VALID(huft_C) s" "hb_t_'' u = hb_t_'' s"
    "hb_r_'' u = hb_r_'' s" "IS_VALID(32 word) u = IS_VALID(32 word) s"
  proof -
    have "hb_l_'' (pre_erase u) = hb_l_'' (pre_erase s)" "huft_used_'' (pre_erase u) = huft_used_'' (pre_erase s)"
      "hb_u_'' (pre_erase u) = hb_u_'' (pre_erase s)" "hb_x_'' (pre_erase u) = hb_x_'' (pre_erase s)"
      "hb_i_'' (pre_erase u) = hb_i_'' (pre_erase s)" "huft_pool_'' (pre_erase u) = huft_pool_'' (pre_erase s)"
      "heap_huft_C (pre_erase u) = heap_huft_C (pre_erase s)" "huft_t (pre_erase u) = huft_t (pre_erase s)"
      "IS_VALID(huft_C) (pre_erase u) = IS_VALID(huft_C) (pre_erase s)" "hb_t_'' (pre_erase u) = hb_t_'' (pre_erase s)"
      "hb_r_'' (pre_erase u) = hb_r_'' (pre_erase s)" "IS_VALID(32 word) (pre_erase u) = IS_VALID(32 word) (pre_erase s)"
      using pe by simp_all
    then show "hb_l_'' u = hb_l_'' s" "huft_used_'' u = huft_used_'' s" "hb_u_'' u = hb_u_'' s"
      "hb_x_'' u = hb_x_'' s" "hb_i_'' u = hb_i_'' s" "huft_pool_'' u = huft_pool_'' s"
      "heap_huft_C u = heap_huft_C s" "huft_t u = huft_t s"
      "IS_VALID(huft_C) u = IS_VALID(huft_C) s" "hb_t_'' u = hb_t_'' s"
      "hb_r_'' u = hb_r_'' s" "IS_VALID(32 word) u = IS_VALID(32 word) s"
      by (simp_all add: pre_erase_def)
  qed
  have te: "tab_erase u = tab_erase s"
  proof -
    have "tab_erase u = tab_erase (pre_erase u)" "tab_erase s = tab_erase (pre_erase s)"
      by (simp_all add: tab_erase_def pre_erase_def)
    then show ?thesis
      using pe by simp
  qed
  have zb16: "zb \<le> 16"
    using zb hu(7) by simp
  have uz: "unat (of_nat zb :: 32 word) = zb"
    using zb16 by (simp add: unat_of_nat_eq)
  have pz: "(2::nat) ^ zb \<le> 2 ^ 16"
    using zb16 by (intro power_increasing) simp_all
  have p31: "(2::nat) ^ zb < 2147483648"
    using pz by simp
  have uzz: "unat ((2::32 word) ^ zb) = 2 ^ zb"
    using zb16 by (simp add: unat_power_lower)
  have us: "huft_used_'' u = of_nat used"
    using sel(2) used(1) by (metis word_unat.Rep_inverse)
  have q1: "unat (1 + huft_used_'' u) = used + 1" "uint (1 + huft_used_'' u) = int (used + 1)"
  proof -
    have "(1 + of_nat used :: 32 word) = of_nat (used + 1)"
      by simp
    moreover have "unat (of_nat (used + 1) :: 32 word) = used + 1"
      by (rule unat_of_nat_eq) (use used(2) in simp)
    ultimately show "unat (1 + huft_used_'' u) = used + 1"
      unfolding us by simp
    then show "uint (1 + huft_used_'' u) = int (used + 1)"
      by (metis uint_nat)
  qed
  have pu: "pool_of u = pool_of s"
    by (rule pool_of_cong) (use sel in simp_all)
  have vq: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint (1 + huft_used_'' u))" if uf: "used < 0x3FFFF"
  proof -
    have "used + 1 < 0x40000"
      using uf by simp
    then have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (used + 1))"
      using pv unfolding pool_valid_def by blast
    then show ?thesis
      unfolding q1(2) by (simp only: sel)
  qed
  show ?thesis
  proof (cases "used < 0x3FFFF")
    case False
    then show ?thesis
      using fit by simp
  next
    case uf: True
  have q1nz: "1 + huft_used_'' u \<noteq> 0"
  proof
    assume "1 + huft_used_'' u = 0"
    then have "unat (1 + huft_used_'' u) = 0"
      by simp
    then show False
      using q1(1) by simp
  qed
  have nofail: "\<not> 0x3FFFF - huft_used_'' u < (2::32 word) ^ zb + 1"
  proof -
    have "unat ((2::32 word) ^ zb + 1) = 2 ^ zb + 1"
      using uzz pz by (simp add: unat_add_lem[THEN iffD1])
    moreover have "unat (0x3FFFF - (of_nat used :: 32 word)) = 0x3FFFF - used"
      using used(2) by (simp add: unat_sub word_le_nat_alt unat_of_nat_eq)
    ultimately show ?thesis
      using fit us by (simp add: word_less_nat_alt)
  qed
  show ?thesis
  proof (cases "H = -1")
    case True
    have hu0: "hb_h_'' u = 0" and d0: "d' = 0"
      using True hu(1,3) by simp_all
    have swu: "sint (hb_w_'' u) = 0" and slu: "sint (hb_l_'' u) = int L"
      using hu(2) d0 sel(1) hu(7,8) sint_of_nat_small[of L] by simp_all
    have ht0: "hb_t_'' u = 0"
      using ht(1)[OF True] sel(10) by simp
    have vr': "IS_VALID(32 word) u (hb_r_'' u)"
      using vr sel by simp
    show ?thesis
      unfolding tables_rest_def huft_alloc'_def
      apply runs_to_vcg
                                             apply (simp_all only: uz hu0 not_True_eq_False simp_thms nofail q1nz ht0 vr')
      subgoal by (rule p31)
      subgoal by (rule vq[OF uf])
      subgoal by simp
      subgoal using swu slu hu(7) by (simp add: INT_MAX_def)
      subgoal using swu slu hu(7) by (simp add: INT_MAX_def)
      subgoal premises nf
      proof -
        have nfu: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
          by (rule fit)
        let ?T = "hb_u_''_update (\<lambda>a. Arrays.update a (unat (0 :: 32 signed word)) (2 + huft_used_'' u))
           (hb_q_''_update ((\<lambda>a. a + 1) \<circ> (\<lambda>old. 1 + huft_used_'' u))
             (heap_huft_C_update
               (\<lambda>a. a(huft_pool_'' u +\<^sub>p uint (1 + huft_used_'' u) :=
                        t_C_update (\<lambda>a. 0) (a (huft_pool_'' u +\<^sub>p uint (1 + huft_used_'' u)))))
               ((heap_w32_update (\<lambda>h. h(hb_r_'' u := 2 + huft_used_'' u))
                 (huft_used_''_update (\<lambda>a. a + (2 ^ zb + 1)) (u\<lparr>hb_z_'' := 2 ^ zb\<rparr>)))
                \<lparr>hb_t_'' := 1 + huft_used_'' u\<rparr>)))"
        have w2: "(2 + of_nat used :: 32 word) = of_nat (used + 2)" "(1 + of_nat used :: 32 word) + 1 = of_nat (used + 2)"
          by simp_all
        have u2: "unat (of_nat (used + 2) :: 32 word) = used + 2"
          by (rule unat_of_nat_eq) (use used(2) in simp)
        have uu: "unat (of_nat used + ((2::32 word) ^ zb + 1)) = used + 1 + 2 ^ zb"
        proof -
          have "(of_nat used :: 32 word) + (2 ^ zb + 1) = of_nat (used + 1 + 2 ^ zb)"
            by simp
          moreover have "unat (of_nat (used + 1 + 2 ^ zb) :: 32 word) = used + 1 + 2 ^ zb"
            by (rule unat_of_nat_eq) (use nfu in simp)
          ultimately show ?thesis
            by (simp only:)
        qed
        have pT: "pool_of ?T = (pool_of s)(used + 1 := Some (ent_of (t_C_update (\<lambda>a. 0)
            (heap_huft_C u (huft_pool_'' u +\<^sub>p int (used + 1))))))"
        proof -
          have "pool_of ?T = pool_of (heap_huft_C_update (\<lambda>a. a(huft_pool_'' u +\<^sub>p int (used + 1) :=
              t_C_update (\<lambda>a. 0) (heap_huft_C u (huft_pool_'' u +\<^sub>p int (used + 1))))) u)"
            by (rule pool_of_cong) (simp_all add: q1(2) fun_eq_iff)
          also have "\<dots> = (pool_of u)(used + 1 := Some (ent_of (t_C_update (\<lambda>a. 0)
              (heap_huft_C u (huft_pool_'' u +\<^sub>p int (used + 1))))))"
            by (rule pool_of_heap_upd) (use uf vq[OF uf] q1(2) in simp_all)
          finally show ?thesis
            using pu by simp
        qed
        have tT: "tab_erase ?T = tab_erase s"
          using te by simp
        have vT: "pool_valid ?T"
          by (rule pool_valid_cong[OF _ _ pv]) (simp_all add: sel)
        show ?thesis
          unfolding newtab_def
          using hu0 d0 True us uzz w2 u2 uu pT tT vT sel hu(2) nfu q1(1)
          by (simp add: fun_eq_iff)
      qed
      done
  next
    case False
    then have H0: "0 \<le> H"
      using hu(4) by simp
    have sint_small: "sint (word_of_int x :: 32 signed word) = x" if "-2147483648 \<le> x" "x < 2147483648" for x
      using sint_of_int_eq[where x = x and 'a = "32 signed"] that by simp
    have shu: "sint (hb_h_'' u) = H + 1"
      unfolding hu(1) by (rule sint_small) (use H0 hu(5) in simp_all)
    have hun0: "hb_h_'' u \<noteq> 0"
    proof
      assume "hb_h_'' u = 0"
      then have "sint (hb_h_'' u) = 0"
        by simp
      then show False
        using shu H0 by simp
    qed
    have unat_small: "unat (word_of_int x :: 32 signed word) = nat x" if "0 \<le> x" "x < 2147483648" for x
    proof -
      have "uint (word_of_int x :: 32 signed word) = x"
        using that by (simp only: uint_word_of_int_eq) (simp add: take_bit_int_eq_self)
      then show ?thesis
        by (metis nat_uint_eq)
    qed
    have hl1: "H * int L + int L = int d'"
      using hu(3) by (simp add: distrib_right)
    have HL0: "0 \<le> H * int L" "H * int L < 16"
      using H0 hl1 d16 by simp_all
    have hx1: "unat (hb_h_'' u) = nat (H + 1)"
      unfolding hu(1) by (rule unat_small) (use H0 hu(5) in simp_all)
    have hm: "hb_h_'' u - 1 = word_of_int H"
      unfolding hu(1) by simp
    have shm: "sint (hb_h_'' u - 1) = H"
      unfolding hm by (rule sint_small) (use H0 hu(5) in simp_all)
    have hx2: "unat (hb_h_'' u - 1) = nat H"
      unfolding hm by (rule unat_small) (use H0 hu(5) in simp_all)
    have htnz: "hb_t_'' u \<noteq> 0"
      using ht(2)[OF H0] sel(10) by simp
    have htu: "unat (hb_t_'' s) \<le> used"
      using ht(2)[OF H0] by simp
    have vht: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint (hb_t_'' u))"
    proof -
      have "unat (hb_t_'' s) < 0x40000"
        using htu used(2) by simp
      then have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s)))"
        using pv unfolding pool_valid_def by blast
      then show ?thesis
        unfolding uint_nat by (simp only: sel(6,9,10))
    qed
    have upd: "(Arrays.update (hb_u_'' u) (nat (H + 1)) X).[nat H] = hb_u_'' s.[nat H]" for X
      using H0 hu(5) sel(3) by simp
    have dl: "d' - L = nat (H * int L)"
      using hl1 by linarith
    have wlw: "hb_w_'' u - hb_l_'' u = of_nat (nat (H * int L))"
    proof -
      have "L \<le> d'"
        using hl1 HL0 by linarith
      then have "(of_nat d' :: 32 signed word) - of_nat L = of_nat (d' - L)"
        by (rule of_nat_sub_signed)
      then show ?thesis
        unfolding hu(2) sel(1) hu(8) dl .
    qed
    have wl1: "unat (hb_w_'' u - hb_l_'' u) = nat (H * int L)"
      unfolding wlw by (rule unat_of_nat_eq) (use HL0 in simp)
    have swl: "sint (hb_w_'' u - hb_l_'' u) = H * int L"
      unfolding wlw using sint_of_nat_small[of "nat (H * int L)"] HL0 by simp
    have HL: "0 \<le> H * int L" "H * int L < 16"
      using HL0 by simp_all
    have swu: "sint (hb_w_'' u) = int d'" and slu: "sint (hb_l_'' u) = int L"
      using hu(2,7,8) sel(1) d16 sint_of_nat_small by simp_all
    have jl: "unat (hb_i_'' s) div 2 ^ nat (H * int L) < 2 ^ L"
    proof -
      have "unat (hb_i_'' s) < 2 ^ d'"
        by (rule ii[OF H0])
      moreover have "(2::nat) ^ d' = 2 ^ L * 2 ^ nat (H * int L)"
        using dl hl1 HL0 by (simp flip: power_add)
      ultimately show ?thesis
        by (simp add: div_less_iff_less_mult)
    qed
    have pcl: "pc + 1 \<le> used + 1"
      using par[OF H0] jl unfolding pc_def by linarith
    have upc: "unat (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))) = pc"
    proof -
      have "unat (hb_i_'' u >> nat (H * int L)) = unat (hb_i_'' s) div 2 ^ nat (H * int L)"
        using sel(5) by (simp add: shiftr_div_2n')
      moreover have "unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L) < 2 ^ 32"
        using pcl used(2) unfolding pc_def by simp
      ultimately show ?thesis
        unfolding pc_def by (simp add: unat_add_lem[THEN iffD1])
    qed
    have upcu: "uint (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))) = int pc"
      using upc by (metis uint_nat)
    have vpc: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))))"
    proof -
      have "pc < 0x40000"
        using pcl used(2) by simp
      then have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int pc)"
        using pv unfolding pool_valid_def by blast
      moreover have "uint (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))) = int pc"
        using upc by (metis uint_nat)
      ultimately show ?thesis
        by (simp only: sel)
    qed
    show ?thesis
      unfolding tables_rest_def huft_alloc'_def
      apply runs_to_vcg
                                             apply (simp_all only: uz hun0 simp_thms not_False_eq_True hx1 hx2 upd wl1 nofail q1nz htnz)
      subgoal by (rule p31)
      subgoal by (rule vht)
      subgoal by (rule vq[OF uf])
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal premises nf
      proof -
        have nfu: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
          by (rule fit)
        have w2: "(2 + of_nat used :: 32 word) = of_nat (used + 2)" "(1 + of_nat used :: 32 word) + 1 = of_nat (used + 2)"
          by simp_all
        have u2: "unat (of_nat (used + 2) :: 32 word) = used + 2"
          by (rule unat_of_nat_eq) (use used(2) in simp)
        have uu: "unat (of_nat used + ((2::32 word) ^ zb + 1)) = used + 1 + 2 ^ zb"
        proof -
          have "(of_nat used :: 32 word) + (2 ^ zb + 1) = of_nat (used + 1 + 2 ^ zb)"
            by simp
          moreover have "unat (of_nat (used + 1 + 2 ^ zb) :: 32 word) = used + 1 + 2 ^ zb"
            by (rule unat_of_nat_eq) (use nfu in simp)
          ultimately show ?thesis
            by (simp only:)
        qed
        have dn: "d' = nat ((H + 1) * int L)"
          by (simp add: hu(3)[symmetric])
        let ?rb = "t_C_update (\<lambda>r. 2 + huft_used_'' u)
            (b_C_update (\<lambda>r. SCAST(32 signed \<rightarrow> 8) (hb_l_'' u)) (e_C_update (\<lambda>v. 0x10 + UCAST(32 \<rightarrow> 8) (of_nat zb :: 32 word)) r))"
        have e2: "fst (ent_of ?rb) = 16 + zb" "fst (snd (ent_of ?rb)) = L" "snd (snd (snd (ent_of ?rb))) = used + 2"
        proof -
          have a: "unat (UCAST(32 \<rightarrow> 8) (of_nat zb :: 32 word)) = zb"
            using zb16 by (simp add: unat_ucast unat_of_nat_eq)
          have ea: "unat (0x10 + UCAST(32 \<rightarrow> 8) (of_nat zb :: 32 word)) = 16 + zb"
            using a zb16 by (simp add: unat_add_lem[THEN iffD1])
          have sc: "SCAST(32 signed \<rightarrow> 8) = UCAST(32 signed \<rightarrow> 8)"
            by (rule scast_ucast_down_same) simp
          have eb: "unat (SCAST(32 signed \<rightarrow> 8) (hb_l_'' u)) = L"
            unfolding sc sel(1) hu(8) using hu(7) by (simp add: unat_ucast unat_of_nat_eq)
          have et: "unat (2 + huft_used_'' u) = used + 2"
            unfolding us w2(1) using u2 by simp
          show "fst (ent_of ?rb) = 16 + zb" "fst (snd (ent_of ?rb)) = L" "snd (snd (snd (ent_of ?rb))) = used + 2"
            using ea eb et by (simp_all add: ent_of_def)
        qed
        have ht1: "unat (hb_t_'' s) \<noteq> used + 1"
          using htu by simp
        have hp: "huft_pool_'' u +\<^sub>p uint (hb_t_'' u) = huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s))"
          unfolding uint_nat by (simp only: sel(6,10))
        have ne: "huft_pool_'' s +\<^sub>p int (used + 1) \<noteq> huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s))"
          using ptr_add_inj_huft[of "huft_pool_'' s" "used + 1" "unat (hb_t_'' s)"] ht1 uf htu used(2) by auto
        show ?thesis
          apply (rule newtab_sub_intro[where rz = "t_C_update (\<lambda>a. 1 + huft_used_'' u + 1)
                  (heap_huft_C s (huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s))))"
                and ra = "t_C_update (\<lambda>a. 0) (heap_huft_C s (huft_pool_'' s +\<^sub>p int (used + 1)))"
                and rb = ?rb])
          subgoal by (rule H0)
          subgoal using hu(1) by simp
          subgoal using hu(2) dn by simp
          subgoal using uzz by simp
          subgoal using us w2(2) u2 by simp
          subgoal using us uu by simp
          subgoal using sel(3) us w2(1) by simp
          subgoal using sel(8) by simp
          subgoal using sel(4,5) by simp
          subgoal using q1(1) by simp
          subgoal using sel(6,7) q1(2) upcu hp ne by (simp add: fun_eq_iff)
          subgoal using sel(6) by simp
          subgoal using sel(9) by simp
          subgoal by (rule e2(1))
          subgoal by (rule e2(2))
          subgoal by (rule e2(3))
          subgoal using uf by simp
          subgoal using pcl by simp
          subgoal using htu used(2) by simp
          subgoal by (rule pv)
          subgoal using te by simp
          subgoal using nfu by simp
          done
      qed
      done
  qed
  qed
qed

lemma huft_tables'_correct:
  fixes s :: lifted_globals and a :: "32 word"
  assumes hw: "hb_h_'' s = word_of_int H" "hb_w_'' s = word_of_int (H * int L)" "hb_l_'' s = of_nat L"
      "hb_k_'' s = of_nat k" "-1 \<le> H" "H \<le> 15" "1 \<le> L" "L \<le> 16" "k \<le> 16"
      "int k \<le> (H + 2) * int L"
    and g: "hb_g_'' s = of_nat G" "k \<le> G" "G \<le> 16"
    and c: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' s.[k']) = cc k'" "\<And>k'. cc k' \<le> 2 ^ 16"
    and used: "unat (huft_used_'' s) = used"
    and pv: "pool_valid s"
    and par: "int k > (H + 1) * int L \<Longrightarrow> 0 \<le> H \<Longrightarrow> unat (hb_u_'' s.[nat H]) + 2 ^ L \<le> used + 1"
    and ii: "int k > (H + 1) * int L \<Longrightarrow> 0 \<le> H \<Longrightarrow> unat (hb_i_'' s) < 2 ^ nat ((H + 1) * int L)"
    and aa: "unat a < 2 ^ 16" and ub: "used \<le> 0x3FFFF"
  defines "d' \<equiv> nat ((H + 1) * int L)"
  defines "zb \<equiv> tsize cc d' (min (G - d') L) k (unat a)"
  defines "pc \<equiv> unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L)"
  assumes fit: "d' < k \<Longrightarrow> used + 1 + 2 ^ zb \<le> 0x3FFFF"
    and ht: "H = -1 \<Longrightarrow> hb_t_'' s = 0" "d' < k \<Longrightarrow> 0 \<le> H \<Longrightarrow> hb_t_'' s \<noteq> 0 \<and> unat (hb_t_'' s) \<le> used"
    and vr: "IS_VALID(32 word) s (hb_r_'' s)"
  shows "huft_tables' a \<bullet> s \<lbrace>\<lambda>r t.
     r = Result 0 \<and> (\<not> d' < k \<longrightarrow> t = s) \<and> (d' < k \<longrightarrow> newtab s t H L zb used pc)\<rbrace>"
proof -
  have sint_small: "sint (word_of_int x :: 32 signed word) = x" if "-2147483648 \<le> x" "x < 2147483648" for x
    using sint_of_int_eq[where x = x and 'a = "32 signed"] that by simp
  have HL0: "-1 * int L \<le> H * int L" "H * int L \<le> 15 * int L"
    using hw(5,6) by (intro mult_right_mono; simp)+
  have HL: "- 16 \<le> H * int L" "H * int L \<le> 240"
    using HL0 hw(7,8) by linarith+
  have sw: "sint (hb_w_'' s) = H * int L"
    unfolding hw(2) by (rule sint_small) (use HL in simp_all)
  have sl: "sint (hb_l_'' s) = int L"
    using hw(3,8) sint_of_nat_small by simp
  have sk: "sint (hb_k_'' s) = int k"
    using hw(4,9) sint_of_nat_small by simp
  have dd: "int d' = (H + 1) * int L"
    unfolding d'_def using hw(5) by simp
  have d240: "d' \<le> 256"
    using dd HL hw(8) by (simp add: algebra_simps)
  have sd: "sint (of_nat d' :: 32 signed word) = int d'" "sint (of_nat (d' + L) :: 32 signed word) = int d' + int L"
    using d240 hw(8) sint_of_nat_small[of d'] sint_of_nat_small[of "d' + L"] by simp_all
  have wl: "hb_w_'' s + hb_l_'' s = of_nat d'"
  proof -
    have "hb_w_'' s + hb_l_'' s = word_of_int (H * int L + int L)"
      unfolding hw(2,3) by (simp only: of_int_add of_int_of_nat_eq)
    also have "H * int L + int L = int d'"
      using dd by (simp add: algebra_simps)
    finally show ?thesis
      by simp
  qed
  have cs: "(hb_w_'' s + hb_l_'' s <s hb_k_'' s) \<longleftrightarrow> d' < k"
    unfolding word_sless_alt wl sd(1) sk by simp
  have nt: "\<not> (hb_w_'' t + hb_l_'' t <s hb_k_'' t) \<and> t \<noteq> s" if n: "newtab s t H L zb used pc" for t
  proof -
    have te: "tab_erase t = tab_erase s" and wt: "hb_w_'' t = of_nat (nat ((H + 1) * int L))"
      and ht: "hb_h_'' t = word_of_int (H + 1)"
      using n unfolding newtab_def by simp_all
    have lk: "hb_l_'' t = hb_l_'' s" "hb_k_'' t = hb_k_'' s"
      using arg_cong[OF te, of hb_l_''] arg_cong[OF te, of hb_k_''] by (simp_all add: tab_erase_def)
    have e: "hb_w_'' t + hb_l_'' t = of_nat (d' + L)"
      unfolding wt lk hw(3) d'_def[symmetric] by simp
    have "sint (hb_w_'' t + hb_l_'' t) = int d' + int L"
      unfolding e by (rule sd(2))
    then have "\<not> (hb_w_'' t + hb_l_'' t <s hb_k_'' t)"
      unfolding word_sless_alt lk(2) sk using hw(10) dd by (simp add: algebra_simps)
    moreover have "t \<noteq> s"
    proof
      assume "t = s"
      then have "sint (hb_h_'' t) = sint (hb_h_'' s)"
        by simp
      moreover have "sint (hb_h_'' t) = H + 1" "sint (hb_h_'' s) = H"
        unfolding ht hw(1) by (rule sint_small; use hw(5,6) in simp)+
      ultimately show False
        by simp
    qed
    ultimately show ?thesis
      by simp
  qed
  define LI where "LI = (\<lambda>(r :: (int option, huft_C) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r \<noteq> Exn e) \<and> (\<forall>v. r = Result v \<longrightarrow> (t = s \<or> (d' < k \<and> newtab s t H L zb used pc))))"
  show ?thesis
    unfolding huft_tables_split
    apply runs_to_vcg
    subgoal using sw sl HL hw(8) by (simp add: INT_MAX_def)
    subgoal using sw sl HL hw(8) by (simp add: INT_MAX_def)
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: huft_C, t :: lifted_globals). if t = s then 1 else 0)"])
    subgoal by simp
    subgoal unfolding LI_def by simp
    subgoal premises p for rr v t
      using p cs nt unfolding LI_def by auto
    subgoal premises p for rr e t
      using p unfolding LI_def by simp
    subgoal premises p for rr v t
    proof -
      have ts: "t = s"
        using p nt unfolding LI_def by auto
      have dk: "d' < k"
        using p(1) cs ts by simp
      have H14: "H \<le> 14"
      proof -
        have "(H + 1) * 1 \<le> (H + 1) * int L"
          using hw(5,7) by (intro mult_left_mono) simp_all
        then have "H + 1 \<le> int d'"
          using dd by simp
        moreover have "int d' < int k" "int k \<le> 16"
          using dk hw(9) by simp_all
        ultimately show ?thesis
          by linarith
      qed
      show ?thesis
        unfolding ts
        apply (rule runs_to_bind_exception)
        apply (rule runs_to_weaken[OF tables_pre_correct[OF hw(1-5) H14 hw(7-9) g dd dk]])
        apply clarsimp
        subgoal premises q for t1
        proof -
          note q1 = q
          have pe: "hb_c_'' t1 = hb_c_'' s" "hb_k_'' t1 = hb_k_'' s"
            using arg_cong[OF q(1), of hb_c_''] arg_cong[OF q(1), of hb_k_''] by (simp_all add: pre_erase_def)
          have par': "unat (hb_u_'' s.[nat H]) + 2 ^ L \<le> used + 1" if "0 \<le> H"
            using par[OF _ that] dk dd by simp
          have cz: "unat (hb_c_'' t1.[k']) = cc k'" if "k' < 17" for k'
            using c(1)[OF that] pe by simp
          have Z: "d' + min (G - d') L \<le> 16"
            using g dk by simp
          show ?thesis
            apply (rule runs_to_bind_exception)
            apply (rule runs_to_weaken[OF tables_jsel_correct[OF q(4) Z cz c(2) dk hw(9)]])
            subgoal by assumption
            subgoal using pe(2) hw(4) by (rule trans)
            subgoal by (rule aa)
            apply (clarsimp simp flip: zb_def)
            apply (rule runs_to_weaken[OF tables_rest_correct[OF q(1) _ q(3) dd hw(5) H14 hw(7) hw(8) hw(3) hw(2) _ _ used ub pv par']])
            subgoal using q(2) by simp
            subgoal
            proof -
              have "zb \<le> max (min (G - d') L) (k - d')"
                unfolding zb_def using tsize_bounds by blast
              moreover have "k - d' \<le> L"
                using hw(10) dd by (simp add: algebra_simps)
              ultimately show ?thesis
                by simp
            qed
            subgoal using dk hw(9) by simp
            subgoal using ii dk dd unfolding d'_def by simp
            subgoal using ii dk dd unfolding d'_def by simp
            subgoal using fit dk by simp
            subgoal using ht(1) by simp
            subgoal using ht(2) dk by simp
            subgoal using vr by simp
            subgoal premises r for r t
              using r nt[of t] dk unfolding LI_def pc_def by auto
            done
        qed
        done
    qed
    done
qed

end

end
