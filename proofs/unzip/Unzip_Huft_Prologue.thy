theory Unzip_Huft_Prologue
  imports Unzip_Huft_Build Unzip_Huft_Sort
begin

section \<open>The prologue of \<open>huft_build\<close>\<close>

definition yv :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "yv c j0 k = 2 ^ k - (\<Sum>t \<in> {j0..<k}. int (c t) * 2 ^ (k - t))"

lemma yv_start [simp]: "yv c j0 j0 = 2 ^ j0"
  by (simp add: yv_def)

lemma yv_Suc:
  assumes "j0 \<le> k"
  shows "yv c j0 (Suc k) = 2 * (yv c j0 k - int (c k))"
proof -
  have "(\<Sum>t \<in> {j0..<Suc k}. int (c t) * 2 ^ (Suc k - t)) =
      (\<Sum>t \<in> {j0..<k}. int (c t) * 2 ^ (Suc k - t)) + int (c k) * 2"
    using assms by (simp add: atLeastLessThanSuc)
  moreover have "(\<Sum>t \<in> {j0..<k}. int (c t) * 2 ^ (Suc k - t)) = 2 * (\<Sum>t \<in> {j0..<k}. int (c t) * 2 ^ (k - t))"
    unfolding sum_distrib_left by (rule sum.cong) (auto simp: Suc_diff_le)
  ultimately show ?thesis
    by (simp add: yv_def algebra_simps)
qed

lemma yv_le: "yv c j0 k \<le> 2 ^ k"
  unfolding yv_def by (simp add: sum_nonneg)

lemma sint_u32:
  assumes "unat (w :: 32 word) < 2 ^ 31"
  shows "sint w = int (unat w)"
proof -
  have "w < 2 ^ 31"
    using assms by (simp add: word_less_nat_alt)
  then have "sint w = uint w"
    using sint_eq_uint_2pl[of w] by simp
  then show ?thesis
    by (metis uint_nat)
qed

subsection \<open>Counts and the Kraft sum of the code with dummy codes\<close>

lemma count_R:
  "count_list (concat (map (\<lambda>k. replicate (c k) k) [1..<n])) x = (if 1 \<le> x \<and> x < n then c x else 0)"
  by (induction n) auto

lemma sum_R:
  "sum_list (map f (concat (map (\<lambda>k. replicate (c k) k) [1..<n]))) = (\<Sum>k\<in>{1..<n}. c k * f k)"
proof (induction n)
  case (Suc n)
  then show ?case
    by (cases "1 \<le> n") (simp_all add: atLeastLessThanSuc sum_list_replicate)
qed simp

lemma hks_count:
  assumes "1 \<le> k"
  shows "count_list (hks ls G y) k = (if k \<le> G then count_list ls k else 0) + (if k = G then y else 0)"
  unfolding hks_def map_nth_syms count_list_append count_R count_list_replicate using assms by auto

lemma kraft_R:
  assumes "\<forall>x \<in> set ls. x \<le> G"
  shows "kraft G ls = (\<Sum>k\<in>{1..<Suc G}. count_list ls k * 2 ^ (G - k))"
proof -
  have "kraft G ls = (\<Sum>j\<le>G. bl_count ls j * 2 ^ (G - j))"
    by (rule sum_bl_count[OF assms])
  also have "\<dots> = (\<Sum>j\<in>{1..<Suc G}. bl_count ls j * 2 ^ (G - j))"
  proof -
    have "{..G} = insert 0 {1..<Suc G}"
      by auto
    then show ?thesis
      by (simp add: bl_count_def)
  qed
  also have "\<dots> = (\<Sum>k\<in>{1..<Suc G}. count_list ls k * 2 ^ (G - k))"
    by (rule sum.cong) (auto simp: bl_count_def)
  finally show ?thesis .
qed

lemma hks_cv_pos:
  assumes "\<forall>x \<in> set ls. x \<le> G" and G1: "1 \<le> G"
  shows "code_seq.cv_pos (hks ls G y) G (length (hks ls G y)) = kraft G ls + y"
proof -
  let ?ks = "hks ls G y"
  interpret c: code_seq ?ks G
    by (rule hks_code_seq[OF G1])
  have "c.cv_pos (length ?ks) = (\<Sum>m<length ?ks. 2 ^ (G - ?ks ! m))"
    by (simp add: c.cv_pos_def)
  also have "\<dots> = sum_list (map (\<lambda>k. 2 ^ (G - k)) ?ks)"
    by (simp add: sum_list_sum_nth atLeast0LessThan)
  also have "\<dots> = (\<Sum>k\<in>{1..<Suc G}. count_list ls k * 2 ^ (G - k)) + y"
    unfolding hks_def map_nth_syms map_append sum_list_append sum_R by (simp add: sum_list_replicate)
  finally show ?thesis
    using kraft_R[OF assms(1)] by simp
qed

lemma yv_kraft:
  assumes c: "\<And>t. 1 \<le> t \<Longrightarrow> t \<le> G \<Longrightarrow> c t = count_list ls t"
    and z: "\<And>t. 1 \<le> t \<Longrightarrow> t < j0 \<Longrightarrow> c t = 0"
    and j: "1 \<le> j0" "j0 \<le> G" and lsG: "\<forall>x \<in> set ls. x \<le> G"
  shows "yv c j0 G - int (c G) = 2 ^ G - int (kraft G ls)"
proof -
  have "(\<Sum>t\<in>{j0..<G}. int (c t) * 2 ^ (G - t)) = (\<Sum>t\<in>{1..<G}. int (c t) * 2 ^ (G - t))"
    using j z by (intro sum.mono_neutral_left) auto
  moreover have "(\<Sum>t\<in>{1..<G}. int (c t) * 2 ^ (G - t)) + int (c G) =
      (\<Sum>t\<in>{1..<Suc G}. int (c t) * 2 ^ (G - t))"
    using j by (simp add: atLeastLessThanSuc)
  moreover have "(\<Sum>t\<in>{1..<Suc G}. int (c t) * 2 ^ (G - t)) = int (kraft G ls)"
    unfolding kraft_R[OF lsG] of_nat_sum using c by (intro sum.cong) auto
  ultimately show ?thesis
    by (simp add: yv_def)
qed

lemma yv_nonneg:
  assumes c: "\<And>t. 1 \<le> t \<Longrightarrow> t \<le> G \<Longrightarrow> c t = count_list ls t"
    and j: "1 \<le> j0" "j0 \<le> k" "k < G" and lsG: "\<forall>x \<in> set ls. x \<le> G"
    and kr: "kraft G ls \<le> 2 ^ G"
  shows "int (c k) \<le> yv c j0 k"
proof -
  have e: "(yv c j0 k - int (c k)) * 2 ^ (G - k) = 2 ^ G - (\<Sum>t\<in>{j0..<Suc k}. int (c t) * 2 ^ (G - t))"
  proof -
    have "(\<Sum>t\<in>{j0..<k}. int (c t) * 2 ^ (k - t)) * 2 ^ (G - k) = (\<Sum>t\<in>{j0..<k}. int (c t) * 2 ^ (G - t))"
      unfolding sum_distrib_right
      by (rule sum.cong) (use j in \<open>auto simp: mult.assoc simp flip: power_add\<close>)
    moreover have "(2::int) ^ k * 2 ^ (G - k) = 2 ^ G"
      using j by (simp flip: power_add)
    ultimately show ?thesis
      using j by (simp add: yv_def algebra_simps atLeastLessThanSuc)
  qed
  have "(\<Sum>t\<in>{j0..<Suc k}. int (c t) * 2 ^ (G - t)) \<le> (\<Sum>t\<in>{1..<Suc G}. int (c t) * 2 ^ (G - t))"
    using j by (intro sum_mono2) auto
  also have "\<dots> = int (kraft G ls)"
    unfolding kraft_R[OF lsG] of_nat_sum using c by (intro sum.cong) auto
  moreover have "int (kraft G ls) \<le> 2 ^ G"
  proof -
    have "int (kraft G ls) \<le> int (2 ^ G)"
      using kr by (simp only: of_nat_le_iff)
    then show ?thesis
      by simp
  qed
  ultimately have "0 \<le> (yv c j0 k - int (c k)) * 2 ^ (G - k)"
    unfolding e by linarith
  then show ?thesis
    by (simp add: zero_le_mult_iff)
qed

lemma hks_nth_start:
  assumes "1 \<le> k" "k \<le> G" "0 < count_list ls k"
  shows "start ls k < length (syms ls G)" "hks ls G y ! start ls k = k"
proof -
  have sl: "start ls k + count_list ls k \<le> length (syms ls G)"
    using start_cnt_le[OF assms(1,2), of ls] length_syms by simp
  then show sl': "start ls k < length (syms ls G)"
    using assms(3) by simp
  have "syms ls G ! (start ls k + 0) = filt ls k ! 0"
    by (rule syms_nth) (use assms in simp_all)
  moreover have "filt ls k ! 0 \<in> set (filt ls k)"
    using assms(3) length_filt[of ls k] by (intro nth_mem) simp
  ultimately have "ls ! (syms ls G ! start ls k) = k"
    using set_filt[of ls k] by simp
  then show "hks ls G y ! start ls k = k"
    using sl' by (simp add: hks_def nth_append)
qed

lemma start_zero:
  assumes "\<And>t. 1 \<le> t \<Longrightarrow> t < k \<Longrightarrow> count_list ls t = 0"
  shows "start ls k = 0"
  using assms by (simp add: start_def)

lemma sum_count_filter:
  "finite A \<Longrightarrow> (\<Sum>j\<in>A. count_list ls j) = length (filter (\<lambda>x. x \<in> A) ls)"
proof (induction ls)
  case (Cons a ls)
  have e: "count_list (a # ls) j = count_list ls j + (if a = j then 1 else 0)" for j
    by simp
  have "(\<Sum>j\<in>A. count_list (a # ls) j) = (\<Sum>j\<in>A. count_list ls j) + (\<Sum>j\<in>A. if a = j then 1 else 0)"
    by (simp only: e sum.distrib)
  also have "(\<Sum>j\<in>A. if a = j then 1 else 0) = (if a \<in> A then 1 else (0::nat))"
    using Cons.prems by (simp add: sum.delta')
  finally show ?case
    using Cons by simp
qed simp

lemma length_syms_le: "length (syms ls G) \<le> length ls"
proof -
  have "length (syms ls G) = (\<Sum>j\<in>{1..<Suc G}. count_list ls j)"
    by (simp add: length_syms start_def)
  also have "\<dots> = length (filter (\<lambda>x. x \<in> {1..<Suc G}) ls)"
    by (rule sum_count_filter) simp
  also have "\<dots> \<le> length ls"
    by (rule length_filter_le)
  finally show ?thesis .
qed

lemma syms_less: "j < length (syms ls G) \<Longrightarrow> syms ls G ! j < length ls"
proof -
  assume j: "j < length (syms ls G)"
  then have "syms ls G ! j \<in> set (syms ls G)"
    by (rule nth_mem)
  then show ?thesis
    by (auto simp: syms_def set_filt)
qed

lemma hks_tables:
  assumes G: "1 \<le> G" "\<forall>x \<in> set ls. x \<le> G" and kr: "kraft G ls \<le> 2 ^ G"
    and L: "1 \<le> L" "L \<le> 16"
  shows "huft_tables (hks ls G (2 ^ G - kraft G ls)) G L"
    "code_seq.complete (hks ls G (2 ^ G - kraft G ls)) G"
proof -
  interpret c: code_seq "hks ls G (2 ^ G - kraft G ls)" G
    by (rule hks_code_seq[OF G(1)])
  have P: "c.cv_pos c.hb_c_sum = 2 ^ G"
    using hks_cv_pos[OF G(2,1), of "2 ^ G - kraft G ls"] kr by simp
  show "code_seq.complete (hks ls G (2 ^ G - kraft G ls)) G"
    using P by (simp add: c.complete_def)
  show "huft_tables (hks ls G (2 ^ G - kraft G ls)) G L"
    by (intro huft_tables.intro c.code_seq_axioms huft_tables_axioms.intro)
      (use P L in \<open>simp_all add: c.fits_def\<close>)
qed

lemma fold_max_in: "fold max ls (m :: nat) = m \<or> fold max ls m \<in> set ls"
proof (induction ls arbitrary: m)
  case (Cons a ls)
  have e: "fold max (a # ls) m = fold max ls (max a m)"
    by (simp add: max.commute)
  show ?case
  proof (cases "a \<le> m")
    case True
    then have "max a m = m"
      by simp
    then show ?thesis
      using Cons.IH[of m] unfolding e by auto
  next
    case False
    then have "max a m = a"
      by simp
    then show ?thesis
      using Cons.IH[of a] unfolding e by auto
  qed
qed simp

context gzip_all_global_addresses
begin

definition ce :: "lifted_globals \<Rightarrow> lifted_globals" where
  "ce y = y\<lparr>hb_c_'' := undefined\<rparr>"

lemma ce_upd [simp]: "ce (hb_c_''_update f y) = ce y"
  by (simp add: ce_def)

lemma ce_sel:
  assumes "ce y = ce y'"
  shows "ll_'' y = ll_'' y'" "heap_w32 y = heap_w32 y'" "huft_used_'' y = huft_used_'' y'"
    "pool_of y = pool_of y'" "pool_valid y = pool_valid y'"
proof -
  have "ll_'' (ce y) = ll_'' (ce y')" "heap_w32 (ce y) = heap_w32 (ce y')"
    "huft_used_'' (ce y) = huft_used_'' (ce y')" "heap_huft_C (ce y) = heap_huft_C (ce y')"
    "huft_pool_'' (ce y) = huft_pool_'' (ce y')" "IS_VALID(huft_C) (ce y) = IS_VALID(huft_C) (ce y')"
    using assms by simp_all
  then show "ll_'' y = ll_'' y'" "heap_w32 y = heap_w32 y'" "huft_used_'' y = huft_used_'' y'"
    "pool_of y = pool_of y'" "pool_valid y = pool_valid y'"
    by (simp_all add: ce_def pool_of_def pool_valid_def fun_eq_iff)
qed

subsection \<open>Counting the code lengths\<close>

lemma clear_loop:
  "(whileLoop (\<lambda>i s. i \<le> 0x10)
      (\<lambda>i. do { modify (hb_c_''_update (\<lambda>a. Arrays.update a (unat i) 0)); return (i + 1) })
      0 :: (32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. (\<exists>i. r = Result i) \<and> (\<forall>k < 17. aview (hb_c_'' t) k = 0) \<and> ce t = ce s\<rbrace>"
proof -
  define I where "I = (\<lambda>(i :: 32 word) (t :: lifted_globals). unat i \<le> 17 \<and>
    (\<forall>k < unat i. aview (hb_c_'' t) k = 0) \<and> ce t = ce s)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i :: 32 word, t :: lifted_globals). 17 - unat i)"])
    subgoal by simp
    subgoal unfolding I_def by simp
    subgoal premises p for i t
    proof -
      have "\<not> unat i \<le> 16"
        using p(1) by (simp add: word_le_nat_alt)
      then show ?thesis
        using p(2) unfolding I_def by auto
    qed
    subgoal premises p for i t
    proof -
      have i16: "unat i \<le> 16"
        using p(1) by (simp add: word_le_nat_alt)
      have ui: "unat (i + 1) = unat i + 1"
        using i16 by (simp add: unat_add_lem[THEN iffD1])
      have av: "aview (Arrays.update (hb_c_'' t) (unat i) 0) = (aview (hb_c_'' t))(unat i := 0)"
        using aview_update[of "unat i" "hb_c_'' t" 0] i16 by simp
      show ?thesis
        apply runs_to_vcg
        using p(2) ui av i16 unfolding I_def by (auto simp: less_Suc_eq)
    qed
    done
qed

lemma count_loop:
  fixes ls :: "nat list"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316"
    and l16: "\<forall>x \<in> set ls. x \<le> 16"
    and c0: "\<forall>k < 17. aview (hb_c_'' s) k = count_list (take 1 ls) k"
  shows "(whileLoop (\<lambda>(i, p) s. i \<noteq> 0)
      (\<lambda>(i, p). do {
         guard (\<lambda>s. ll_'' s.[unat p] < 0x11);
         guard (\<lambda>s. p < 0x13C);
         modify (\<lambda>s. hb_c_''_update (fupdate (unat (ll_'' s.[unat p])) (\<lambda>v. v + 1)) s);
         return (i - 1, p + 1)
       }) (n - 1, b + 1) :: (32 word \<times> 32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> (\<forall>k < 17. aview (hb_c_'' t) k = count_list ls k) \<and> ce t = ce s\<rbrace>"
proof -
  have lsl: "length ls = unat n"
    using ls by simp
  have lsi: "ls ! i = aview (ll_'' s) (unat b + i)" if "i < unat n" for i
    using ls that by simp
  have n0: "n \<noteq> 0"
    using n(1) by auto
  define I where "I = (\<lambda>(v :: 32 word \<times> 32 word) (t :: lifted_globals). \<exists>j. 1 \<le> j \<and> j \<le> unat n \<and>
    unat (fst v) = unat n - j \<and> unat (snd v) = unat b + j \<and>
    (\<forall>k < 17. aview (hb_c_'' t) k = count_list (take j ls) k) \<and> ce t = ce s)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(v :: 32 word \<times> 32 word, t :: lifted_globals). unat (fst v))"])
    subgoal by simp
    subgoal
      unfolding I_def
      apply (rule exI[of _ 1])
      using n n0 c0 by (simp add: unat_minus_one unat_add_lem[THEN iffD1] word_le_nat_alt)
    subgoal premises p for v t
    proof -
      obtain j where j: "1 \<le> j" "j \<le> unat n" "unat (fst v) = unat n - j"
        "\<forall>k < 17. aview (hb_c_'' t) k = count_list (take j ls) k" "ce t = ce s"
        using p(2) unfolding I_def by blast
      have "fst v = 0"
        using p(1) by (cases v) simp
      then have "j = unat n"
        using j(2,3) by simp
      then show ?thesis
        using j lsl by simp
    qed
    subgoal premises p for v t
    proof -
      obtain i pp where v: "v = (i, pp)"
        by (cases v)
      obtain j where j: "1 \<le> j" "j \<le> unat n" "unat i = unat n - j" "unat pp = unat b + j"
        "\<forall>k < 17. aview (hb_c_'' t) k = count_list (take j ls) k" "ce t = ce s"
        using p(2) v unfolding I_def by auto
      have i0: "i \<noteq> 0"
        using p(1) v by simp
      have jn: "j < unat n"
        using i0 j(3) by (metis diff_is_0_eq unat_eq_zero linorder_not_less)
      have llt: "ll_'' t = ll_'' s"
        using ce_sel(1)[OF j(6)] .
      have lj: "unat (ll_'' t.[unat pp]) = ls ! j"
        using lsi[OF jn] j(4) llt n jn by (simp add: aview_def)
      have lj': "unat (ll_'' t.[unat b + j]) = ls ! j"
        using lj j(4) by simp
      have lj16: "ls ! j \<le> 16"
        using l16 jn lsl by simp
      have cj: "count_list (take j ls) (ls ! j) \<le> j"
        using count_le_length[of "take j ls" "ls ! j"] by simp
      show ?thesis
        unfolding v
        apply (simp only: prod.case)
        apply runs_to_vcg
        subgoal using lj lj16 by (simp add: word_less_nat_alt)
        subgoal using j(4) jn n by (simp add: word_less_nat_alt)
        subgoal
        proof -
          have av: "aview (fupdate (ls ! j) (\<lambda>v. v + 1) (hb_c_'' t)) =
              (aview (hb_c_'' t))(ls ! j := aview (hb_c_'' t) (ls ! j) + 1)"
            by (rule aview_fupdate_inc) (use lj16 j(5) cj n jn in simp_all)
          have ui: "unat (i - 1) = unat n - Suc j"
            using i0 j(3) by (simp add: unat_minus_one)
          have up: "unat (pp + 1) = unat b + Suc j"
            using j(4) jn n by (simp add: unat_add_lem[THEN iffD1])
          show ?thesis
            unfolding I_def
            apply (rule exI[of _ "Suc j"])
            using j jn av ui up lsl lj' by (auto simp: count_take_Suc ui)
        qed
        subgoal using i0 by (simp add: unat_minus_one unat_gt_0)
        done
    qed
    done
qed

subsection \<open>Minimum and maximum code length\<close>

lemma min_loop:
  fixes c :: "nat \<Rightarrow> nat"
  assumes c: "\<forall>k < 17. aview (hb_c_'' s) k = c k"
    and ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> c k \<noteq> 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> c k \<noteq> 0"
  shows "(finally (whileLoop (\<lambda>j s. j \<le> 0x10)
      (\<lambda>j. do { condition (\<lambda>s. hb_c_'' s.[unat j] \<noteq> 0) (throw j) skip; return (j + 1) })
      1) :: (32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (of_nat j0) \<and> t = s\<rbrace>"
proof -
  obtain k1 where k1: "1 \<le> k1" "k1 \<le> 16" "c k1 \<noteq> 0"
    using ex by blast
  have j0: "1 \<le> j0" "c j0 \<noteq> 0" "j0 \<le> k1"
    using LeastI[of "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0" k1] Least_le[of "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0" k1] k1
    unfolding j0_def by simp_all
  have below: "c k = 0" if "1 \<le> k" "k < j0" for k
    using not_less_Least[of k "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0"] that unfolding j0_def by auto
  define LI where "LI = (\<lambda>(r :: (32 word option, 32 word) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>j. r = Result j \<longrightarrow> 1 \<le> unat j \<and> unat j \<le> j0) \<and> (\<forall>e. r = Exn e \<longrightarrow> unat e = j0))"
  have nz: "hb_c_'' s.[unat j] \<noteq> 0 \<longleftrightarrow> c (unat j) \<noteq> 0" if "unat j \<le> 16" for j :: "32 word"
  proof -
    have "unat (hb_c_'' s.[unat j]) = c (unat j)"
      using c that by (simp add: aview_def)
    then show ?thesis
      by (metis unat_eq_zero)
  qed
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(j :: 32 word, t :: lifted_globals). 17 - unat j)"])
    subgoal by simp
    subgoal unfolding LI_def using j0 by simp
    subgoal premises p for j t
    proof -
      have "unat j \<le> j0" "1 \<le> unat j"
        using p(2) unfolding LI_def by auto
      moreover have "16 < unat j"
        using p(1) by (simp add: word_le_nat_alt)
      ultimately show ?thesis
        using j0 k1 by simp
    qed
    subgoal premises p for e t
    proof -
      have "unat e = j0" "t = s"
        using p unfolding LI_def by auto
      then show ?thesis
        by (auto intro: word_of_unat)
    qed
    subgoal premises p for j t
    proof -
      have t: "t = s" and jb: "1 \<le> unat j" "unat j \<le> j0"
        using p(2) unfolding LI_def by auto
      have j16: "unat j \<le> 16"
        using p(1) by (simp add: word_le_nat_alt)
      show ?thesis
        apply runs_to_vcg
        subgoal premises q
        proof -
          have "c (unat j) \<noteq> 0"
            using q nz[OF j16] t by simp
          then have "unat j = j0"
          proof -
            assume cz: "c (unat j) \<noteq> 0"
            show ?thesis
            proof (rule ccontr)
              assume "unat j \<noteq> j0"
              then have "unat j < j0"
                using jb by simp
              then show False
                using below[OF jb(1)] cz by simp
            qed
          qed
          then show ?thesis
            unfolding LI_def using t by simp
        qed
        subgoal premises q
        proof -
          have "c (unat j) = 0"
            using q nz[OF j16] t by simp
          then have jl: "unat j < j0"
            using jb j0(2) by (cases "unat j = j0") auto
          have "unat (j + 1) = unat j + 1"
            using j16 by (simp add: unat_add_lem[THEN iffD1])
          then show ?thesis
            unfolding LI_def using t jb jl j16 by simp
        qed
        subgoal using j16 by (simp add: unat_add_lem[THEN iffD1])
        done
    qed
    done
qed

lemma min_loop2:
  fixes c :: "nat \<Rightarrow> nat"
  assumes c: "\<forall>k < 17. aview (hb_c_'' s) k = c k"
    and ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> c k \<noteq> 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> c k \<noteq> 0"
  shows "(whileLoop (\<lambda>j s. j \<le> 0x10)
      (\<lambda>j. do { condition (\<lambda>s. hb_c_'' s.[unat j] \<noteq> 0) (throw j) skip; return (j + 1) })
      1 :: (32 word, 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Exn (of_nat j0) \<and> t = s\<rbrace>"
proof -
  obtain k1 where k1: "1 \<le> k1" "k1 \<le> 16" "c k1 \<noteq> 0"
    using ex by blast
  have j0: "1 \<le> j0" "c j0 \<noteq> 0" "j0 \<le> k1"
    using LeastI[of "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0" k1] Least_le[of "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0" k1] k1
    unfolding j0_def by simp_all
  have below: "c k = 0" if "1 \<le> k" "k < j0" for k
    using not_less_Least[of k "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0"] that unfolding j0_def by auto
  define LI where "LI = (\<lambda>(r :: (32 word option, 32 word) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>j. r = Result j \<longrightarrow> 1 \<le> unat j \<and> unat j \<le> j0) \<and> (\<forall>e. r = Exn e \<longrightarrow> unat e = j0))"
  have nz: "hb_c_'' s.[unat j] \<noteq> 0 \<longleftrightarrow> c (unat j) \<noteq> 0" if "unat j \<le> 16" for j :: "32 word"
  proof -
    have "unat (hb_c_'' s.[unat j]) = c (unat j)"
      using c that by (simp add: aview_def)
    then show ?thesis
      by (metis unat_eq_zero)
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(j :: 32 word, t :: lifted_globals). 17 - unat j)"])
    subgoal by simp
    subgoal unfolding LI_def using j0 by simp
    subgoal premises p for j t
    proof -
      have "unat j \<le> j0" "1 \<le> unat j"
        using p(2) unfolding LI_def by auto
      moreover have "16 < unat j"
        using p(1) by (simp add: word_le_nat_alt)
      ultimately show ?thesis
        using j0 k1 by simp
    qed
    subgoal premises p for e t
    proof -
      have "unat e = j0" "t = s"
        using p unfolding LI_def by auto
      then show ?thesis
        by (auto intro: word_of_unat)
    qed
    subgoal premises p for j t
    proof -
      have t: "t = s" and jb: "1 \<le> unat j" "unat j \<le> j0"
        using p(2) unfolding LI_def by auto
      have j16: "unat j \<le> 16"
        using p(1) by (simp add: word_le_nat_alt)
      show ?thesis
        apply runs_to_vcg
        subgoal premises q
        proof -
          have "c (unat j) \<noteq> 0"
            using q nz[OF j16] t by simp
          then have "unat j = j0"
          proof -
            assume cz: "c (unat j) \<noteq> 0"
            show ?thesis
            proof (rule ccontr)
              assume "unat j \<noteq> j0"
              then have "unat j < j0"
                using jb by simp
              then show False
                using below[OF jb(1)] cz by simp
            qed
          qed
          then show ?thesis
            unfolding LI_def using t by simp
        qed
        subgoal premises q
        proof -
          have "c (unat j) = 0"
            using q nz[OF j16] t by simp
          then have jl: "unat j < j0"
            using jb j0(2) by (cases "unat j = j0") auto
          have "unat (j + 1) = unat j + 1"
            using j16 by (simp add: unat_add_lem[THEN iffD1])
          then show ?thesis
            unfolding LI_def using t jb jl j16 by simp
        qed
        subgoal using j16 by (simp add: unat_add_lem[THEN iffD1])
        done
    qed
    done
qed

lemma max_loop:
  fixes c :: "nat \<Rightarrow> nat"
  assumes c: "\<forall>k < 17. aview (hb_c_'' s) k = c k"
    and ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> c k \<noteq> 0"
  defines "g0 \<equiv> GREATEST k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0"
  shows "(finally (whileLoop (\<lambda>i s. i \<noteq> 0)
      (\<lambda>i. do { guard (\<lambda>_. i < 0x11); condition (\<lambda>s. hb_c_'' s.[unat i] \<noteq> 0) (throw i) skip; return (i - 1) })
      0x10) :: (32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (of_nat g0) \<and> t = s\<rbrace>"
proof -
  obtain k1 where k1: "1 \<le> k1" "k1 \<le> 16" "c k1 \<noteq> 0"
    using ex by blast
  have bnd: "\<forall>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0 \<longrightarrow> k \<le> 16"
    by simp
  have g0: "g0 \<le> 16" "1 \<le> g0" "c g0 \<noteq> 0"
    using GreatestI_nat[of "\<lambda>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0" k1 16] k1 unfolding g0_def by auto
  have above: "c k = 0" if "g0 < k" "k \<le> 16" for k
    using Greatest_le_nat[of "\<lambda>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0" k 16] that g0 unfolding g0_def by fastforce
  define LI where "LI = (\<lambda>(r :: (32 word option, 32 word) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>i. r = Result i \<longrightarrow> g0 \<le> unat i \<and> unat i \<le> 16) \<and> (\<forall>e. r = Exn e \<longrightarrow> unat e = g0))"
  have nz: "hb_c_'' s.[unat i] \<noteq> 0 \<longleftrightarrow> c (unat i) \<noteq> 0" if "unat i \<le> 16" for i :: "32 word"
  proof -
    have "unat (hb_c_'' s.[unat i]) = c (unat i)"
      using c that by (simp add: aview_def)
    then show ?thesis
      by (metis unat_eq_zero)
  qed
  show ?thesis
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(i :: 32 word, t :: lifted_globals). unat i)"])
    subgoal by simp
    subgoal unfolding LI_def using g0 by simp
    subgoal premises p for i t
    proof -
      have "g0 \<le> unat i"
        using p(2) unfolding LI_def by auto
      then show ?thesis
        using p(1) g0 by simp
    qed
    subgoal premises p for e t
    proof -
      have "unat e = g0" "t = s"
        using p unfolding LI_def by auto
      then show ?thesis
        by (auto intro: word_of_unat)
    qed
    subgoal premises p for i t
    proof -
      have t: "t = s" and ib: "g0 \<le> unat i" "unat i \<le> 16"
        using p(2) unfolding LI_def by auto
      have i0: "i \<noteq> 0"
        using p(1) by simp
      show ?thesis
        apply runs_to_vcg
        subgoal using ib by (simp add: word_less_nat_alt)
        subgoal premises q
        proof -
          have "c (unat i) \<noteq> 0"
            using q nz[OF ib(2)] t by simp
          then have "unat i = g0"
          proof -
            assume cz: "c (unat i) \<noteq> 0"
            show ?thesis
            proof (rule ccontr)
              assume "unat i \<noteq> g0"
              then have "g0 < unat i"
                using ib by simp
              then show False
                using above[OF _ ib(2)] cz by simp
            qed
          qed
          then show ?thesis
            unfolding LI_def using t by simp
        qed
        subgoal premises q
        proof -
          have "c (unat i) = 0"
            using q nz[OF ib(2)] t by simp
          then have il: "g0 < unat i"
            using ib g0(3) by (cases "unat i = g0") auto
          have "unat (i - 1) = unat i - 1"
            using i0 by (simp add: unat_minus_one)
          then show ?thesis
            unfolding LI_def using t ib il i0 by (simp add: unat_gt_0; linarith)
        qed
        subgoal using i0 by (simp add: unat_minus_one unat_gt_0)
        done
    qed
    done
qed

lemma max_loop2:
  fixes c :: "nat \<Rightarrow> nat"
  assumes c: "\<forall>k < 17. aview (hb_c_'' s) k = c k"
    and ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> c k \<noteq> 0"
  defines "g0 \<equiv> GREATEST k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0"
  shows "(whileLoop (\<lambda>i s. i \<noteq> 0)
      (\<lambda>i. do { guard (\<lambda>_. i < 0x11); condition (\<lambda>s. hb_c_'' s.[unat i] \<noteq> 0) (throw i) skip; return (i - 1) })
      0x10 :: (32 word, 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Exn (of_nat g0) \<and> t = s\<rbrace>"
proof -
  obtain k1 where k1: "1 \<le> k1" "k1 \<le> 16" "c k1 \<noteq> 0"
    using ex by blast
  have bnd: "\<forall>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0 \<longrightarrow> k \<le> 16"
    by simp
  have g0: "g0 \<le> 16" "1 \<le> g0" "c g0 \<noteq> 0"
    using GreatestI_nat[of "\<lambda>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0" k1 16] k1 unfolding g0_def by auto
  have above: "c k = 0" if "g0 < k" "k \<le> 16" for k
    using Greatest_le_nat[of "\<lambda>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0" k 16] that g0 unfolding g0_def by fastforce
  define LI where "LI = (\<lambda>(r :: (32 word option, 32 word) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>i. r = Result i \<longrightarrow> g0 \<le> unat i \<and> unat i \<le> 16) \<and> (\<forall>e. r = Exn e \<longrightarrow> unat e = g0))"
  have nz: "hb_c_'' s.[unat i] \<noteq> 0 \<longleftrightarrow> c (unat i) \<noteq> 0" if "unat i \<le> 16" for i :: "32 word"
  proof -
    have "unat (hb_c_'' s.[unat i]) = c (unat i)"
      using c that by (simp add: aview_def)
    then show ?thesis
      by (metis unat_eq_zero)
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(i :: 32 word, t :: lifted_globals). unat i)"])
    subgoal by simp
    subgoal unfolding LI_def using g0 by simp
    subgoal premises p for i t
    proof -
      have "g0 \<le> unat i"
        using p(2) unfolding LI_def by auto
      then show ?thesis
        using p(1) g0 by simp
    qed
    subgoal premises p for e t
    proof -
      have "unat e = g0" "t = s"
        using p unfolding LI_def by auto
      then show ?thesis
        by (auto intro: word_of_unat)
    qed
    subgoal premises p for i t
    proof -
      have t: "t = s" and ib: "g0 \<le> unat i" "unat i \<le> 16"
        using p(2) unfolding LI_def by auto
      have i0: "i \<noteq> 0"
        using p(1) by simp
      show ?thesis
        apply runs_to_vcg
        subgoal using ib by (simp add: word_less_nat_alt)
        subgoal premises q
        proof -
          have "c (unat i) \<noteq> 0"
            using q nz[OF ib(2)] t by simp
          then have "unat i = g0"
          proof -
            assume cz: "c (unat i) \<noteq> 0"
            show ?thesis
            proof (rule ccontr)
              assume "unat i \<noteq> g0"
              then have "g0 < unat i"
                using ib by simp
              then show False
                using above[OF _ ib(2)] cz by simp
            qed
          qed
          then show ?thesis
            unfolding LI_def using t by simp
        qed
        subgoal premises q
        proof -
          have "c (unat i) = 0"
            using q nz[OF ib(2)] t by simp
          then have il: "g0 < unat i"
            using ib g0(3) by (cases "unat i = g0") auto
          have "unat (i - 1) = unat i - 1"
            using i0 by (simp add: unat_minus_one)
          then show ?thesis
            unfolding LI_def using t ib il i0 by (simp add: unat_gt_0; linarith)
        qed
        subgoal using i0 by (simp add: unat_minus_one unat_gt_0)
        done
    qed
    done
qed

subsection \<open>The Kraft check\<close>

lemma y_loop:
  fixes c :: "nat \<Rightarrow> nat" and jw iw :: "32 word"
  assumes c: "\<forall>k < 17. aview (hb_c_'' s) k = c k" and cb: "\<forall>k < 17. c k \<le> 2 ^ 16"
    and j: "1 \<le> j0" "j0 \<le> G" "G \<le> 16" "unat jw = j0" "unat iw = G"
  shows "(whileLoop (\<lambda>(j, y) s. j < iw)
      (\<lambda>(j, y). do {
         liftE (do {
           guard (\<lambda>s. j < 0x11);
           guard (\<lambda>s. - INT_MAX - 1 \<le> y - sint (hb_c_'' s.[unat j]));
           guard (\<lambda>s. y - sint (hb_c_'' s.[unat j]) \<le> INT_MAX)
         });
         y \<leftarrow> gets (\<lambda>s. y - sint (hb_c_'' s.[unat j]));
         when (y < 0) (throw 2);
         liftE (do {
           guard (\<lambda>s. nat y < 1073741824);
           guard (\<lambda>_. y * 2 \<le> INT_MAX);
           return (j + 1, y * 2)
         })
       }) (jw, 2 ^ j0) :: (int, 32 word \<times> int, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>r t. t = s \<and> ((r = Exn 2 \<and> (\<exists>k. j0 \<le> k \<and> k < G \<and> yv c j0 k < int (c k))) \<or>
       (r = Result (iw, yv c j0 G) \<and> (\<forall>k. j0 \<le> k \<and> k < G \<longrightarrow> int (c k) \<le> yv c j0 k)))\<rbrace>"
proof -
  define LI where "LI = (\<lambda>(r :: (int option, 32 word \<times> int) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>j y. r = Result (j, y) \<longrightarrow> j0 \<le> unat j \<and> unat j \<le> G \<and> y = yv c j0 (unat j) \<and> 0 \<le> y \<and>
       (\<forall>k. j0 \<le> k \<and> k < unat j \<longrightarrow> int (c k) \<le> yv c j0 k)) \<and>
    (\<forall>e. r = Exn e \<longrightarrow> e = 2 \<and> (\<exists>k. j0 \<le> k \<and> k < G \<and> yv c j0 k < int (c k))))"
  have hc: "sint (hb_c_'' s.[k]) = int (c k)" if "k < 17" for k
  proof -
    have "unat (hb_c_'' s.[k]) = c k"
      using c that by (simp add: aview_def)
    moreover have "c k < 2 ^ 31"
    proof -
      have "c k \<le> 2 ^ 16"
        using cb that by simp
      then show ?thesis
        by simp
    qed
    ultimately show ?thesis
      using sint_u32[of "hb_c_'' s.[k]"] by simp
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>((j :: 32 word, y :: int), t :: lifted_globals). G - unat j)"])
    subgoal by simp
    subgoal unfolding LI_def using j by simp
    subgoal premises p for v t
    proof -
      obtain jj y where v: "v = (jj, y)"
        by (cases v)
      have t: "t = s" and inv: "j0 \<le> unat jj" "unat jj \<le> G" "y = yv c j0 (unat jj)"
        "\<forall>k. j0 \<le> k \<and> k < unat jj \<longrightarrow> int (c k) \<le> yv c j0 k"
        using p(2) v unfolding LI_def by auto
      have "\<not> jj < iw"
        using p(1) v by simp
      then have "unat jj = G"
        using inv(2) j(5) by (simp add: word_less_nat_alt)
      then have "jj = iw"
        using j(5) by (metis word_unat.Rep_inject)
      then show ?thesis
        using t inv \<open>unat jj = G\<close> v by simp
    qed
    subgoal premises p for e t
      using p unfolding LI_def by auto
    subgoal premises p for v t
    proof -
      obtain jj y where v: "v = (jj, y)"
        by (cases v)
      have t: "t = s" and inv: "j0 \<le> unat jj" "unat jj \<le> G" "y = yv c j0 (unat jj)" "0 \<le> y"
        "\<forall>k. j0 \<le> k \<and> k < unat jj \<longrightarrow> int (c k) \<le> yv c j0 k"
        using p(2) v unfolding LI_def by auto
      have jl: "unat jj < G"
        using p(1) v j(5) by (simp add: word_less_nat_alt)
      define k where "k = unat jj"
      have k16: "k < 16"
        using jl j(3) by (simp add: k_def)
      have hck: "sint (hb_c_'' s.[unat jj]) = int (c k)"
        using hc[of k] k16 by (simp add: k_def)
      have ck: "c k \<le> 2 ^ 16"
        using cb k16 by simp
      have yb: "y \<le> 2 ^ 16"
      proof -
        have "y \<le> 2 ^ k"
          using inv(3) yv_le[of c j0 k] by (simp add: k_def)
        also have "(2::int) ^ k \<le> 2 ^ 16"
          using k16 by (intro power_increasing) simp_all
        finally show ?thesis .
      qed
      have uj: "unat (jj + 1) = Suc k"
        using k16 by (simp add: k_def unat_add_lem[THEN iffD1])
      have ys: "2 * (y - int (c k)) = yv c j0 (Suc k)"
        using yv_Suc[of j0 k c] inv(1,3) by (simp add: k_def)
      show ?thesis
        unfolding v t
        apply (simp only: prod.case)
        apply runs_to_vcg
        subgoal using k16 by (simp add: word_less_nat_alt k_def)
        subgoal using hck inv(4) ck by (simp add: INT_MAX_def)
        subgoal using hck yb by (simp add: INT_MAX_def)
        subgoal premises q
        proof -
          have w: "j0 \<le> k \<and> k < G \<and> yv c j0 k < int (c k)"
            using q hck inv(1,3) jl by (simp add: k_def)
          show ?thesis
            unfolding LI_def using w by (simp; blast)
        qed
        subgoal using hck yb inv(4) by simp
        subgoal using hck yb by (simp add: INT_MAX_def)
        subgoal premises q
        proof -
          have ge: "int (c k) \<le> y"
            using q hck by simp
          have allk: "\<forall>k'. j0 \<le> k' \<and> k' < unat (jj + 1) \<longrightarrow> int (c k') \<le> yv c j0 k'"
          proof (intro allI impI)
            fix k' assume k': "j0 \<le> k' \<and> k' < unat (jj + 1)"
            show "int (c k') \<le> yv c j0 k'"
            proof (cases "k' = k")
              case True
              then show ?thesis
                using ge inv(3) by (simp add: k_def)
            next
              case False
              then have "k' < unat jj"
                using k' uj by (simp add: k_def)
              then show ?thesis
                using inv(5) k' by blast
            qed
          qed
          have yn: "y * 2 - sint (hb_c_'' s.[unat jj]) * 2 = yv c j0 (unat (jj + 1))"
            using ys hck uj by (simp add: algebra_simps)
          have b: "j0 \<le> unat (jj + 1)" "unat (jj + 1) \<le> G" "0 \<le> y * 2 - sint (hb_c_'' s.[unat jj]) * 2"
            using uj inv(1) jl ge hck by (simp_all add: k_def)
          show ?thesis
            unfolding LI_def using yn b allk by simp
        qed
        subgoal using uj jl by (simp add: k_def)
        done
    qed
    done
qed

subsection \<open>The whole of \<open>huft_build\<close>\<close>

definition hb_count :: "32 word \<Rightarrow> 32 word \<Rightarrow> (unit, lifted_globals) res_monad" where
  "hb_count b n = do {
     i \<leftarrow> whileLoop (\<lambda>i s. i \<le> 0x10)
       (\<lambda>i. do { modify (hb_c_''_update (\<lambda>a. Arrays.update a (unat i) 0)); return (i + 1) }) (0 :: 32 word);
     guard (\<lambda>s. ll_'' s.[unat b] < 0x11);
     guard (\<lambda>s. b < 0x13C);
     modify (\<lambda>s. hb_c_''_update (fupdate (unat (ll_'' s.[unat b])) (\<lambda>v. v + 1)) s);
     whileLoop (\<lambda>(i, p) s. i \<noteq> 0)
       (\<lambda>(i, p). do {
          guard (\<lambda>s. ll_'' s.[unat p] < 0x11);
          guard (\<lambda>s. p < 0x13C);
          modify (\<lambda>s. hb_c_''_update (fupdate (unat (ll_'' s.[unat p])) (\<lambda>v. v + 1)) s);
          return (i - 1, p + 1)
        }) (n - 1, b + 1);
     return ()
   }"

definition hb_zero :: "32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> (int, lifted_globals) res_monad" where
  "hb_zero t m = do {
     q \<leftarrow> huft_alloc' 3;
     condition (\<lambda>s. q = 0)
       (return 3)
       (do {
          guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint q));
          modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint q :=
            t_C_update (\<lambda>a. 0) (a (huft_pool_'' s +\<^sub>p uint q)))) s);
          guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (q + 1)));
          modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint (q + 1) :=
            e_C_update (\<lambda>a. 0x63) (a (huft_pool_'' s +\<^sub>p uint (q + 1))))) s);
          modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint (q + 1) :=
            b_C_update (\<lambda>a. 1) (a (huft_pool_'' s +\<^sub>p uint (q + 1))))) s);
          guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint (q + 2)));
          modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint (q + 2) :=
            e_C_update (\<lambda>a. 0x63) (a (huft_pool_'' s +\<^sub>p uint (q + 2))))) s);
          modify (\<lambda>s. heap_huft_C_update (\<lambda>a. a(huft_pool_'' s +\<^sub>p uint (q + 2) :=
            b_C_update (\<lambda>a. 1) (a (huft_pool_'' s +\<^sub>p uint (q + 2))))) s);
          guard (\<lambda>s. IS_VALID(32 word) s t);
          modify (heap_w32_update (\<lambda>h. h(t := q + 1)));
          guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) m));
          modify (heap_w32_update (\<lambda>h. h(PTR_COERCE(32 signed word \<rightarrow> 32 word) m := 1)));
          return 0
        })
   }"

definition hb_lens :: "32 signed word ptr \<Rightarrow> (32 word \<times> 32 word, lifted_globals) res_monad" where
  "hb_lens m = do {
     guard (\<lambda>s. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) m));
     modify (\<lambda>s. s\<lparr>hb_l_'' := UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (PTR_COERCE(32 signed word \<rightarrow> 32 word) m))\<rparr>);
     j \<leftarrow> finally (whileLoop (\<lambda>j s. j \<le> 0x10)
            (\<lambda>j. do { condition (\<lambda>s. hb_c_'' s.[unat j] \<noteq> 0) (throw j) skip; return (j + 1) }) 1);
     modify (hb_k_''_update (\<lambda>old. UCAST(32 \<rightarrow> 32 signed) j));
     condition (\<lambda>s. SCAST(32 signed \<rightarrow> 32) (hb_l_'' s) < j)
       (modify (hb_l_''_update (\<lambda>old. UCAST(32 \<rightarrow> 32 signed) j))) skip;
     i \<leftarrow> finally (whileLoop (\<lambda>i s. i \<noteq> 0)
            (\<lambda>i. do { guard (\<lambda>_. i < 0x11); condition (\<lambda>s. hb_c_'' s.[unat i] \<noteq> 0) (throw i) skip;
                      return (i - 1) }) 0x10);
     modify (hb_g_''_update (\<lambda>old. UCAST(32 \<rightarrow> 32 signed) i));
     condition (\<lambda>s. i < SCAST(32 signed \<rightarrow> 32) (hb_l_'' s))
       (modify (hb_l_''_update (\<lambda>old. UCAST(32 \<rightarrow> 32 signed) i))) skip;
     modify (\<lambda>s. heap_w32_update (\<lambda>a. a(PTR_COERCE(32 signed word \<rightarrow> 32 word) m := UCAST(32 signed \<rightarrow> 32) (hb_l_'' s))) s);
     return (j, i)
   }"

definition hb_loop :: "(int, unit, lifted_globals) exn_monad" where
  "hb_loop = whileLoop (\<lambda>ret s. hb_k_'' s \<le>s hb_g_'' s)
         (\<lambda>ret. do {
            liftE (do { guard (\<lambda>s. hb_k_'' s <s 0x11); guard (\<lambda>s. 0 \<le>s hb_k_'' s) });
            a \<leftarrow> gets (\<lambda>s. hb_c_'' s.[unat (hb_k_'' s)]);
            a \<leftarrow> whileLoop (\<lambda>a s. a \<noteq> 0)
              (\<lambda>a. do {
                 a \<leftarrow> return (a - 1);
                 r \<leftarrow> liftE (huft_tables' a);
                 unless (r = 0) (throw r);
                 liftE (do { ret \<leftarrow> huft_entry'; return a })
               }) a;
            liftE (do {
              guard (\<lambda>s. 0 \<le> 2147483649 + sint (hb_k_'' s));
              guard (\<lambda>s. sint (hb_k_'' s) < INT_MAX);
              modify (hb_k_''_update (\<lambda>a. a + 1))
            })
          }) ()"

lemma hb_loop_correct:
  assumes su: "bsetup ks G L V N s0"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and bi: "binv ks G L V N s0 s 0"
  shows "hb_loop \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> binv ks G L V N s0 t (length ks)\<rbrace>"
  unfolding hb_loop_def by (rule outer_loop[OF su hk bi])


lemma hb_loop_correct0:
  assumes su: "bsetup ks G L (\<lambda>m. hval (s\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s"
    and hk: "hb_k_'' s = of_nat (ks ! 0)"
    and bi: "binv ks G L (\<lambda>m. hval (s\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s s 0"
  shows "hb_loop \<bullet> s \<lbrace>\<lambda>r t.
    r = Result () \<and> binv ks G L (\<lambda>m. hval (s\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s t (length ks) \<and>
      bsetup ks G L (\<lambda>m. hval (s\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s\<rbrace>"
  by (rule runs_to_weaken[OF hb_loop_correct[OF su hk bi]]) (use su in auto)

definition hb_init :: "32 word \<Rightarrow> 32 word \<Rightarrow> 16 word ptr \<Rightarrow> 16 word ptr \<Rightarrow> 32 word ptr \<Rightarrow> (unit, lifted_globals) res_monad" where
  "hb_init n sa d e t = do {
     modify (hb_n_''_update (\<lambda>old. n));
     modify (hb_s_''_update (\<lambda>old. sa));
     modify (hb_d_''_update (\<lambda>old. d));
     modify (hb_e_''_update (\<lambda>old. e));
     modify (hb_r_''_update (\<lambda>old. t));
     modify (hb_t_''_update (\<lambda>old. 0))
   }"

definition hb_main :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (int, lifted_globals) res_monad" where
  "hb_main b n j i = do {
     guard (\<lambda>s. (2::nat) ^ unat j < 2147483648);
     finally (do {
       (j, y) \<leftarrow> whileLoop (\<lambda>(j, y) s. j < i)
         (\<lambda>(j, y). do {
            liftE (do {
              guard (\<lambda>s. j < 0x11);
              guard (\<lambda>s. - INT_MAX - 1 \<le> y - sint (hb_c_'' s.[unat j]));
              guard (\<lambda>s. y - sint (hb_c_'' s.[unat j]) \<le> INT_MAX)
            });
            y \<leftarrow> gets (\<lambda>s. y - sint (hb_c_'' s.[unat j]));
            when (y < 0) (throw 2);
            liftE (do {
              guard (\<lambda>s. nat y < 1073741824);
              guard (\<lambda>_. y * 2 \<le> INT_MAX);
              return (j + 1, y * 2)
            })
          }) (j, sint ((2::32 signed word) ^ unat j));
       liftE (do {
         guard (\<lambda>s. i < 0x11);
         guard (\<lambda>s. - INT_MAX - 1 \<le> y - sint (hb_c_'' s.[unat i]));
         guard (\<lambda>s. y - sint (hb_c_'' s.[unat i]) \<le> INT_MAX)
       });
       y \<leftarrow> gets (\<lambda>s. y - sint (hb_c_'' s.[unat i]));
       when (y < 0) (throw 2);
       modify (hb_c_''_update (fupdate (unat i) (\<lambda>v. v + word_of_int y)));
       ret \<leftarrow> liftE (huft_sort' b n i);
       liftE (do { guard (\<lambda>s. hb_g_'' s <s 0x11); guard (\<lambda>s. 0 \<le>s hb_g_'' s) });
       modify (\<lambda>s. s\<lparr>hb_n_'' := hb_x_'' s.[unat (hb_g_'' s)]\<rparr>);
       modify (hb_x_''_update (\<lambda>a. Arrays.update a 0 0));
       modify (hb_i_''_update (\<lambda>old. 0));
       modify (hb_p_''_update (\<lambda>old. 0));
       modify (hb_h_''_update (\<lambda>old. - 1));
       liftE (do {
         guard (\<lambda>s. sint (hb_l_'' s) \<le> INT_MAX + 1);
         guard (\<lambda>s. - sint (hb_l_'' s) \<le> INT_MAX)
       });
       modify (\<lambda>s. s\<lparr>hb_w_'' := - hb_l_'' s\<rparr>);
       modify (hb_u_''_update (\<lambda>a. Arrays.update a 0 0));
       modify (hb_q_''_update (\<lambda>old. 0));
       modify (hb_z_''_update (\<lambda>old. 0));
       ret \<leftarrow> hb_loop;
       ret \<leftarrow> gets (\<lambda>s. y \<noteq> 0 \<and> hb_g_'' s \<noteq> 1);
       throw (if ret then 1 else 0)
     })
   }"

lemma huft_build_split:
  "huft_build' b n sa d e t m = do {
     hb_init n sa d e t;
     hb_count b n;
     condition (\<lambda>s. hb_c_'' s.[0] = n) (hb_zero t m) (do { (j, i) \<leftarrow> hb_lens m; hb_main b n j i })
   }"
  unfolding huft_build'_def hb_init_def hb_count_def hb_zero_def hb_lens_def hb_main_def hb_loop_def
  by (simp add: bind_assoc)

definition lens_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "lens_erase y = y\<lparr>hb_l_'' := 0, hb_k_'' := 0, hb_g_'' := 0, heap_w32 := undefined\<rparr>"

lemma lens_erase_upd [simp]:
  "lens_erase (hb_l_''_update f y) = lens_erase y" "lens_erase (hb_k_''_update f1 y) = lens_erase y"
  "lens_erase (hb_g_''_update f2 y) = lens_erase y" "lens_erase (heap_w32_update f3 y) = lens_erase y"
  by (simp_all add: lens_erase_def)

lemma hb_lens_correct:
  fixes c :: "nat \<Rightarrow> nat" and s :: lifted_globals
  assumes c: "\<forall>k < 17. aview (hb_c_'' s) k = c k"
    and ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> c k \<noteq> 0"
    and m: "slv s m = of_nat m0" "1 \<le> m0" "m0 \<le> 9" and vm: "IS_VALID(32 word) s (mptr m)"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> c k \<noteq> 0"
    and "g0 \<equiv> GREATEST k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0"
  defines "L \<equiv> min (max m0 j0) g0"
  shows "hb_lens m \<bullet> s \<lbrace>\<lambda>r t. r = Result (of_nat j0, of_nat g0) \<and>
    hb_k_'' t = of_nat j0 \<and> hb_g_'' t = of_nat g0 \<and> slv t m = of_nat L \<and> hb_l_'' t = of_nat L \<and>
    lens_erase t = lens_erase s \<and> (\<forall>p. p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p)\<rbrace>"
proof -
  obtain k1 where k1: "1 \<le> k1" "k1 \<le> 16" "c k1 \<noteq> 0"
    using ex by blast
  have j0: "1 \<le> j0" "j0 \<le> k1"
    using LeastI[of "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0" k1] Least_le[of "\<lambda>k. 1 \<le> k \<and> c k \<noteq> 0" k1] k1
    unfolding j0_def by simp_all
  have g0: "g0 \<le> 16" "1 \<le> g0"
    using GreatestI_nat[of "\<lambda>k. k \<le> 16 \<and> 1 \<le> k \<and> c k \<noteq> 0" k1 16] k1 unfolding g0_def by auto
  have uj: "unat (of_nat j0 :: 32 word) = j0" "unat (of_nat g0 :: 32 word) = g0"
    using j0 k1 g0 by (simp_all add: unat_of_nat_eq)
  have cm: "SCAST(32 signed \<rightarrow> 32) (slv s m) < of_nat j0 \<longleftrightarrow> m0 < j0"
    using m j0 k1 uj by (simp add: word_less_nat_alt unat_of_nat_eq)
  define l1 where "l1 = max m0 j0"
  have l1: "l1 \<le> 16"
    using m j0 k1 by (simp add: l1_def)
  have cg: "(of_nat g0 :: 32 word) < SCAST(32 signed \<rightarrow> 32) (of_nat l1 :: 32 signed word) \<longleftrightarrow> g0 < l1"
    using l1 g0 uj by (simp add: word_less_nat_alt unat_of_nat_eq)
  have ucj: "UCAST(32 \<rightarrow> 32 signed) (of_nat j0) = (of_nat j0 :: 32 signed word)"
    "UCAST(32 \<rightarrow> 32 signed) (of_nat g0) = (of_nat g0 :: 32 signed word)"
    by simp_all
  have c1: "\<forall>k < 17. aview (hb_c_'' (s\<lparr>hb_l_'' := slv s m\<rparr>)) k = c k"
    using c by simp
  have gG: "(GREATEST k. k \<le> 16 \<and> Suc 0 \<le> k \<and> 0 < c k) = g0"
    by (simp add: g0_def)
  show ?thesis
    unfolding hb_lens_def
    apply runs_to_vcg
    subgoal by (rule vm)
    apply (rule runs_to_weaken[OF min_loop2[OF c1 ex]])
    apply (fold j0_def)
    apply clarsimp
    apply runs_to_vcg
     apply (all \<open>rule runs_to_weaken[OF max_loop2[OF _ ex]]\<close>)
       apply (all \<open>(simp add: c)?\<close>)
     apply (all \<open>(fold g0_def)?\<close>)
     apply (all \<open>clarsimp\<close>)
     apply (all \<open>runs_to_vcg\<close>)
    using cm cg ucj m g0 j0 k1 l1 by (auto simp: gG L_def l1_def min_def max_def word_less_nat_alt unat_of_nat_eq
      unsigned_of_nat word_of_nat_eq_iff)
qed

lemma hb_count_correct:
  fixes ls :: "nat list" and s :: lifted_globals
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316"
    and l16: "\<forall>x \<in> set ls. x \<le> 16"
  shows "hb_count b n \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> (\<forall>k < 17. aview (hb_c_'' t) k = count_list ls k) \<and>
    ce t = ce s\<rbrace>"
proof -
  have lsl: "length ls = unat n"
    using ls by simp
  have ls0: "ls ! 0 = aview (ll_'' s) (unat b)"
    using ls n by simp
  show ?thesis
    unfolding hb_count_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF clear_loop])
    subgoal premises p for r t1
    proof -
      have z: "\<forall>k < 17. aview (hb_c_'' t1) k = 0" and ce1: "ce t1 = ce s"
        using p by blast+
      have ll1: "ll_'' t1 = ll_'' s"
        using ce_sel(1)[OF ce1] .
      have l0: "ls ! 0 \<le> 16"
        using l16 lsl n by (metis length_greater_0_conv less_le_trans nth_mem zero_less_one le_trans)
      have ub: "unat (ll_'' t1.[unat b]) = ls ! 0"
        using ls0 ll1 n by (simp add: aview_def)
      let ?t1' = "hb_c_''_update (fupdate (unat (ll_'' t1.[unat b])) (\<lambda>v. v + 1)) t1"
      have c1: "\<forall>k < 17. aview (hb_c_'' ?t1') k = count_list (take 1 ls) k"
      proof -
        have "aview (fupdate (ls ! 0) (\<lambda>v. v + 1) (hb_c_'' t1)) = (aview (hb_c_'' t1))(ls ! 0 := aview (hb_c_'' t1) (ls ! 0) + 1)"
          by (rule aview_fupdate_inc) (use l0 z in simp_all)
        then show ?thesis
          using z ub n lsl by (simp add: take_Suc_conv_app_nth hd_conv_nth)
      qed
      have ls1: "ls = map (\<lambda>i. aview (ll_'' ?t1') (unat b + i)) [0..<unat n]"
        using ls ll1 by simp
      show ?thesis
        using p
        apply clarsimp
        apply runs_to_vcg
        subgoal using ub l0 by (simp add: word_less_nat_alt)
        subgoal using n by (simp add: word_less_nat_alt)
        apply (rule runs_to_weaken[OF count_loop[OF ls1 n l16 c1]])
        using ce1 by auto
    qed
    done
qed

definition zframe :: "lifted_globals \<Rightarrow> lifted_globals" where
  "zframe y = y\<lparr>heap_huft_C := undefined, huft_used_'' := 0, heap_w32 := undefined\<rparr>"

lemma hb_zero_correct:
  fixes s :: lifted_globals
  assumes us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and vt: "IS_VALID(32 word) s tp" and vm: "IS_VALID(32 word) s (mptr m)" and tm: "tp \<noteq> mptr m"
  shows "hb_zero tp m \<bullet> s \<lbrace>\<lambda>r t. (r = Result 3 \<and> t = s \<and> 0x3FFFF < used + 3) \<or> (r = Result 0 \<and> used + 3 \<le> 0x3FFFF \<and>
    slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
    (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and>
    (\<forall>x. x \<le> used \<longrightarrow> pool_of t x = pool_of s x) \<and> pool_valid t \<and> zframe t = zframe s)\<rbrace>"
proof -
  have hu: "huft_used_'' s = of_nat used"
    using us(1) by (metis word_unat.Rep_inverse)
  have uk: "uint (of_nat k + huft_used_'' s) = int (used + k)" "unat (of_nat k + huft_used_'' s) = used + k"
    if "used + k \<le> 0x3FFFF" for k
  proof -
    have "(of_nat k + huft_used_'' s) = (of_nat (used + k) :: 32 word)"
      unfolding hu by simp
    moreover have "unat (of_nat (used + k) :: 32 word) = used + k"
      by (rule unat_of_nat_eq) (use that in simp)
    ultimately show "unat (of_nat k + huft_used_'' s) = used + k"
      by (simp add: add.commute)
    then show "uint (of_nat k + huft_used_'' s) = int (used + k)"
      by (metis uint_nat)
  qed
  have pne: "huft_pool_'' s +\<^sub>p int a \<noteq> huft_pool_'' s +\<^sub>p int b" if "a \<noteq> b" "a < 0x40000" "b < 0x40000" for a b
    using ptr_add_inj_huft that by blast
  have nf: "used + 3 \<le> 0x3FFFF" if "\<not> 0x3FFFF - huft_used_'' s < 3"
  proof -
    have "unat (0x3FFFF - huft_used_'' s) = 0x3FFFF - used"
      using us by (simp add: hu unat_sub word_le_nat_alt unat_of_nat_eq)
    then show ?thesis
      using that by (simp add: word_less_nat_alt)
  qed
  have nf': "0x3FFFF < used + 3" if "0x3FFFF - huft_used_'' s < 3"
  proof (rule ccontr)
    assume "\<not> 0x3FFFF < used + 3"
    then have "unat (0x3FFFF - huft_used_'' s) = 0x3FFFF - used"
      using us by (simp add: hu unat_sub word_le_nat_alt unat_of_nat_eq)
    then show False
      using that \<open>\<not> 0x3FFFF < used + 3\<close> by (simp add: word_less_nat_alt)
  qed
  have pvv: "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int x)" if "x < 0x40000" for x
    using pv that unfolding pool_valid_def by blast
  show ?thesis
    unfolding hb_zero_def huft_alloc'_def
    apply runs_to_vcg
    subgoal premises p
      using nf'[OF p(1)] by simp
    subgoal premises p
    proof -
      have "unat (1 + huft_used_'' s) = used + 1"
        using uk(2)[of 1] nf[OF p(1)] by simp
      then show ?thesis
        using p(2) by simp
    qed
    subgoal premises p
    proof -
      have "unat (1 + huft_used_'' s) = used + 1"
        using uk(2)[of 1] nf[OF p(1)] by simp
      then show ?thesis
        using p(2) by simp
    qed
    subgoal premises p
      using uk(1)[of 1] nf[OF p(1)] pvv[of "used + 1"] by simp
    subgoal premises p
      using uk(1)[of 2] nf[OF p(1)] pvv[of "used + 2"] by simp
    subgoal premises p
      using uk(1)[of 3] nf[OF p(1)] pvv[of "used + 3"] by simp
    subgoal using vt by simp
    subgoal using vm by simp
    subgoal using tm by simp
    subgoal premises p
      using nf[OF p(1)] by simp
    subgoal premises p
    proof -
      have "huft_used_'' s + 3 = 3 + huft_used_'' s"
        by simp
      then show ?thesis
        using uk(2)[of 3] nf[OF p(1)] by (simp only:) simp
    qed
    subgoal premises p
      using uk(2)[of 2] nf[OF p(1)] tm by simp
    subgoal premises p for j
    proof -
      note n = nf[OF p(1)]
      have u: "uint (1 + huft_used_'' s) = int (used + 1)" "uint (2 + huft_used_'' s) = int (used + 2)"
        "uint (3 + huft_used_'' s) = int (used + 3)"
        using uk(1)[of 1] uk(1)[of 2] uk(1)[of 3] n by simp_all
      have ne: "huft_pool_'' s +\<^sub>p int (used + 2) \<noteq> huft_pool_'' s +\<^sub>p int (used + 3)"
        "huft_pool_'' s +\<^sub>p int (used + 1) \<noteq> huft_pool_'' s +\<^sub>p int (used + 2)"
        "huft_pool_'' s +\<^sub>p int (used + 1) \<noteq> huft_pool_'' s +\<^sub>p int (used + 3)"
        using pne[of "used + 2" "used + 3"] pne[of "used + 1" "used + 2"] pne[of "used + 1" "used + 3"] n
        by simp_all
      have v: "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (used + 2))"
        "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (used + 3))"
        using pvv[of "used + 2"] pvv[of "used + 3"] n by simp_all
      show ?thesis
      proof (cases "j = 0")
        case True
        then show ?thesis
          unfolding pool_of_hbupd pool_of_def u using ne v n
          by (simp add: ent_of_def fun_upd_apply ne[symmetric] ac_simps)
      next
        case False
        then have "j = 1"
          using p by simp
        then show ?thesis
          unfolding pool_of_hbupd pool_of_def u using ne v n
          by (simp add: ent_of_def fun_upd_apply ne[symmetric] ac_simps)
      qed
    qed
    subgoal premises p for x
    proof -
      note n = nf[OF p(1)]
      have u: "uint (1 + huft_used_'' s) = int (used + 1)" "uint (2 + huft_used_'' s) = int (used + 2)"
        "uint (3 + huft_used_'' s) = int (used + 3)"
        using uk(1)[of 1] uk(1)[of 2] uk(1)[of 3] n by simp_all
      have ne: "huft_pool_'' s +\<^sub>p int x \<noteq> huft_pool_'' s +\<^sub>p int (used + 1)"
        "huft_pool_'' s +\<^sub>p int x \<noteq> huft_pool_'' s +\<^sub>p int (used + 2)"
        "huft_pool_'' s +\<^sub>p int x \<noteq> huft_pool_'' s +\<^sub>p int (used + 3)"
        using pne[of x "used + 1"] pne[of x "used + 2"] pne[of x "used + 3"] p n by simp_all
      show ?thesis
        unfolding pool_of_hbupd pool_of_def u using ne
        by (simp add: fun_upd_apply)
    qed
    subgoal using pv by (simp add: pool_valid_def)
    subgoal by (simp add: zframe_def)
    done
qed

definition hbe :: "lifted_globals \<Rightarrow> lifted_globals" where
  "hbe y = y\<lparr>heap_huft_C := undefined, hb_c_'' := undefined, hb_u_'' := undefined, hb_v_'' := undefined,
     hb_x_'' := undefined, hb_k_'' := 0, hb_g_'' := 0, hb_h_'' := 0, hb_l_'' := 0, hb_w_'' := 0,
     hb_i_'' := 0, hb_p_'' := 0, hb_q_'' := 0, hb_z_'' := 0, hb_n_'' := 0, hb_s_'' := 0, hb_d_'' := NULL, hb_e_'' := NULL,
     hb_t_'' := 0, hb_r_'' := NULL, heap_w32 := undefined, huft_used_'' := 0\<rparr>"

lemma exw:
  assumes "binv ks G L (Vf x) N x t M" "bsetup ks G L (Vf x) N x" "0 < M" "Q x"
  shows "\<exists>s0. bsetup ks G L (Vf s0) N s0 \<and> (\<exists>TBL pth. Ex (brel ks G L (Vf s0) N s0 t TBL pth M)) \<and> Q s0"
  using assms unfolding binv_def by blast

lemma hbe_bframe: "bframe t = bframe x \<Longrightarrow> hbe t = hbe x"
proof -
  assume "bframe t = bframe x"
  then have "hbe (bframe t) = hbe (bframe x)"
    by simp
  then show ?thesis
    by (simp add: hbe_def bframe_def)
qed

lemma hb_main_correct:
  fixes s :: lifted_globals and ls :: "nat list" and b n :: "32 word"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and c: "\<forall>k < 17. aview (hb_c_'' s) k = count_list ls k"
    and G: "1 \<le> G" "G \<le> 15" "\<forall>x \<in> set ls. x \<le> G" "G \<in> set ls"
    and j0: "1 \<le> j0" "j0 \<le> G" "count_list ls j0 \<noteq> 0" "\<And>t. 1 \<le> t \<Longrightarrow> t < j0 \<Longrightarrow> count_list ls t = 0"
    and L: "1 \<le> L" "L \<le> G" "j0 \<le> L" "L \<le> j0 + 8"
    and st: "hb_l_'' s = of_nat L" "hb_g_'' s = of_nat G" "hb_k_'' s = of_nat j0"
    and kr: "kraft G ls \<le> 2 ^ G"
    and few: "(kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L"
    and sy: "\<forall>k. unat (hb_s_'' s) + k < unat n \<longrightarrow>
      IS_VALID(16 word) s (hb_e_'' s +\<^sub>p int k) \<and> IS_VALID(16 word) s (hb_d_'' s +\<^sub>p int k)"
    and ht0: "hb_t_'' s = 0"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
    and vr: "IS_VALID(32 word) s (hb_r_'' s)"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  defines "ks \<equiv> hks ls G y" and "N \<equiv> length (syms ls G)"
  assumes bud: "used + tb (length ks) G L \<le> 0x3FFFF"
  shows "hb_main b n (of_nat j0) (of_nat G) \<bullet> s \<lbrace>\<lambda>r t.
    ((r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     hb_r_'' t = hb_r_'' s \<and> (\<forall>p. p \<noteq> hb_r_'' s \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
     (\<exists>s0 TBL pth used'. bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 \<and>
        brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used' \<and>
        (\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m) \<and> hb_s_'' s0 = hb_s_'' s \<and> hb_d_'' s0 = hb_d_'' s \<and>
        hb_e_'' s0 = hb_e_'' s \<and> hb_n_'' s0 = of_nat N \<and> pool_of s0 = pool_of s \<and> huft_used_'' s0 = huft_used_'' s))\<rbrace>"
proof -
  have c': "\<forall>k < 17. aview (hb_c_'' s) k = (\<lambda>k. count_list ls k) k"
    using c by simp
  have cb: "\<forall>k < 17. count_list ls k \<le> 2 ^ 16"
  proof (intro allI impI)
    fix k :: nat
    have "length ls \<le> 288"
      using ls n by simp
    then show "count_list ls k \<le> 2 ^ 16"
      using count_le_length[of ls k] by simp
  qed
  have ug: "unat (of_nat G :: 32 word) = G" "unat (of_nat j0 :: 32 word) = j0"
    using G j0 by (simp_all add: unat_of_nat_eq)
  have p2: "sint ((2::32 signed word) ^ unat (of_nat j0 :: 32 word)) = 2 ^ j0"
    using pow_signed[of j0] ug j0 G by simp
  note yl = y_loop[OF c' cb j0(1,2) _ ug(2) ug(1)]
  have cnt: "\<And>t. 1 \<le> t \<Longrightarrow> t \<le> G \<Longrightarrow> count_list ls t = count_list ls t"
    by simp
  have yk: "yv (\<lambda>k. count_list ls k) j0 G - int (count_list ls G) = 2 ^ G - int (kraft G ls)"
    by (rule yv_kraft[OF cnt j0(4) j0(1,2) G(3)])
  have yi: "int y = 2 ^ G - int (kraft G ls)"
    using kr unfolding y_def by (simp add: of_nat_diff)
  have nn: "\<not> (\<exists>k. j0 \<le> k \<and> k < G \<and> yv (\<lambda>k. count_list ls k) j0 k < int (count_list ls k))"
  proof
    assume "\<exists>k. j0 \<le> k \<and> k < G \<and> yv (\<lambda>k. count_list ls k) j0 k < int (count_list ls k)"
    then obtain k where k: "j0 \<le> k" "k < G" "yv (\<lambda>k. count_list ls k) j0 k < int (count_list ls k)"
      by blast
    have "int (count_list ls k) \<le> yv (\<lambda>k. count_list ls k) j0 k"
      by (rule yv_nonneg[OF cnt j0(1) k(1,2) G(3) kr])
    then show False
      using k(3) by simp
  qed
  have cG: "sint (hb_c_'' s.[G]) = int (count_list ls G)"
  proof -
    have "unat (hb_c_'' s.[G]) = count_list ls G"
      using c G by (simp add: aview_def)
    moreover have "count_list ls G < 2 ^ 31"
    proof -
      have "count_list ls G \<le> 2 ^ 16"
        using cb G by simp
      then show ?thesis
        by simp
    qed
    ultimately show ?thesis
      using sint_u32[of "hb_c_'' s.[G]"] by simp
  qed
  show ?thesis
    unfolding hb_main_def
    apply runs_to_vcg
    subgoal
    proof -
      have "(2::nat) ^ j0 \<le> 2 ^ 15"
        using j0 G by (intro power_increasing) simp_all
      then show ?thesis
        using ug by simp
    qed
    apply (simp only: p2)
    apply (rule runs_to_weaken[OF yl])
    subgoal using G by simp
    subgoal premises p for r t
    proof -
      have t: "t = s" and r: "r = Result (of_nat G, yv (\<lambda>k. count_list ls k) j0 G)"
        using p nn by auto
      have cG': "sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) = int (count_list ls G)"
        using cG ug by simp
      have y': "yv (count_list ls) j0 G - sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) = int y"
        using yk yi cG' by simp
      have yb: "y \<le> 2 ^ 15"
      proof -
        have "y \<le> 2 ^ G"
          unfolding y_def by simp
        also have "(2::nat) ^ G \<le> 2 ^ 15"
          using G by (intro power_increasing) simp_all
        finally show ?thesis .
      qed
      have lsl: "length ls = unat n"
        using ls by simp
      have Nl: "start ls (Suc G) \<le> 288"
        using length_syms_le[of ls G] length_syms[of ls G] lsl n by simp
      show ?thesis
        unfolding t r
        apply simp
        apply runs_to_vcg
        subgoal using G by (simp add: word_less_nat_alt ug)
        subgoal using y' by (simp add: INT_MAX_def)
        subgoal using y' yb by (simp add: INT_MAX_def)
        subgoal using y' by simp
        apply (rule runs_to_weaken[OF huft_sort'_correct[where ls = ls]])
        subgoal using n by simp
        subgoal using n by simp
        subgoal using G ug by simp
        subgoal using G ug by simp
        subgoal using ls by simp
        subgoal using G(3) ug by simp
        subgoal using c G ug by (auto simp: aview_def fupdate_def)
        subgoal using Nl ug by simp
        subgoal premises q for r t2
        proof -
          note he = q(2)[THEN conjunct2, THEN conjunct1]
          have r: "r = Result ()"
            using q(2) by blast
          have hv: "\<forall>m < N. aview (hb_v_'' t2) m = syms ls G ! m" and hx: "aview (hb_x_'' t2) G = N"
            using q(2) ug unfolding N_def by auto
          have f2: "hb_g_'' t2 = of_nat G" "hb_l_'' t2 = of_nat L" "hb_k_'' t2 = of_nat j0"
            "huft_used_'' t2 = huft_used_'' s" "ll_'' t2 = ll_'' s" "pool_valid t2 = pool_valid s"
            "hbe t2 = hbe s" "hb_r_'' t2 = hb_r_'' s" "IS_VALID(32 word) t2 = IS_VALID(32 word) s"
            "heap_w32 t2 = heap_w32 s"
            using arg_cong[OF he, of hb_g_''] arg_cong[OF he, of hb_l_''] arg_cong[OF he, of hb_k_'']
              arg_cong[OF he, of huft_used_''] arg_cong[OF he, of ll_''] arg_cong[OF he, of pool_valid]
              arg_cong[OF he, of hbe] arg_cong[OF he, of hb_r_''] arg_cong[OF he, of "\<lambda>y. IS_VALID(32 word) y"]
              arg_cong[OF he, of heap_w32] st
            by (simp_all add: hx_erase_def hbe_def pool_valid_def)
          have pt2: "pool_of t2 = pool_of s"
            using arg_cong[OF he, of pool_of] by (simp add: hx_erase_def pool_of_hbupd)
          have wc: "(word_of_int (yv (count_list ls) j0 G) :: 32 word) - hb_c_'' s.[G] = of_nat y"
          proof -
            have hcG: "hb_c_'' s.[G] = of_nat (count_list ls G)"
              using c G by (intro word_of_unat) (simp add: aview_def)
            have "yv (count_list ls) j0 G = int y + int (count_list ls G)"
              using yk yi by simp
            then show ?thesis
              unfolding hcG by simp
          qed
          have hct: "hb_c_'' t2 = fupdate G (\<lambda>v. v + of_nat y) (hb_c_'' s)"
            using arg_cong[OF he, of hb_c_''] ug wc by (simp add: hx_erase_def)
          have hc2: "\<forall>k < 17. aview (hb_c_'' t2) k = count_list ls k + (if k = G then y else 0)"
          proof (intro allI impI)
            fix k :: nat assume k: "k < 17"
            show "aview (hb_c_'' t2) k = count_list ls k + (if k = G then y else 0)"
            proof (cases "k = G")
              case True
              have "unat (hb_c_'' s.[G]) = count_list ls G"
                using c G by (simp add: aview_def)
              moreover have "count_list ls G + y < 2 ^ 32"
              proof -
                have "count_list ls G \<le> 2 ^ 16"
                  using cb G by simp
                then show ?thesis
                  using yb by simp
              qed
              ultimately have "unat (hb_c_'' s.[G] + of_nat y) = count_list ls G + y"
                using yb by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              then show ?thesis
                using True k hct by (simp add: aview_def arr_fupdate_same)
            next
              case False
              then show ?thesis
                using k hct c by (simp add: aview_def arr_fupdate_other)
            qed
          qed
          have c288: "count_list ls G \<le> 288"
            using count_le_length[of ls G] lsl n by simp
          have sz0: "start ls j0 = 0"
            by (rule start_zero) (use j0(4) in simp)
          have hk0: "ks ! 0 = j0"
            using hks_nth_start(2)[OF j0(1,2), of ls y] j0(3) sz0 unfolding ks_def by simp
          have Gc: "0 < count_list ls G"
            using G(4) count_list_0_iff[of ls G] by simp
          have lks: "length ks = N + y"
            by (simp add: ks_def N_def hks_def)
          have Npos: "0 < N"
          proof -
            have "start ls j0 < N"
              using hks_nth_start(1)[OF j0(1,2), of ls] j0(3) unfolding N_def by simp
            then show ?thesis
              by simp
          qed
          have Gm: "\<exists>m < length ks. ks ! m = G"
            using hks_nth_start(1)[OF G(1) order_refl Gc] hks_nth_start(2)[OF G(1) order_refl Gc, of y] lks
            unfolding ks_def N_def
            by (intro exI[of _ "start ls G"]) (simp add: hks_def)
          have cntks: "code_seq.hb_c ks k = count_list ls k + (if k = G then y else 0)" if "1 \<le> k" for k
          proof -
            interpret cs: code_seq "hks ls G y" G
              by (rule hks_code_seq[OF G(1)])
            have z: "count_list ls k = 0" if "G < k"
              using G(3) that by (simp add: count_list_0_iff) (meson leD)
            show ?thesis
              using hks_count[OF that, of ls G y] z unfolding ks_def cs.hb_c_def by auto
          qed
          have few': "(code_seq.complete ks G \<and> length ks < 2 ^ Suc L) \<or> G \<le> 2 * L"
          proof -
            have cp: "code_seq.complete ks G"
              using hks_tables(2)[OF G(1,3) kr L(1)] L G unfolding ks_def y_def by simp
            show ?thesis
              using few cp lks unfolding y_def N_def by auto
          qed
          have hs2: "hb_s_'' t2 = hb_s_'' s" "hb_d_'' t2 = hb_d_'' s" "hb_e_'' t2 = hb_e_'' s"
            "IS_VALID(16 word) t2 = IS_VALID(16 word) s" "hb_t_'' t2 = hb_t_'' s"
            using arg_cong[OF he, of hb_s_''] arg_cong[OF he, of hb_d_''] arg_cong[OF he, of hb_e_'']
              arg_cong[OF he, of "\<lambda>y. IS_VALID(16 word) y"] arg_cong[OF he, of hb_t_'']
            by (simp_all add: hx_erase_def)
          have symb: "\<forall>j < N. \<not> hb_v_'' t2.[j] < hb_s_'' s \<longrightarrow>
              IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s)) \<and>
              IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s))"
          proof (intro allI impI)
            fix j assume j: "j < N" and ge: "\<not> hb_v_'' t2.[j] < hb_s_'' s"
            have j288: "j < 288"
              using j Nl unfolding N_def length_syms by simp
            have uv: "unat (hb_v_'' t2.[j]) = syms ls G ! j"
              using hv[rule_format, OF j] j288 by (simp add: aview_def)
            have vl: "syms ls G ! j < unat n"
              using syms_less[of j ls G] j ls unfolding N_def by simp
            have sv: "unat (hb_s_'' s) \<le> unat (hb_v_'' t2.[j])"
              using ge by (simp add: word_less_nat_alt)
            have ud: "unat (hb_v_'' t2.[j] - hb_s_'' s) = unat (hb_v_'' t2.[j]) - unat (hb_s_'' s)"
              using sv by (simp add: unat_sub word_le_nat_alt)
            have "unat (hb_s_'' s) + unat (hb_v_'' t2.[j] - hb_s_'' s) < unat n"
              using ud sv uv vl by simp
            then show "IS_VALID(16 word) s (hb_e_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s)) \<and>
              IS_VALID(16 word) s (hb_d_'' s +\<^sub>p uint (hb_v_'' t2.[j] - hb_s_'' s))"
              using sy unfolding uint_nat by blast
          qed
          have x0: "True"
            by simp
          have pv': "pool_valid t2"
            using f2 pv by simp
            have hn: "hb_x_'' t2.[unat (hb_g_'' t2)] = of_nat N"
            proof -
              have "unat (hb_x_'' t2.[unat (hb_g_'' t2)]) = N"
                using hx f2 G ug by (simp add: aview_def unat_of_nat_eq)
              then show ?thesis
                by (rule word_of_unat)
            qed
          have sG: "sint (hb_g_'' t2) = int G" and sL: "sint (hb_l_'' t2) = int L"
            using f2 G L by (simp_all add: sint_of_nat_small)
          show ?thesis
            unfolding r
            apply simp
            apply runs_to_vcg
            subgoal using sG G by (simp add: word_sless_alt)
            subgoal using sG by (simp add: word_sle_eq)
            subgoal using sL G L by (simp add: INT_MAX_def)
            subgoal using sL G L by (simp add: INT_MAX_def)
            apply (rule runs_to_weaken[OF hb_loop_correct0[where ks = ks and G = G and L = L and N = N]])
            subgoal
              unfolding bsetup_def
              apply (intro conjI)
              subgoal using hks_tables(1)[OF G(1,3) kr L(1)] L G unfolding ks_def y_def by simp
              subgoal using G by simp
              subgoal using lks Nl yb unfolding N_def length_syms by simp
              subgoal using f2 by simp
              subgoal using f2 by simp
              subgoal using hn by simp
              subgoal using Nl unfolding N_def length_syms by simp
              subgoal using hc2 cb yb G c288 by (auto simp: aview_index)
              subgoal using hc2 cntks by (auto simp: aview_index)
              subgoal using symb hs2 by simp
              subgoal by simp
              subgoal using few' .
              subgoal using lks Npos by simp
              subgoal using hk0 L by simp
              subgoal using hk0 L by simp
              subgoal using L by simp
              subgoal using Gm by blast
              subgoal using hks_tables(2)[OF G(1,3) kr L(1)] L G unfolding ks_def y_def by simp
              subgoal using bud f2 us by simp
              subgoal using f2 vr by simp
              done
            subgoal using f2 hk0 by simp
            subgoal
              unfolding binv_def brel0_def pfr_def
              using f2 x0 us pv' hs2 ht0 by (simp add: pool_valid_def)
            subgoal premises w for r t
              using w
              apply (elim conjE)
              subgoal premises w2
              proof -
                note fr = binv_frame[OF w2(2)]
                have M0: "0 < length ks"
                  using w2(3) unfolding bsetup_def by blast
                have hg: "hb_g_'' t = of_nat G"
                  using bframe_sel(2)[OF fr] f2 by simp
                have hbt: "hbe t = hbe s"
                proof -
                  have "hbe t = hbe t2"
                    using hbe_bframe[OF fr] by (simp add: hbe_def)
                  then show ?thesis
                    using f2 by simp
                qed
                have hmt: "hb_r_'' t = hb_r_'' s \<and> (\<forall>p. p \<noteq> hb_r_'' s \<longrightarrow> heap_w32 t p = heap_w32 s p)"
                  using bframe_sel(13)[OF fr] bframe_w32_frame[OF fr] f2 by auto
                have yz: "yv (count_list ls) j0 G - sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) \<noteq> 0 \<longleftrightarrow> y \<noteq> 0"
                  using y' by simp
                have g1: "hb_g_'' t = 1 \<longleftrightarrow> G = 1"
                proof -
                  have "unat (of_nat G :: 32 signed word) = G"
                    using G by (simp add: unat_of_nat_eq)
                  then show ?thesis
                    unfolding hg by auto
                qed
                have ex: "\<exists>s0. bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 \<and>
                    (\<exists>TBL pth. Ex (brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks))) \<and>
                    (\<forall>m<N. aview (hb_v_'' s0) m = syms ls G ! m) \<and> hb_s_'' s0 = hb_s_'' s \<and>
                    hb_d_'' s0 = hb_d_'' s \<and> hb_e_'' s0 = hb_e_'' s \<and> hb_n_'' s0 = of_nat N \<and>
                    pool_of s0 = pool_of s \<and> huft_used_'' s0 = huft_used_'' s"
                  by (rule exw[where Vf = "\<lambda>s0 m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)", OF w2(2) w2(3) M0])
                    (use hv hn pt2 f2 hs2 in \<open>simp add: pool_of_hbupd\<close>)
                show ?thesis
                  apply (simp only: w2(1))
                  apply simp
                  apply runs_to_vcg
                  using ex yz g1 hbt hmt by auto
              qed
              done
            done
        qed
        done
    qed
    done
qed

lemma hb_init_correct:
  "hb_init n sa d e tp \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
     t = s\<lparr>hb_n_'' := n, hb_s_'' := sa, hb_d_'' := d, hb_e_'' := e, hb_r_'' := tp, hb_t_'' := 0\<rparr>\<rbrace>"
  unfolding hb_init_def by runs_to_vcg

lemma hb_rest_correct:
  fixes s :: lifted_globals and ls :: "nat list" and b n sa :: "32 word" and d e :: "16 word ptr"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and l15: "\<forall>x \<in> set ls. x \<le> 15"
    and m: "slv s m = of_nat m0" "1 \<le> m0" "m0 \<le> 9"
    and vt: "IS_VALID(32 word) s tp" and vm: "IS_VALID(32 word) s (mptr m)" and tm: "tp \<noteq> mptr m"
    and hr: "hb_r_'' s = tp"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) s (e +\<^sub>p int k) \<and> IS_VALID(16 word) s (d +\<^sub>p int k)"
    and hs: "hb_s_'' s = sa" "hb_d_'' s = d" "hb_e_'' s = e" "hb_t_'' s = 0"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
  defines "G \<equiv> fold max ls 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0"
  defines "L \<equiv> min (max m0 j0) G"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  defines "ks \<equiv> hks ls G y" and "N \<equiv> length (syms ls G)"
  assumes kr: "kraft G ls \<le> 2 ^ G"
    and few: "(kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L"
    and bud3: "used + 3 \<le> 0x3FFFF" and bud: "used + tb (length ks) G L \<le> 0x3FFFF"
  shows "do { hb_count b n; condition (\<lambda>s. hb_c_'' s.[0] = n) (hb_zero tp m) (do { (j, i) \<leftarrow> hb_lens m; hb_main b n j i }) } \<bullet> s \<lbrace>\<lambda>r t.
    hb_r_'' t = tp \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    ((G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s) \<or>
    (0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>s0 TBL pth used'. bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 \<and>
        brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used' \<and>
        (\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m) \<and> hb_s_'' s0 = sa \<and> hb_d_'' s0 = d \<and> hb_e_'' s0 = e \<and>
        hb_n_'' s0 = of_nat N \<and> pool_of s0 = pool_of s \<and> huft_used_'' s0 = huft_used_'' s)))\<rbrace>"
proof -
  have l16: "\<forall>x \<in> set ls. x \<le> 16"
    using l15 by auto
  have lsl: "length ls = unat n"
    using ls by simp
  have Gge: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  have cs: "hb_s_'' t = sa" "hb_d_'' t = d" "hb_e_'' t = e" "hb_t_'' t = 0" "IS_VALID(16 word) t = IS_VALID(16 word) s"
    if "ce t = ce s" for t
  proof -
    have "hb_s_'' (ce t) = hb_s_'' (ce s)" "hb_d_'' (ce t) = hb_d_'' (ce s)" "hb_e_'' (ce t) = hb_e_'' (ce s)"
      "hb_t_'' (ce t) = hb_t_'' (ce s)" "IS_VALID(16 word) (ce t) = IS_VALID(16 word) (ce s)"
      using that by simp_all
    then show "hb_s_'' t = sa" "hb_d_'' t = d" "hb_e_'' t = e" "hb_t_'' t = 0" "IS_VALID(16 word) t = IS_VALID(16 word) s"
      using hs by (simp_all add: ce_def)
  qed
  show ?thesis
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF hb_count_correct[OF ls n(1,2) l16]])
    apply clarsimp
    subgoal premises p for t1
    proof -
      have c: "\<forall>k < 17. aview (hb_c_'' t1) k = count_list ls k" and ce1: "ce t1 = ce s"
        using p by blast+
      have h0: "unat (hb_c_'' t1.[0]) = count_list ls 0"
        using c by (simp add: aview_def)
      have cz: "hb_c_'' t1.[0] = n \<longleftrightarrow> count_list ls 0 = length ls"
        using h0 lsl by (metis word_unat.Rep_inject)
      have allz: "count_list ls 0 = length ls \<longleftrightarrow> G = 0"
      proof
        assume a: "count_list ls 0 = length ls"
        have "\<forall>x \<in> set ls. x = 0"
        proof (rule ccontr)
          assume "\<not> (\<forall>x \<in> set ls. x = 0)"
          then obtain x where "x \<in> set ls" "x \<noteq> 0"
            by blast
          then have "count_list ls 0 < length ls"
            by (induction ls) (auto simp: le_imp_less_Suc count_le_length)
          then show False
            using a by simp
        qed
        then show "G = 0"
          using fold_max_in[of ls 0] unfolding G_def by auto
      next
        assume "G = 0"
        then have "\<forall>x \<in> set ls. x = 0"
          using Gge by auto
        then show "count_list ls 0 = length ls"
          by (induction ls) auto
      qed
      have used1: "unat (huft_used_'' t1) = used" and pv1: "pool_valid t1" and m1: "slv t1 m = of_nat m0"
        using ce_sel[OF ce1] us pv m by simp_all
      have vt1: "IS_VALID(32 word) t1 tp" and vm1: "IS_VALID(32 word) t1 (mptr m)" and hr1: "hb_r_'' t1 = tp"
      proof -
        have "IS_VALID(32 word) (ce t1) = IS_VALID(32 word) (ce s)" "hb_r_'' (ce t1) = hb_r_'' (ce s)"
          using ce1 by simp_all
        then show "IS_VALID(32 word) t1 tp" "IS_VALID(32 word) t1 (mptr m)" "hb_r_'' t1 = tp"
          using vt vm hr by (simp_all add: ce_def)
      qed
      have hzr: "hb_r_'' t = tp" if "zframe t = zframe t1" for t
      proof -
        have "hb_r_'' (zframe t) = hb_r_'' (zframe t1)"
          using that by simp
        then show ?thesis
          using hr1 by (simp add: zframe_def)
      qed
      have hbe1: "hbe t1 = hbe s"
      proof -
        have "hbe (ce t1) = hbe (ce s)"
          using ce1 by simp
        then show ?thesis
          by (simp add: hbe_def ce_def)
      qed
      have hz: "hbe t = hbe s" if "zframe t = zframe t1" for t
      proof -
        have "hbe (zframe t) = hbe (zframe t1)"
          using that by simp
        then have "hbe t = hbe t1"
          by (simp add: hbe_def zframe_def)
        then show ?thesis
          using hbe1 by simp
      qed
      show ?thesis
        apply runs_to_vcg
        subgoal premises z
          apply (rule runs_to_weaken[OF hb_zero_correct[OF used1 us(2) pv1 vt1 vm1 tm]])
          subgoal premises w for r t
          proof (cases "r = Result 3")
            case True
            then show ?thesis
              using w bud3 by simp
          next
            case False
            then have w': "r = Result 0" "used + 3 \<le> 0x3FFFF" "slv t m = 1" "unat (huft_used_'' t) = used + 3"
              "unat (heap_w32 t tp) = used + 2" "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 t1 p"
              "\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)"
              "\<forall>x. x \<le> used \<longrightarrow> pool_of t x = pool_of t1 x" "pool_valid t" "zframe t = zframe t1"
              using w by blast+
            have G0: "G = 0"
              using z cz allz by simp
            have fr: "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p"
              using w'(6) ce_sel(2)[OF ce1] by simp
            have po: "\<forall>x \<le> used. pool_of t x = pool_of s x"
              using w'(8) ce_sel(4)[OF ce1] by simp
            show ?thesis
              apply (intro conjI[OF hzr[OF w'(10)] conjI[OF fr disjI1]])
              using w'(1-5,7,9) G0 po hz[OF w'(10)] by simp
          qed
          done
        subgoal premises nz
        proof -
          have G0: "0 < G"
            using nz cz allz by simp
          have Gin: "G \<in> set ls"
            using fold_max_in[of ls 0] G0 unfolding G_def by auto
          have G15: "G \<le> 15"
            using Gin l15 by auto
          have cG: "count_list ls G \<noteq> 0"
            using Gin count_list_0_iff[of ls G] by simp
          have ex: "\<exists>k. 1 \<le> k \<and> k \<le> 16 \<and> count_list ls k \<noteq> 0"
            using G0 G15 cG by (intro exI[of _ G]) simp
          have gG: "(GREATEST k. k \<le> 16 \<and> 1 \<le> k \<and> count_list ls k \<noteq> 0) = G"
          proof (rule Greatest_equality)
            show "G \<le> 16 \<and> 1 \<le> G \<and> count_list ls G \<noteq> 0"
              using G0 G15 cG by simp
            fix k assume "k \<le> 16 \<and> 1 \<le> k \<and> count_list ls k \<noteq> 0"
            then have "k \<in> set ls"
              using count_list_0_iff[of ls k] by simp
            then show "k \<le> G"
              using Gge by blast
          qed
          have PG: "1 \<le> G \<and> count_list ls G \<noteq> 0"
            using G0 cG by simp
          have j0a: "1 \<le> j0 \<and> count_list ls j0 \<noteq> 0"
            unfolding j0_def by (rule LeastI[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0", OF PG])
          have j0b: "j0 \<le> G"
            unfolding j0_def by (rule Least_le[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0", OF PG])
          have j0f: "1 \<le> j0" "j0 \<le> G" "count_list ls j0 \<noteq> 0"
            using j0a j0b by simp_all
          have j0z: "count_list ls t = 0" if "1 \<le> t" "t < j0" for t
          proof (rule ccontr)
            assume "count_list ls t \<noteq> 0"
            then have "j0 \<le> t"
              unfolding j0_def using that(1) by (intro Least_le) simp
            then show False
              using that(2) by simp
          qed
          have Lf: "1 \<le> L" "L \<le> G" "j0 \<le> L" "L \<le> j0 + 8"
            using j0f m(2,3) G0 unfolding L_def by (simp_all add: min_def max_def)
          show ?thesis
            apply (rule runs_to_weaken[OF hb_lens_correct[OF c ex m1 m(2,3) vm1]])
            apply (simp only: gG flip: j0_def L_def)
            subgoal premises q for r t3
            proof -
              have r: "r = Result (of_nat j0, of_nat G)" and f3: "hb_k_'' t3 = of_nat j0" "hb_g_'' t3 = of_nat G"
                "slv t3 m = of_nat L" "hb_l_'' t3 = of_nat L" and le3: "lens_erase t3 = lens_erase t1"
                and hf3: "\<forall>p. p \<noteq> mptr m \<longrightarrow> heap_w32 t3 p = heap_w32 t1 p"
                using q by simp_all
              have e3a: "ll_'' t3 = ll_'' t1" "hb_c_'' t3 = hb_c_'' t1" "huft_used_'' t3 = huft_used_'' t1"
                "pool_valid t3 = pool_valid t1"
                "hb_s_'' t3 = hb_s_'' t1" "hb_d_'' t3 = hb_d_'' t1" "hb_e_'' t3 = hb_e_'' t1" "hb_t_'' t3 = hb_t_'' t1"
                "IS_VALID(16 word) t3 = IS_VALID(16 word) t1"
                "hb_r_'' t3 = hb_r_'' t1" "IS_VALID(32 word) t3 = IS_VALID(32 word) t1"
                using arg_cong[OF le3, of ll_''] arg_cong[OF le3, of hb_c_''] arg_cong[OF le3, of huft_used_'']
                  arg_cong[OF le3, of pool_valid]
                  arg_cong[OF le3, of hb_s_''] arg_cong[OF le3, of hb_d_''] arg_cong[OF le3, of hb_e_'']
                  arg_cong[OF le3, of hb_t_''] arg_cong[OF le3, of "\<lambda>y. IS_VALID(16 word) y"]
                  arg_cong[OF le3, of hb_r_''] arg_cong[OF le3, of "\<lambda>y. IS_VALID(32 word) y"]
                by (simp_all add: lens_erase_def pool_valid_def)
              have e3p: "pool_of t3 = pool_of t1"
                using arg_cong[OF le3, of pool_of] by (simp add: lens_erase_def pool_of_hbupd)
              have e3h: "hbe t3 = hbe t1"
              proof -
                have "hbe (lens_erase t3) = hbe (lens_erase t1)"
                  using le3 by simp
                then show ?thesis
                  by (simp add: hbe_def lens_erase_def)
              qed
              note e3 = e3a e3p e3h
              have hr3: "hb_r_'' t3 = tp"
                using e3a(10) hr1 by simp
              have vr3: "IS_VALID(32 word) t3 (hb_r_'' t3)"
                using e3a(11) hr3 vt1 by simp
              have ls3: "ls = map (\<lambda>i. aview (ll_'' t3) (unat b + i)) [0..<unat n]"
                using ls ce_sel(1)[OF ce1] e3 by simp
              have c3: "\<forall>k < 17. aview (hb_c_'' t3) k = count_list ls k"
                using c e3 by simp
              have st3: "hb_l_'' t3 = of_nat L" "hb_g_'' t3 = of_nat G" "hb_k_'' t3 = of_nat j0"
                using f3 by simp_all
              have us3: "unat (huft_used_'' t3) = used"
                using used1 e3 by simp
              have pv3: "pool_valid t3"
                using pv1 e3 by simp
              have hbe3: "hbe t3 = hbe s"
                using hbe1 e3 by simp
              have pt3: "pool_of t3 = pool_of s"
                using ce_sel(4)[OF ce1] e3 by (simp add: pool_of_hbupd)
              have ut3: "huft_used_'' t3 = huft_used_'' s"
                using ce_sel(3)[OF ce1] e3 by simp
              have sy3: "\<forall>k. unat (hb_s_'' t3) + k < unat n \<longrightarrow>
                  IS_VALID(16 word) t3 (hb_e_'' t3 +\<^sub>p int k) \<and> IS_VALID(16 word) t3 (hb_d_'' t3 +\<^sub>p int k)"
                using sy cs[OF ce1] e3 by simp
              have ht3: "hb_t_'' t3 = 0"
                using cs[OF ce1] e3 by simp
              have G1: "1 \<le> G"
                using G0 by simp
              note slv = hb_main_correct[OF ls3 n c3 G1 G15 Gge Gin
                  j0f j0z Lf st3 kr _ sy3 ht3 us3 us(2) pv3 vr3]
              show ?thesis
                unfolding r
                apply simp
                apply (rule runs_to_weaken[OF slv])
                subgoal by assumption
                subgoal by assumption
                subgoal using few unfolding N_def .
                subgoal using hbe3 G0 pt3 ut3 bud f3 cs[OF ce1] e3 unfolding y_def ks_def N_def by auto
                subgoal premises p for r t
                proof -
                  obtain s0 TBL pth used' where
                    P: "r = Result 0 \<or> r = Result 1" "(r = Result 1) = (y \<noteq> 0 \<and> G \<noteq> 1)" "hbe t = hbe t3"
                      "hb_r_'' t = hb_r_'' t3" "\<forall>p. p \<noteq> hb_r_'' t3 \<longrightarrow> heap_w32 t p = heap_w32 t3 p"
                    and Q: "bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0"
                      "brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used'"
                      "\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m" "hb_s_'' s0 = hb_s_'' t3" "hb_d_'' s0 = hb_d_'' t3"
                      "hb_e_'' s0 = hb_e_'' t3" "hb_n_'' s0 = of_nat N" "pool_of s0 = pool_of t3"
                      "huft_used_'' s0 = huft_used_'' t3"
                    using p unfolding y_def ks_def N_def by blast
                  have hrt: "hb_r_'' t = tp"
                    using P(4) hr3 by simp
                  have hmL: "slv t m = of_nat L"
                    using P(5) f3(3) hr3 tm by simp
                  have frt: "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p"
                    using P(5) hr3 hf3 ce_sel(2)[OF ce1] by simp
                  show ?thesis
                    apply (intro conjI[OF hrt conjI[OF frt disjI2]])
                    apply (intro conjI exI[where x = s0] exI[where x = TBL] exI[where x = pth] exI[where x = used'])
                    apply (rule G0)
                    apply (rule P(1))
                    subgoal using P(2) by simp
                    subgoal using P(3) hbe3 by simp
                    subgoal using hmL by simp
                    apply (rule Q(1))
                    apply (rule Q(2))
                    apply (rule Q(3))
                    subgoal using Q(4) cs(1)[OF ce1] e3a(5) by simp
                    subgoal using Q(5) cs(2)[OF ce1] e3a(6) by simp
                    subgoal using Q(6) cs(3)[OF ce1] e3a(7) by simp
                    subgoal using Q(7) by simp
                    subgoal using Q(8) pt3 by simp
                    subgoal using Q(9) ut3 by simp
                    done
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed


theorem huft_build'_correct:
  fixes s :: lifted_globals and ls :: "nat list" and b n sa :: "32 word" and d e :: "16 word ptr"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and l15: "\<forall>x \<in> set ls. x \<le> 15"
    and m: "slv s m = of_nat m0" "1 \<le> m0" "m0 \<le> 9"
    and vt: "IS_VALID(32 word) s tp" and vm: "IS_VALID(32 word) s (mptr m)" and tm: "tp \<noteq> mptr m"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) s (e +\<^sub>p int k) \<and> IS_VALID(16 word) s (d +\<^sub>p int k)"
    and us: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF" and pv: "pool_valid s"
  defines "G \<equiv> fold max ls 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0"
  defines "L \<equiv> min (max m0 j0) G"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  defines "ks \<equiv> hks ls G y" and "N \<equiv> length (syms ls G)"
  assumes kr: "kraft G ls \<le> 2 ^ G"
    and few: "(kraft G ls = 2 ^ G \<and> N < 2 ^ Suc L) \<or> G \<le> 2 * L"
    and bud3: "used + 3 \<le> 0x3FFFF" and bud: "used + tb (length ks) G L \<le> 0x3FFFF"
  shows "huft_build' b n sa d e tp m \<bullet> s \<lbrace>\<lambda>r t.
    hb_r_'' t = tp \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    ((G = 0 \<and> r = Result 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
       (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
       (\<forall>x \<le> used. pool_of t x = pool_of s x) \<and> hbe t = hbe s) \<or>
    (0 < G \<and> (r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> y \<noteq> 0 \<and> G \<noteq> 1) \<and> hbe t = hbe s \<and>
     slv t m = of_nat L \<and>
     (\<exists>s0 TBL pth used'. bsetup ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 \<and>
        brel ks G L (\<lambda>m. hval (s0\<lparr>hb_p_'' := of_nat (min m N)\<rparr>)) N s0 t TBL pth (length ks) used' \<and>
        (\<forall>m < N. aview (hb_v_'' s0) m = syms ls G ! m) \<and> hb_s_'' s0 = sa \<and> hb_d_'' s0 = d \<and> hb_e_'' s0 = e \<and>
        hb_n_'' s0 = of_nat N \<and> pool_of s0 = pool_of s \<and> huft_used_'' s0 = huft_used_'' s)))\<rbrace>"
proof -
  let ?s1 = "s\<lparr>hb_n_'' := n, hb_s_'' := sa, hb_d_'' := d, hb_e_'' := e, hb_r_'' := tp, hb_t_'' := 0\<rparr>"
  have ls1: "ls = map (\<lambda>i. aview (ll_'' ?s1) (unat b + i)) [0..<unat n]"
    using ls by simp
  have m1: "slv ?s1 m = of_nat m0"
    using m by simp
  have v1: "IS_VALID(32 word) ?s1 tp" "IS_VALID(32 word) ?s1 (mptr m)" "hb_r_'' ?s1 = tp"
    using vt vm by simp_all
  have sy1: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) ?s1 (e +\<^sub>p int k) \<and> IS_VALID(16 word) ?s1 (d +\<^sub>p int k)"
    using sy by simp
  have us1: "unat (huft_used_'' ?s1) = used"
    using us by simp
  have pv1: "pool_valid ?s1"
    using pv by (simp add: pool_valid_def)
  have hs1: "hb_s_'' ?s1 = sa" "hb_d_'' ?s1 = d" "hb_e_'' ?s1 = e" "hb_t_'' ?s1 = 0"
    by simp_all
  have e1: "hbe ?s1 = hbe s" "pool_of ?s1 = pool_of s" "huft_used_'' ?s1 = huft_used_'' s"
    by (simp_all add: hbe_def pool_of_hbupd)
  note rc = hb_rest_correct[OF ls1 n l15 m1 m(2,3) v1(1,2) tm v1(3) sy1 hs1 us1 us(2) pv1]
  show ?thesis
    unfolding huft_build_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF hb_init_correct])
    apply clarsimp
    apply (rule runs_to_weaken[OF rc])
    subgoal using kr unfolding G_def .
    subgoal using few unfolding G_def j0_def L_def N_def .
    subgoal by (rule bud3)
    subgoal using bud unfolding G_def j0_def L_def y_def ks_def .
    apply (simp only: e1)
    apply (unfold G_def j0_def L_def y_def ks_def N_def)
    apply (elim conjE)
    apply (rule conjI, simp, rule conjI, simp)
    apply (erule disjE)
     apply (rule disjI1)
     apply (simp add: algebra_simps)
    apply (rule disjI2)
    apply (elim conjE exE)
    apply (intro conjI)
         apply (assumption | simp add: not_le)+
    apply blast
    done
qed

end

end
