theory Unzip_Huft_Sort
  imports Unzip_Huft_Decode Huft_Sort
begin

section \<open>\<open>huft_sort\<close>: the symbols in canonical order\<close>

subsection \<open>Arrays as functions\<close>

definition aview :: "32 word['n::finite] \<Rightarrow> nat \<Rightarrow> nat" where
  "aview a k = (if k < CARD('n) then unat (a.[k]) else 0)"

lemma aview_update:
  "i < CARD('n::finite) \<Longrightarrow> aview (Arrays.update (a :: 32 word['n]) i w) = (aview a)(i := unat w)"
  by (auto simp: aview_def fun_eq_iff)

lemma aview_fupdate_inc:
  assumes "i < CARD('n::finite)" "aview (a :: 32 word['n]) i < 2 ^ 32 - 1"
  shows "aview (fupdate i (\<lambda>v. v + 1) a) = (aview a)(i := aview a i + 1)"
proof -
  have "unat (a.[i] + 1) = unat (a.[i]) + 1"
    using assms by (simp add: aview_def unatSuc2 unat_add_lem[THEN iffD1])
  then show ?thesis
    using assms by (auto simp: aview_def fun_eq_iff fupdate_def)
qed

lemma aview_index: "k < CARD('n::finite) \<Longrightarrow> unat ((a :: 32 word['n]).[k]) = aview a k"
  by (simp add: aview_def)

subsection \<open>Placing the symbols\<close>

definition start :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "start ls k = (\<Sum>j\<in>{1..<k}. count_list ls j)"

lemma start_Suc: "1 \<le> k \<Longrightarrow> start ls (Suc k) = start ls k + count_list ls k"
  by (simp add: start_def)

lemma start_le: "1 \<le> k \<Longrightarrow> k < k' \<Longrightarrow> start ls k + count_list ls k \<le> start ls k'"
proof (induction k')
  case (Suc k')
  then show ?case
    by (cases "k = k'") (auto simp: start_Suc[of k'] start_Suc[of k] dest: less_SucE)
qed simp

lemma length_syms: "length (syms ls g) = start ls (Suc g)"
  unfolding syms_def start_def by (rule length_concat_filt)

lemma syms_nth:
  assumes "1 \<le> k" "k \<le> g" "r < count_list ls k"
  shows "syms ls g ! (start ls k + r) = filt ls k ! r"
proof -
  have "length (concat (map (filt ls) [1..<k])) = start ls k"
    by (simp add: start_def length_concat_filt)
  then show ?thesis
    using syms_split[OF assms(1,2), of ls] assms(3) by (simp add: nth_append length_filt)
qed

lemma syms_cover:
  "m < start ls (Suc g) \<Longrightarrow> \<exists>k. 1 \<le> k \<and> k \<le> g \<and> start ls k \<le> m \<and> m < start ls k + count_list ls k"
proof (induction g)
  case 0
  then show ?case by (simp add: start_def)
next
  case (Suc g)
  show ?case
  proof (cases "m < start ls (Suc g)")
    case True
    then show ?thesis
      using Suc.IH by (meson le_SucI)
  next
    case False
    then show ?thesis
      using Suc.prems start_Suc[of "Suc g" ls] by (intro exI[of _ "Suc g"]) simp
  qed
qed

lemma count_take_Suc:
  "i < length ls \<Longrightarrow> count_list (take (Suc i) ls) k = count_list (take i ls) k + (if ls ! i = k then 1 else 0)"
  by (simp add: take_Suc_conv_app_nth)

lemma count_take_filter:
  "i \<le> length ls \<Longrightarrow> count_list (take i ls) k = length (filter (\<lambda>s. ls ! s = k) [0..<i])"
proof -
  assume i: "i \<le> length ls"
  have "count_list (take i ls) k = length (filter (\<lambda>j. take i ls ! j = k) [0..<length (take i ls)])"
    by (rule length_filter_nth_eq_count[symmetric])
  also have "\<dots> = length (filter (\<lambda>s. ls ! s = k) [0..<i])"
    using i by (intro arg_cong[where f = length] filter_cong) (simp_all add: min_def)
  finally show ?thesis .
qed

definition pinv :: "nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "pinv ls g i X V \<longleftrightarrow> (\<forall>k. 1 \<le> k \<and> k \<le> g \<longrightarrow> X k = start ls k + count_list (take i ls) k \<and>
     (\<forall>r < count_list (take i ls) k. V (start ls k + r) = filter (\<lambda>s. ls ! s = k) [0..<i] ! r))"

lemma pinv_0: "(\<And>k. 1 \<le> k \<Longrightarrow> k \<le> g \<Longrightarrow> X k = start ls k) \<Longrightarrow> pinv ls g 0 X V"
  by (simp add: pinv_def)

lemma count_take_less:
  assumes "i < length ls"
  shows "count_list (take i ls) (ls ! i) < count_list ls (ls ! i)"
proof -
  have "count_list (take (Suc i) ls) (ls ! i) \<le> count_list ls (ls ! i)"
    by (metis append_take_drop_id count_list_append le_add1)
  then show ?thesis
    using count_take_Suc[OF assms, of "ls ! i"] by simp
qed

lemma pinv_step:
  assumes inv: "pinv ls g i X V" and i: "i < length ls" and k0: "1 \<le> ls ! i" "ls ! i \<le> g"
  shows "pinv ls g (Suc i) (X(ls ! i := X (ls ! i) + 1)) (V(X (ls ! i) := i))"
  unfolding pinv_def
proof (intro allI impI, rule conjI)
  fix k assume k: "1 \<le> k \<and> k \<le> g"
  let ?k0 = "ls ! i"
  have old: "X k = start ls k + count_list (take i ls) k"
    "\<And>r. r < count_list (take i ls) k \<Longrightarrow> V (start ls k + r) = filter (\<lambda>s. ls ! s = k) [0..<i] ! r"
    using inv k by (simp_all add: pinv_def)
  have X0: "X ?k0 = start ls ?k0 + count_list (take i ls) ?k0"
    using inv k0 by (simp add: pinv_def)
  have ct: "count_list (take (Suc i) ls) k = count_list (take i ls) k + (if ?k0 = k then 1 else 0)"
    by (rule count_take_Suc[OF i])
  have fl: "filter (\<lambda>s. ls ! s = k) [0..<Suc i] = filter (\<lambda>s. ls ! s = k) [0..<i] @ (if ?k0 = k then [i] else [])"
    by simp
  have lenf: "length (filter (\<lambda>s. ls ! s = k) [0..<i]) = count_list (take i ls) k"
    using count_take_filter[of i ls k] i by simp
  show "(X(?k0 := X ?k0 + 1)) k = start ls k + count_list (take (Suc i) ls) k"
    using old(1) ct by auto
  show "\<forall>r < count_list (take (Suc i) ls) k.
      (V(X ?k0 := i)) (start ls k + r) = filter (\<lambda>s. ls ! s = k) [0..<Suc i] ! r"
  proof (intro allI impI)
    fix r assume r: "r < count_list (take (Suc i) ls) k"
    show "(V(X ?k0 := i)) (start ls k + r) = filter (\<lambda>s. ls ! s = k) [0..<Suc i] ! r"
    proof (cases "?k0 = k \<and> r = count_list (take i ls) k")
      case True
      then show ?thesis
        using X0 lenf by (simp add: nth_append)
    next
      case False
      have rl: "r < count_list (take i ls) k"
        using r ct False by (cases "?k0 = k") auto
      have ne: "start ls k + r \<noteq> X ?k0"
      proof (cases "?k0 = k")
        case True
        then show ?thesis
          using X0 False by simp
      next
        case ne: False
        have lt: "count_list (take i ls) ?k0 < count_list ls ?k0"
          by (rule count_take_less[OF i])
        have rk: "r < count_list ls k"
          using rl by (metis append_take_drop_id count_list_append less_le_trans le_add1)
        show ?thesis
        proof (cases "k < ?k0")
          case True
          then show ?thesis
            using start_le[of k ?k0 ls] k rk X0 by simp
        next
          case False
          then have "?k0 < k"
            using ne by simp
          then show ?thesis
            using start_le[of ?k0 k ls] k0 lt X0 by simp
        qed
      qed
      then show ?thesis
        using old(2)[OF rl] rl lenf by (simp add: nth_append)
    qed
  qed
qed

lemma pinv_step0:
  "pinv ls g i X V \<Longrightarrow> i < length ls \<Longrightarrow> ls ! i = 0 \<Longrightarrow> pinv ls g (Suc i) X V"
  unfolding pinv_def by (auto simp: count_take_Suc nth_append)

lemma pinv_final:
  assumes inv: "pinv ls g (length ls) X V"
  shows "\<forall>m < length (syms ls g). V m = syms ls g ! m" "1 \<le> g \<Longrightarrow> X g = length (syms ls g)"
proof -
  show "\<forall>m < length (syms ls g). V m = syms ls g ! m"
  proof (intro allI impI)
    fix m assume "m < length (syms ls g)"
    then obtain k where k: "1 \<le> k" "k \<le> g" "start ls k \<le> m" "m < start ls k + count_list ls k"
      using syms_cover length_syms by metis
    define r where "r = m - start ls k"
    have r: "r < count_list ls k" "m = start ls k + r"
      using k by (simp_all add: r_def)
    have "V (start ls k + r) = filter (\<lambda>s. ls ! s = k) [0..<length ls] ! r"
      using inv k r by (simp add: pinv_def)
    then show "V m = syms ls g ! m"
      using syms_nth[OF k(1,2) r(1)] r by (simp add: filt_def)
  qed
  show "1 \<le> g \<Longrightarrow> X g = length (syms ls g)"
    using inv by (simp add: pinv_def length_syms start_Suc)
qed

lemma start_cnt_le:
  assumes "1 \<le> k" "k \<le> g"
  shows "start ls k + count_list ls k \<le> start ls (Suc g)"
proof (cases "k = g")
  case True
  then show ?thesis
    using assms start_Suc by simp
next
  case False
  then show ?thesis
    using start_le[of k "Suc g" ls] assms by simp
qed

lemma start_mono: "k \<le> k' \<Longrightarrow> start ls k \<le> start ls k'"
  unfolding start_def by (rule sum_mono2) auto

subsection \<open>The C function\<close>

context gzip_core_global_addresses
begin

definition hx_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "hx_erase t = t\<lparr>hb_x_'' := ARRAY _. 0, hb_v_'' := ARRAY _. 0\<rparr>"

lemma hx_erase_upd [simp]:
  "hx_erase (hb_x_''_update f t) = hx_erase t" "hx_erase (hb_v_''_update f' t) = hx_erase t"
  by (simp_all add: hx_erase_def)

lemma hx_erase_sel:
  assumes "hx_erase t = hx_erase s"
  shows "ll_'' t = ll_'' s" "hb_c_'' t = hb_c_'' s"
proof -
  have "ll_'' (hx_erase t) = ll_'' (hx_erase s)" "hb_c_'' (hx_erase t) = hb_c_'' (hx_erase s)"
    using assms by simp_all
  then show "ll_'' t = ll_'' s" "hb_c_'' t = hb_c_'' s"
    by (simp_all add: hx_erase_def)
qed

text \<open>One placement step of \<open>huft_sort\<close> on the arrays.\<close>

lemma place_arrays:
  assumes inv: "pinv ls g i (aview X) (aview (V :: 32 word[288]))" and i: "i < length ls"
    and k0: "1 \<le> ls ! i" "ls ! i \<le> g" and g: "g \<le> 16" and N: "start ls (Suc g) \<le> 288"
    and j: "unat (jw :: 32 word) = ls ! i" and ll: "length ls \<le> 316"
  shows "unat ((X :: 32 word[17]).[unat jw]) < 288" "unat jw < 17"
    "pinv ls g (Suc i) (aview (fupdate (unat jw) (\<lambda>v. v + 1) X))
       (aview (Arrays.update V (unat (X.[unat jw])) (of_nat i)))"
proof -
  let ?k0 = "ls ! i"
  have X0: "aview X ?k0 = start ls ?k0 + count_list (take i ls) ?k0"
    using inv k0 by (simp add: pinv_def)
  have "aview X ?k0 < start ls ?k0 + count_list ls ?k0"
    using X0 count_take_less[OF i] by simp
  also have "\<dots> \<le> 288"
    using start_cnt_le[OF k0, of ls] N by simp
  finally have x288: "aview X ?k0 < 288" .
  have k17: "?k0 < 17"
    using k0 g by simp
  show "unat jw < 17"
    using k17 j by simp
  show xl: "unat (X.[unat jw]) < 288"
    using x288 k17 j by (simp add: aview_def)
  have iv: "unat (of_nat i :: 32 word) = i"
    using i ll by (simp add: unat_of_nat_eq)
  have "pinv ls g (Suc i) ((aview X)(?k0 := aview X ?k0 + 1)) ((aview V)(aview X ?k0 := i))"
    by (rule pinv_step[OF inv i k0])
  moreover have "aview (fupdate (unat jw) (\<lambda>v. v + 1) X) = (aview X)(?k0 := aview X ?k0 + 1)"
    using aview_fupdate_inc[of "unat jw" X] k17 j x288 by simp
  moreover have "aview (Arrays.update V (unat (X.[unat jw])) (of_nat i)) = (aview V)(aview X ?k0 := i)"
    using aview_update[of "unat (X.[unat jw])" V] xl k17 j iv by (simp add: aview_def)
  ultimately show "pinv ls g (Suc i) (aview (fupdate (unat jw) (\<lambda>v. v + 1) X))
       (aview (Arrays.update V (unat (X.[unat jw])) (of_nat i)))"
    by simp
qed

theorem huft_sort'_correct:
  assumes n: "1 \<le> unat n" "unat b + unat n \<le> 316"
    and g: "1 \<le> unat g" "unat g \<le> 16"
    and ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and lsg: "\<forall>x\<in>set ls. x \<le> unat g"
    and cnt: "\<forall>k. 1 \<le> k \<longrightarrow> k < unat g \<longrightarrow> aview (hb_c_'' s) k = count_list ls k"
    and N: "start ls (Suc (unat g)) \<le> 288"
  shows "huft_sort' b n g \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> hx_erase t = hx_erase s \<and>
    (\<forall>m < length (syms ls (unat g)). aview (hb_v_'' t) m = syms ls (unat g) ! m) \<and>
    aview (hb_x_'' t) (unat g) = length (syms ls (unat g))\<rbrace>"
proof -
  let ?G = "unat g"
  have lsl: "length ls = unat n"
    using ls by simp
  have lsi: "ls ! i = aview (ll_'' s) (unat b + i)" if "i < unat n" for i
    using ls that by simp
  text \<open>The offsets loop \<open>while (--i) *xp++ = (j += *p++);\<close>, started with \<open>i = g - 1\<close>.\<close>
  define I1 where "I1 = (\<lambda>(i :: 32 word, j :: 32 word, p :: 32 word, xp :: 32 word) (t :: lifted_globals).
    hx_erase t = hx_erase s \<and> aview (hb_x_'' t) 1 = 0 \<and>
    (\<exists>tt. tt < ?G \<and> unat i = ?G - 1 - tt \<and> unat p = 1 + tt \<and> unat xp = 2 + tt \<and> unat j = start ls (1 + tt) \<and>
      (\<forall>k. 2 \<le> k \<and> k \<le> 1 + tt \<longrightarrow> aview (hb_x_'' t) k = start ls k)))"
  have ug: "unat (g - 1) = ?G - 1"
  proof -
    have "g \<noteq> 0"
      using g by (metis not_one_le_zero unat_0)
    then show ?thesis
      by (simp add: unat_minus_one)
  qed
  show ?thesis
    unfolding huft_sort'_def
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_res'[where I = I1 and R = "measure (\<lambda>((i, j, p, xp), t). unat i)"])
    subgoal by simp
    subgoal
      unfolding I1_def
      apply (simp only: prod.case)
      apply (intro conjI)
        apply (simp add: hx_erase_def)
       apply (simp add: aview_def)
      apply (rule exI[of _ 0])
      using g ug by (simp add: start_def)
       apply (simp_all only: split_paired_all prod.case)
    subgoal premises pe for i j p xp t
    proof -
      have pI: "I1 (i, j, p, xp) t" and i0: "\<not> i \<noteq> 0"
        using pe by simp_all
      obtain tt where tt: "tt < ?G" "unat i = ?G - 1 - tt"
        and xs: "\<forall>k. 2 \<le> k \<and> k \<le> 1 + tt \<longrightarrow> aview (hb_x_'' t) k = start ls k"
        using pI unfolding I1_def prod.case by blast
      have "tt = ?G - 1"
        using i0 tt by simp
      then have gt: "1 + tt = ?G"
        using g by simp
      have It: "hx_erase t = hx_erase s" "aview (hb_x_'' t) 1 = 0"
        "\<forall>k. 2 \<le> k \<and> k \<le> ?G \<longrightarrow> aview (hb_x_'' t) k = start ls k"
        using pI xs unfolding I1_def prod.case gt by blast+
      have llt: "ll_'' t = ll_'' s"
        using hx_erase_sel(1)[OF It(1)] .
      have p0: "pinv ls ?G 0 (aview (hb_x_'' t)) (aview (hb_v_'' t))"
      proof (rule pinv_0)
        fix k assume "1 \<le> k" "k \<le> ?G"
        then show "aview (hb_x_'' t) k = start ls k"
          using It by (cases "k = 1") (auto simp: start_def)
      qed
      have b316: "unat b < 316"
        using n by simp
      have j0: "unat (ll_'' t.[unat b]) = ls ! 0"
        using lsi[of 0] n llt b316 by (simp add: aview_index)
      have kg0: "ls ! 0 \<le> ?G"
        using lsg n lsl by (metis nth_mem le_less_trans less_le_trans zero_less_one)
      define I2 where "I2 = (\<lambda>(i :: 32 word, p :: 32 word) (u :: lifted_globals).
        hx_erase u = hx_erase s \<and> 1 \<le> unat i \<and> unat i \<le> unat n \<and> p = b + i \<and>
        pinv ls ?G (unat i) (aview (hb_x_'' u)) (aview (hb_v_'' u)))"
      show ?thesis
        using pe
        apply clarsimp
        apply runs_to_vcg
        subgoal using b316 by (simp add: word_less_nat_alt)
        subgoal
        proof -
          assume "ll_'' t.[unat b] \<noteq> 0"
          then have "1 \<le> ls ! 0"
            using j0 by (metis One_nat_def less_one not_less unat_eq_zero)
          then show ?thesis
            using place_arrays(1)[OF p0 _ _ kg0 g(2) N j0] n lsl by (simp add: word_less_nat_alt)
        qed
        subgoal
        proof -
          assume "ll_'' t.[unat b] \<noteq> 0"
          then have "1 \<le> ls ! 0"
            using j0 by (metis One_nat_def less_one not_less unat_eq_zero)
          then show ?thesis
            using place_arrays(2)[OF p0 _ _ kg0 g(2) N j0] n lsl by (simp add: word_less_nat_alt)
        qed
        subgoal
        proof -
          assume nz: "ll_'' t.[unat b] \<noteq> 0"
          then have k1: "1 \<le> ls ! 0"
            using j0 by (metis One_nat_def less_one not_less unat_eq_zero)
          have p1: "pinv ls ?G 1 (aview (fupdate (unat (ll_'' t.[unat b])) (\<lambda>v. v + 1) (hb_x_'' t)))
              (aview (Arrays.update (hb_v_'' t) (unat (hb_x_'' t.[unat (ll_'' t.[unat b])])) (of_nat 0)))"
            using place_arrays(3)[OF p0 _ k1 kg0 g(2) N j0] n lsl by simp
          show ?thesis
            apply (rule runs_to_whileLoop_res'[where I = I2 and R = "measure (\<lambda>((i, p), u). unat n - unat i)"])
            subgoal by simp
            subgoal unfolding I2_def using It p1 n by simp
            subgoal premises pr for v u
              using pr pinv_final[of ls ?G] lsl g by (cases v) (auto simp: I2_def word_less_nat_alt)
                subgoal premises bq for v u
                proof -
                  obtain iw pw where v: "v = (iw, pw)"
                    by (cases v) auto
                  have I: "hx_erase u = hx_erase s" "1 \<le> unat iw" "unat iw \<le> unat n" "pw = b + iw"
                    "pinv ls ?G (unat iw) (aview (hb_x_'' u)) (aview (hb_v_'' u))"
                    using bq(2) v by (simp_all add: I2_def)
                  have lt: "unat iw < unat n"
                    using bq(1) v by (simp add: word_less_nat_alt)
                  have llu: "ll_'' u = ll_'' s"
                    using hx_erase_sel(1)[OF I(1)] .
                  have up: "unat pw = unat b + unat iw"
                    using I(4) lt n by (simp add: unat_add_lem[THEN iffD1])
                  have jv: "unat (ll_'' u.[unat pw]) = ls ! unat iw"
                    using lsi[OF lt] llu up lt n by (simp add: aview_index)
                  have ui: "unat (iw + 1) = Suc (unat iw)"
                    using lt n by (simp add: unat_add_lem[THEN iffD1])
                  have pi: "pw + 1 = b + (iw + 1)"
                    using I(4) by simp
                  have G1: "pw < 0x13C"
                    using up lt n by (simp add: word_less_nat_alt)
                  have kg: "ls ! unat iw \<le> ?G"
                    using lsg lt lsl by simp
                  have Z: "I2 (iw + 1, pw + 1) u" if "ll_'' u.[unat pw] = 0"
                  proof -
                    have "ls ! unat iw = 0"
                      using jv that by simp
                    then have "pinv ls ?G (Suc (unat iw)) (aview (hb_x_'' u)) (aview (hb_v_'' u))"
                      using pinv_step0[OF I(5)] lt lsl by simp
                    then show ?thesis
                      unfolding I2_def using I ui pi lt by simp
                  qed
                  have k1: "1 \<le> ls ! unat iw" if "ll_'' u.[unat pw] \<noteq> 0"
                    using jv that by (metis One_nat_def less_one not_less unat_eq_zero)
                  have NZ1: "hb_x_'' u.[unat (ll_'' u.[unat pw])] < 0x120" if "ll_'' u.[unat pw] \<noteq> 0"
                    using place_arrays(1)[OF I(5) _ k1[OF that] kg g(2) N jv] lt lsl n by (simp add: word_less_nat_alt)
                  have NZ2: "ll_'' u.[unat pw] < 0x11" if "ll_'' u.[unat pw] \<noteq> 0"
                    using place_arrays(2)[OF I(5) _ k1[OF that] kg g(2) N jv] lt lsl n by (simp add: word_less_nat_alt)
                  have NZ3: "I2 (iw + 1, pw + 1) (hb_x_''_update (fupdate (unat (ll_'' u.[unat pw])) (\<lambda>v. v + 1))
                      (hb_v_''_update (\<lambda>a. Arrays.update a (unat (hb_x_'' u.[unat (ll_'' u.[unat pw])])) iw) u))"
                    if "ll_'' u.[unat pw] \<noteq> 0"
                  proof -
                    have "pinv ls ?G (Suc (unat iw))
                        (aview (fupdate (unat (ll_'' u.[unat pw])) (\<lambda>v. v + 1) (hb_x_'' u)))
                        (aview (Arrays.update (hb_v_'' u) (unat (hb_x_'' u.[unat (ll_'' u.[unat pw])])) (of_nat (unat iw))))"
                      using place_arrays(3)[OF I(5) _ k1[OF that] kg g(2) N jv] lt lsl n by simp
                    then show ?thesis
                      unfolding I2_def using I ui pi lt by simp
                  qed
                  have Ms: "unat n - unat (iw + 1) < unat n - unat iw"
                    using ui lt by simp
                  show ?thesis
                    unfolding v
                    apply (simp only: prod.case)
                    apply runs_to_vcg
                    using G1 Z NZ1 NZ2 NZ3 Ms by auto
                qed
            done
        qed
        subgoal
        proof -
          assume z: "ll_'' t.[unat b] = 0"
          then have "ls ! 0 = 0"
            using j0 by simp
          then have p1: "pinv ls ?G 1 (aview (hb_x_'' t)) (aview (hb_v_'' t))"
            using pinv_step0[OF p0] n lsl by simp
          show ?thesis
            apply (rule runs_to_whileLoop_res'[where I = I2 and R = "measure (\<lambda>((i, p), u). unat n - unat i)"])
            subgoal by simp
            subgoal unfolding I2_def using It p1 n by simp
            subgoal premises pr for v u
              using pr pinv_final[of ls ?G] lsl g by (cases v) (auto simp: I2_def word_less_nat_alt)
                subgoal premises bq for v u
                proof -
                  obtain iw pw where v: "v = (iw, pw)"
                    by (cases v) auto
                  have I: "hx_erase u = hx_erase s" "1 \<le> unat iw" "unat iw \<le> unat n" "pw = b + iw"
                    "pinv ls ?G (unat iw) (aview (hb_x_'' u)) (aview (hb_v_'' u))"
                    using bq(2) v by (simp_all add: I2_def)
                  have lt: "unat iw < unat n"
                    using bq(1) v by (simp add: word_less_nat_alt)
                  have llu: "ll_'' u = ll_'' s"
                    using hx_erase_sel(1)[OF I(1)] .
                  have up: "unat pw = unat b + unat iw"
                    using I(4) lt n by (simp add: unat_add_lem[THEN iffD1])
                  have jv: "unat (ll_'' u.[unat pw]) = ls ! unat iw"
                    using lsi[OF lt] llu up lt n by (simp add: aview_index)
                  have ui: "unat (iw + 1) = Suc (unat iw)"
                    using lt n by (simp add: unat_add_lem[THEN iffD1])
                  have pi: "pw + 1 = b + (iw + 1)"
                    using I(4) by simp
                  have G1: "pw < 0x13C"
                    using up lt n by (simp add: word_less_nat_alt)
                  have kg: "ls ! unat iw \<le> ?G"
                    using lsg lt lsl by simp
                  have Z: "I2 (iw + 1, pw + 1) u" if "ll_'' u.[unat pw] = 0"
                  proof -
                    have "ls ! unat iw = 0"
                      using jv that by simp
                    then have "pinv ls ?G (Suc (unat iw)) (aview (hb_x_'' u)) (aview (hb_v_'' u))"
                      using pinv_step0[OF I(5)] lt lsl by simp
                    then show ?thesis
                      unfolding I2_def using I ui pi lt by simp
                  qed
                  have k1: "1 \<le> ls ! unat iw" if "ll_'' u.[unat pw] \<noteq> 0"
                    using jv that by (metis One_nat_def less_one not_less unat_eq_zero)
                  have NZ1: "hb_x_'' u.[unat (ll_'' u.[unat pw])] < 0x120" if "ll_'' u.[unat pw] \<noteq> 0"
                    using place_arrays(1)[OF I(5) _ k1[OF that] kg g(2) N jv] lt lsl n by (simp add: word_less_nat_alt)
                  have NZ2: "ll_'' u.[unat pw] < 0x11" if "ll_'' u.[unat pw] \<noteq> 0"
                    using place_arrays(2)[OF I(5) _ k1[OF that] kg g(2) N jv] lt lsl n by (simp add: word_less_nat_alt)
                  have NZ3: "I2 (iw + 1, pw + 1) (hb_x_''_update (fupdate (unat (ll_'' u.[unat pw])) (\<lambda>v. v + 1))
                      (hb_v_''_update (\<lambda>a. Arrays.update a (unat (hb_x_'' u.[unat (ll_'' u.[unat pw])])) iw) u))"
                    if "ll_'' u.[unat pw] \<noteq> 0"
                  proof -
                    have "pinv ls ?G (Suc (unat iw))
                        (aview (fupdate (unat (ll_'' u.[unat pw])) (\<lambda>v. v + 1) (hb_x_'' u)))
                        (aview (Arrays.update (hb_v_'' u) (unat (hb_x_'' u.[unat (ll_'' u.[unat pw])])) (of_nat (unat iw))))"
                      using place_arrays(3)[OF I(5) _ k1[OF that] kg g(2) N jv] lt lsl n by simp
                    then show ?thesis
                      unfolding I2_def using I ui pi lt by simp
                  qed
                  have Ms: "unat n - unat (iw + 1) < unat n - unat iw"
                    using ui lt by simp
                  show ?thesis
                    unfolding v
                    apply (simp only: prod.case)
                    apply runs_to_vcg
                    using G1 Z NZ1 NZ2 NZ3 Ms by auto
                qed
            done
        qed
        done
    qed
    subgoal premises bp for i j p xp t
    proof -
      have bI: "I1 (i, j, p, xp) t"
        using bp by simp
      have er: "hx_erase t = hx_erase s" and x1: "aview (hb_x_'' t) 1 = 0"
        using bI unfolding I1_def prod.case by blast+
      obtain tt where tt: "tt < ?G" "unat i = ?G - 1 - tt" "unat p = 1 + tt" "unat xp = 2 + tt"
        "unat j = start ls (1 + tt)" "\<forall>k. 2 \<le> k \<and> k \<le> 1 + tt \<longrightarrow> aview (hb_x_'' t) k = start ls k"
        using bI unfolding I1_def prod.case by blast
      have c: "hb_c_'' t = hb_c_'' s"
        using hx_erase_sel(2)[OF er] .
      have i0: "i \<noteq> 0"
        using bp by simp
      then have "unat i \<noteq> 0"
        by (simp add: unat_eq_zero)
      then have lt: "1 + tt < ?G"
        using tt(2) by linarith
      have ui: "unat (i - 1) = ?G - 1 - Suc tt"
        using tt(2) i0 by (simp add: unat_minus_one)
      have up: "unat (p + 1) = 1 + Suc tt"
        using tt(3) g lt by (simp add: unat_add_lem[THEN iffD1])
      have ux: "unat (xp + 1) = 2 + Suc tt"
        using tt(4) g lt by (simp add: unat_add_lem[THEN iffD1])
      have cp: "unat (hb_c_'' t.[unat p]) = count_list ls (1 + tt)"
        using cnt c tt(3) lt g by (simp add: aview_index)
      have sb: "start ls (2 + tt) \<le> 288"
        using start_mono[of "2 + tt" "Suc ?G" ls] N lt by simp
      have uj: "unat (j + hb_c_'' t.[unat p]) = start ls (1 + Suc tt)"
      proof -
        have "unat j + unat (hb_c_'' t.[unat p]) = start ls (2 + tt)"
          using tt(5) cp start_Suc[of "1 + tt" ls] by simp
        then show ?thesis
          using sb by (simp add: unat_add_lem[THEN iffD1])
      qed
      have xl: "unat xp < 17"
        using tt(4) lt g by simp
      have pl: "p < 0x11" "xp < 0x11"
        using tt(3,4) lt g by (simp_all add: word_less_nat_alt)
      let ?t' = "hb_x_''_update (\<lambda>a. Arrays.update a (unat xp) (j + hb_c_'' t.[unat p])) t"
      have av: "aview (hb_x_'' ?t') = (aview (hb_x_'' t))(unat xp := unat (j + hb_c_'' t.[unat p]))"
        using aview_update[of "unat xp" "hb_x_'' t"] xl by simp
      have I': "I1 (i - 1, j + hb_c_'' t.[unat p], p + 1, xp + 1) ?t'"
        unfolding I1_def
        using er x1 tt(4,6) lt ui up ux uj av
        by (auto intro!: exI[of _ "Suc tt"] simp: le_Suc_eq)
      have M: "unat (i - 1) < unat i"
        using i0 by (simp add: unat_minus_one unat_gt_0)
      show ?thesis
        apply runs_to_vcg
        using pl I' M by simp_all
    qed
    done
qed

end

end
