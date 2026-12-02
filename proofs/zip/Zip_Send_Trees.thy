theory Zip_Send_Trees
  imports Length_Rle Zip_Tree_Codes
begin

method_setup timed = \<open>
  Scan.lift Parse.nat -- Method.text_closure >> (fn (n, text) => fn ctxt => fn facts => fn cst =>
    Timeout.apply (seconds (Real.fromInt n))
      (fn () => Seq.of_list (Seq.list_of (Seq.take 1 (Method.evaluate_runtime text ctxt facts cst)))) ())
\<close> "method with timeout"

lemma uint16_lt: "uint (w :: 16 word) < 2147483647"
  using uint_lt2p[of w] by simp

lemma freq_C_update_id [simp]: "freq_C_update (\<lambda>a. a) x = x"
  by (cases x) simp

context gzip_core_global_addresses
begin

definition sc_emit :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "sc_emit ccount min_count nextlen prevlen = condition (\<lambda>s::lifted_globals. ccount < min_count) (do { guard (\<lambda>s::lifted_globals. nextlen < (39::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (952::int) + nextlen); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 \<le> uint (freq_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)])) + ccount); guard (\<lambda>s::lifted_globals. uint (freq_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)])) + ccount \<le> INT_MAX); modify (trees_''_update (fupdate (unat ((0x3B8::32 signed word) + word_of_int nextlen)) (freq_C_update (\<lambda>a::16 word. a + SCAST(32 signed \<rightarrow> 16) (word_of_int ccount))))) }) (condition (\<lambda>s::lifted_globals. nextlen \<noteq> 0) (do { unless (nextlen = prevlen) (do { guard (\<lambda>s::lifted_globals. nextlen < (39::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (952::int) + nextlen); guard (\<lambda>s::lifted_globals. uint (freq_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)])) < INT_MAX); modify (trees_''_update (fupdate (unat ((0x3B8::32 signed word) + word_of_int nextlen)) (freq_C_update (\<lambda>a::16 word. a + 1)))) }); guard (\<lambda>s::lifted_globals. uint (freq_C (trees_'' s.[968::nat])) < INT_MAX); modify (trees_''_update (fupdate (968::nat) (freq_C_update (\<lambda>a::16 word. a + 1)))) }) (condition (\<lambda>s::lifted_globals. ccount \<le> (10::int)) (do { guard (\<lambda>s::lifted_globals. uint (freq_C (trees_'' s.[969::nat])) < INT_MAX); modify (trees_''_update (fupdate (969::nat) (freq_C_update (\<lambda>a::16 word. a + 1)))) }) (do { guard (\<lambda>s::lifted_globals. uint (freq_C (trees_'' s.[970::nat])) < INT_MAX); modify (trees_''_update (fupdate (970::nat) (freq_C_update (\<lambda>a::16 word. a + 1)))) })))"

definition st_emit :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "st_emit ccount min_count nextlen prevlen = condition (\<lambda>s::lifted_globals. ccount < min_count) (do { guard (\<lambda>s::lifted_globals. nextlen < (39::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (952::int) + nextlen); vl::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (code_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)]))); ln::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)]))); ret::unit \<leftarrow> send_bits' vl ln; guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < ccount); guard (\<lambda>s::lifted_globals. ccount \<le> INT_MAX + 1); ccount::int \<leftarrow> whileLoop (\<lambda>(ccount::int) s::lifted_globals. ccount \<noteq> 0) (\<lambda>ccount::int. do { vl::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (code_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)]))); ln::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)]))); ret::unit \<leftarrow> send_bits' vl ln; guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < ccount); guard (\<lambda>_. ccount \<le> INT_MAX + 1); return (ccount - 1) }) (ccount - 1); skip }) (condition (\<lambda>s::lifted_globals. nextlen \<noteq> 0) (do { ccount::int \<leftarrow> condition (\<lambda>s::lifted_globals. nextlen \<noteq> prevlen) (do { guard (\<lambda>s::lifted_globals. nextlen < (39::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (952::int) + nextlen); vl::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (code_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)]))); ln::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[unat ((0x3B8::32 signed word) + word_of_int nextlen)]))); ret::unit \<leftarrow> send_bits' vl ln; guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < ccount); guard (\<lambda>_. ccount \<le> INT_MAX + 1); return (ccount - 1) }) (return ccount); vl::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (code_C (trees_'' s.[968::nat]))); ln::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[968::nat]))); ret::unit \<leftarrow> send_bits' vl ln; x::unit \<leftarrow> guard (\<lambda>_. 0 \<le> (2147483645::int) + ccount); guard (\<lambda>_. ccount \<le> (2147483650::int)); send_bits' (ccount - (3::int)) (2::int) }) (condition (\<lambda>s::lifted_globals. ccount \<le> (10::int)) (do { vl::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (code_C (trees_'' s.[969::nat]))); ln::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[969::nat]))); ret::unit \<leftarrow> send_bits' vl ln; guard (\<lambda>_. 0 \<le> (2147483645::int) + ccount); send_bits' (ccount - (3::int)) (3::int) }) (do { vl::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (code_C (trees_'' s.[970::nat]))); ln::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[970::nat]))); ret::unit \<leftarrow> send_bits' vl ln; guard (\<lambda>_. ccount \<le> (2147483658::int)); send_bits' (ccount - (11::int)) (7::int) })))"

lemma trees_upd_eta: "trees_''_update F s = s\<lparr>trees_'' := F (trees_'' s)\<rparr>"
  by (timed 20 \<open>simp\<close>)

definition bl_inc :: "ct_data_C[991] \<Rightarrow> item \<Rightarrow> ct_data_C[991]" where
  "bl_inc T it = fupdate (952 + fst it) (freq_C_update (\<lambda>a. a + 1)) T"

lemma fupdate_twice:
  fixes T :: "'a['n::finite]"
  assumes "i < CARD('n)"
  shows "fupdate i f (fupdate i g T) = fupdate i (f \<circ> g) T"
  by (rule cart_eq[THEN iffD2]) (use assms in \<open>auto simp: fupdate_index\<close>)

lemma bl_inc_rep:
  assumes "x < 39"
  shows "foldl bl_inc T (replicate k (x, r)) = fupdate (952 + x) (freq_C_update (\<lambda>a. a + of_nat k)) T"
proof (induction k arbitrary: T)
  case 0
  have "fupdate (952 + x) (\<lambda>a. a) T = T"
    by (rule cart_eq[THEN iffD2]) (use assms in \<open>auto simp: fupdate_index\<close>)
  then show ?case
    by simp
next
  case (Suc k)
  have "foldl bl_inc T (replicate (Suc k) (x, r)) = foldl bl_inc (bl_inc T (x, r)) (replicate k (x, r))"
    by simp
  also have "\<dots> = fupdate (952 + x) (freq_C_update (\<lambda>a. a + of_nat k)) (bl_inc T (x, r))"
    by (rule Suc.IH)
  also have "\<dots> = fupdate (952 + x) (freq_C_update (\<lambda>a. a + of_nat (Suc k))) T"
  proof -
    have c: "freq_C_update (\<lambda>a. a + of_nat k) \<circ> freq_C_update (\<lambda>a. a + 1) =
        freq_C_update (\<lambda>a :: 16 word. a + of_nat (Suc k))"
      by (simp add: fun_eq_iff comp_def add.assoc)
    show ?thesis
      unfolding bl_inc_def using assms by (simp add: fupdate_twice c)
  qed
  finally show ?case .
qed

lemma sc_emit_correct:
  fixes s :: lifted_globals and c mn cur prev :: int
  assumes c: "1 \<le> c" "c \<le> 138" and cur: "0 \<le> cur" "cur < 16"
  shows "sc_emit c mn cur prev \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' s) (rle_emit c mn cur prev)) s\<rbrace>"
proof -
  have ix: "unat ((0x3B8 :: 32 signed word) + word_of_int cur) = 952 + nat cur"
  proof -
    have "((0x3B8 :: 32 signed word) + word_of_int cur) = word_of_int (952 + cur)"
      by simp
    then show ?thesis
      using uw_small[of "952 + cur"] cur by (simp add: nat_add_distrib)
  qed
  have sc: "SCAST(32 signed \<rightarrow> 16) (word_of_int c) = (of_nat (nat c) :: 16 word)"
  proof -
    have "sint (word_of_int c :: 32 signed word) = c"
      using sint_of_int_small[of c] c by simp
    then have "SCAST(32 signed \<rightarrow> 16) (word_of_int c) = (word_of_int c :: 16 word)"
      using scast_eq[of "word_of_int c :: 32 signed word"] by (simp only:)
    then show ?thesis
      using c by simp
  qed
  have u16: "uint (w :: 16 word) < 65536" "0 \<le> uint w" for w
    using uint_lt2p[of w] by simp_all
  have e16: "foldl bl_inc T [(16, r)] = fupdate 968 (freq_C_update (\<lambda>a. a + 1)) T" for T r
    by (simp add: bl_inc_def)
  have E1: "foldl bl_inc T (rle_emit c mn cur prev) =
      fupdate (952 + nat cur) (freq_C_update (\<lambda>a. a + SCAST(32 signed \<rightarrow> 16) (word_of_int c))) T" if "c < mn" for T
    unfolding sc using bl_inc_rep[of "nat cur" T "nat c" 0] that cur by (simp add: rle_emit_def)
  have E2: "foldl bl_inc T (rle_emit c mn cur prev) =
      (fupdate 968 (freq_C_update (\<lambda>a. a + 1)) \<circ> fupdate (952 + nat cur) (freq_C_update (\<lambda>a. a + 1))) T"
    if "\<not> c < mn" "cur \<noteq> 0" "cur \<noteq> prev" for T
    using that by (simp add: rle_emit_def bl_inc_def)
  have E3: "foldl bl_inc T (rle_emit c mn cur prev) = fupdate 968 (freq_C_update (\<lambda>a. a + 1)) T"
    if "\<not> c < mn" "cur \<noteq> 0" "cur = prev" for T
    using that by (simp add: rle_emit_def bl_inc_def)
  have E4: "foldl bl_inc T (rle_emit c mn cur prev) = fupdate 969 (freq_C_update (\<lambda>a. a + 1)) T"
    if "\<not> c < mn" "cur = 0" "c \<le> 10" for T
    using that by (simp add: rle_emit_def bl_inc_def)
  have E5: "foldl bl_inc T (rle_emit c mn cur prev) = fupdate 970 (freq_C_update (\<lambda>a. a + 1)) T"
    if "\<not> c < mn" "cur = 0" "\<not> c \<le> 10" for T
    using that by (simp add: rle_emit_def bl_inc_def)
  show ?thesis
    unfolding sc_emit_def
    apply runs_to_vcg
    unfolding ix
    subgoal using cur by simp
    subgoal using cur by simp
    subgoal using c uint_ge_0[of "freq_C (trees_'' s.[952 + nat cur])"] unfolding INT_MAX_def by linarith
    subgoal using c uint_lt2p[of "freq_C (trees_'' s.[952 + nat cur])"] by (simp add: INT_MAX_def)
    subgoal premises g by (subst trees_upd_eta) (simp only: E1[OF g])
    subgoal using cur by simp
    subgoal using cur by simp
    subgoal by (simp add: INT_MAX_def uint16_lt)
    subgoal by (simp add: INT_MAX_def uint16_lt)
    subgoal premises g by (subst trees_upd_eta) (simp only: E2[OF g])
    subgoal by (simp add: INT_MAX_def uint16_lt)
    subgoal premises g by (subst trees_upd_eta) (simp only: E3[OF g])
    subgoal by (simp add: INT_MAX_def uint16_lt)
    subgoal premises g by (subst trees_upd_eta) (simp only: E4[OF g])
    subgoal by (simp add: INT_MAX_def uint16_lt)
    subgoal premises g by (subst trees_upd_eta) (simp only: E5[OF g])
    done
qed

lemma len_foldl_bl_inc: "i < 991 \<Longrightarrow> len_C ((foldl bl_inc T its).[i]) = len_C (T.[i])"
proof (induction its arbitrary: T)
  case Nil
  then show ?case by simp
next
  case (Cons it its)
  have "len_C ((bl_inc T it).[i]) = len_C (T.[i])"
    unfolding bl_inc_def using Cons.prems by (cases "i = 952 + fst it") (simp_all add: fupdate_def)
  then show ?case
    using Cons by simp
qed

lemma rle_it_Suc_eq:
  assumes "rle_it g n = ((ck, mx, mn, cur, prev), its)"
  shows "rle_it g (Suc n) = (if ck + 1 < mx \<and> cur = int (g ! Suc n)
    then ((ck + 1, mx, mn, int (g ! Suc n), prev), its)
    else ((0, fst (rle_lim cur (int (g ! Suc n))), snd (rle_lim cur (int (g ! Suc n))), int (g ! Suc n), cur),
      its @ rle_emit (ck + 1) mn cur prev))"
  using assms by (simp add: Let_def)

lemma scan_loop:
  fixes t0 :: lifted_globals and tr mxc :: int and ls :: "nat list"
  assumes tb: "0 \<le> tr" "0 \<le> mxc" "nat tr + nat mxc + 1 < 952"
    and ls: "ls = map (\<lambda>k. unat (len_C (trees_'' t0.[nat tr + k]))) [0..<Suc (nat mxc)]"
    and g: "unat (len_C (trees_'' t0.[nat tr + nat mxc + 1])) = 65535"
    and sm: "\<forall>x \<in> set ls. x < 16"
    and i0: "rle_it (ls @ [65535]) 0 = ((0, mx0, mn0, nl0, - 1), [])"
  shows "whileLoop (\<lambda>(cc, max_count, min_count, n, nextlen, prevlen) s. n \<le> mxc)
       (\<lambda>(cc, max_count, min_count, n, nextlen, prevlen). do {
         guard (\<lambda>s. 0 \<le> tr + n + 1);
         guard (\<lambda>s. 0 \<le> 2147483649 + cc);
         guard (\<lambda>s. cc < INT_MAX);
         nextlena \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int tr + word_of_int n + 1 :: 32 signed word)])));
         cc \<leftarrow> return (cc + 1);
         (cc, max_count, min_count, prevlen) \<leftarrow> condition (\<lambda>s. cc < max_count \<and> nextlen = nextlena)
            (return (cc, max_count, min_count, prevlen))
            (do { sc_emit cc min_count nextlen prevlen;
                  (max_count, min_count) \<leftarrow> return (if nextlena = 0 then (138, 3) else if nextlen = nextlena then (6, 3) else (7, 4));
                  return (0, max_count, min_count, nextlen) });
         return (cc, max_count, min_count, n + 1, nextlena, prevlen) }) (0, mx0, mn0, 0, nl0, - 1) \<bullet> t0
    \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' t0) (rle ls)) t0\<rbrace>"
proof -
  define g where "g = ls @ [65535]"
  have lg: "length ls = Suc (nat mxc)"
    unfolding ls by (timed 20 \<open>simp\<close>)
  have gn: "int (g ! k) = uint (len_C (trees_'' t0.[nat tr + k]))" if "k \<le> Suc (nat mxc)" for k
  proof -
    have u: "uint (len_C (trees_'' t0.[nat tr + k])) = int (unat (len_C (trees_'' t0.[nat tr + k])))"
      by (rule uint_nat)
    have "g ! k = unat (len_C (trees_'' t0.[nat tr + k]))"
    proof (cases "k = Suc (nat mxc)")
      case True
      then show ?thesis
        unfolding g_def using g lg by (simp add: nth_append)
    next
      case False
      then show ?thesis
        unfolding g_def ls using that by (simp add: nth_append del: upt_Suc)
    qed
    then show ?thesis
      using u by simp
  qed
  define J where "J = (\<lambda>(cc :: int, mx :: int, mn :: int, n :: int, nl :: int, pl :: int) (t :: lifted_globals).
    0 \<le> n \<and> n \<le> mxc + 1 \<and> (\<exists>its. rle_it g (nat n) = ((cc, mx, mn, nl, pl), its) \<and>
      t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' t0) its) t0))"
  have j0: "J (0, mx0, mn0, 0, nl0, - 1) t0"
    unfolding J_def prod.case g_def using tb by (intro conjI exI[of _ "[]"]) (simp_all add: i0 del: rle_it.simps)
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = J and
          R = "measure (\<lambda>((cc :: int, mx :: int, mn :: int, n :: int, nl :: int, pl :: int), t :: lifted_globals). nat (mxc + 1 - n))"])
    subgoal by (timed 20 \<open>simp\<close>)
    subgoal by (timed 20 \<open>rule j0\<close>)
    subgoal premises p for v t
    proof -
      obtain cc mx mn n nl pl where v: "v = (cc, mx, mn, n, nl, pl)"
        by (cases v) auto
      have pn: "\<not> n \<le> mxc" "n \<le> mxc + 1"
        using p unfolding v J_def by simp_all
      obtain its where q0: "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
          "t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' t0) its) t0"
        using p(2) unfolding v J_def prod.case by blast
      have q: "n = mxc + 1" "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
          "t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' t0) its) t0"
        using pn q0 by simp_all
      have "its = rle ls"
        using q(1,2) tb lg unfolding rle_def g_def by (timed 20 \<open>simp add: nat_add_distrib\<close>)
      then show ?thesis
        using q(3) unfolding v by (timed 20 \<open>simp\<close>)
    qed
    subgoal premises p for v t
    proof -
      obtain cc mx mn n nl pl where v: "v = (cc, mx, mn, n, nl, pl)"
        by (cases v) auto
      have pn: "0 \<le> n" "n \<le> mxc"
        using p unfolding v J_def by simp_all
      obtain its where q0: "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
          "t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' t0) its) t0"
        using p(2) unfolding v J_def prod.case by blast
      have q: "0 \<le> n" "n \<le> mxc" "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
          "t = trees_''_update (\<lambda>_. foldl bl_inc (trees_'' t0) its) t0"
        using pn q0 by simp_all
      have ri: "rle_inv ls (nat n) (rle_it g (nat n))"
        unfolding g_def by (rule rle_inv_all[OF sm]) (use q lg in simp)
      have RI: "0 \<le> cc \<and> cc < mx \<and> nl = int ((ls @ [65535]) ! nat n) \<and> (nl = 0 \<longrightarrow> mx = 138 \<and> mn = 3) \<and>
          (nl \<noteq> 0 \<and> nl = pl \<longrightarrow> mx = 6 \<and> mn = 3) \<and> (nl \<noteq> 0 \<and> nl \<noteq> pl \<longrightarrow> mx = 7 \<and> mn = 4)"
        using ri unfolding q(3) rle_inv_def case_prod_conv by blast
      have R4: "mx \<le> 138 \<and> mn \<le> mx"
        using RI by (cases "nl = 0"; cases "nl = pl") auto
      have R: "0 \<le> cc" "cc < mx" "nl = int (g ! nat n)" "mx \<le> 138" "mn \<le> mx"
        using RI R4 unfolding g_def by blast+
      have nl16: "0 \<le> nl" "nl < 16"
      proof -
        have "nat n < length ls"
          using q lg by (timed 20 \<open>simp\<close>)
        then show "0 \<le> nl" "nl < 16"
          using R(3) sm unfolding g_def by (timed 20 \<open>auto simp: nth_append\<close>)
      qed
      have ix: "unat (word_of_int tr + word_of_int n + 1 :: 32 signed word) = nat tr + Suc (nat n)"
      proof -
        have "(word_of_int tr + word_of_int n + 1 :: 32 signed word) = word_of_int (tr + n + 1)"
          by (timed 20 \<open>simp\<close>)
        then show ?thesis
          using uw_small[of "tr + n + 1"] tb q by (timed 20 \<open>simp add: nat_add_distrib\<close>)
      qed
      have rd: "uint (len_C (trees_'' t.[nat tr + Suc (nat n)])) = int (g ! Suc (nat n))"
      proof -
        have "nat tr + Suc (nat n) < 991"
          using tb q by (timed 20 \<open>linarith\<close>)
        then have "len_C (trees_'' t.[nat tr + Suc (nat n)]) = len_C (trees_'' t0.[nat tr + Suc (nat n)])"
          unfolding q(4) by (timed 20 \<open>simp add: len_foldl_bl_inc\<close>)
        then show ?thesis
          using gn[of "Suc (nat n)"] q by (timed 20 \<open>simp\<close>)
      qed
      have sn: "Suc (nat n) = nat (n + 1)"
        using q by (timed 20 \<open>simp\<close>)
      note RS = rle_it_Suc_eq[OF q(3)]
      have n1: "nat (n + 1) = Suc (nat n)"
        using q by simp
      have stepC: "J (cc + 1, mx, mn, n + 1, int (g ! Suc (nat n)), pl) t"
        if "cc + 1 < mx" "nl = int (g ! Suc (nat n))"
        unfolding J_def prod.case n1 using that q RS
        by (intro conjI exI[of _ its]) (simp_all del: rle_it.simps)
      have stepE: "J (0, mxv, mnv, n + 1, int (g ! Suc (nat n)), nl)
          (t\<lparr>trees_'' := foldl bl_inc (trees_'' t) (rle_emit (cc + 1) mn nl pl)\<rparr>) \<and> 0 \<le> n \<and> n \<le> mxc"
        if "\<not> (cc + 1 < mx \<and> nl = int (g ! Suc (nat n)))" "(mxv, mnv) = rle_lim nl (int (g ! Suc (nat n)))" for mxv mnv
      proof -
        have "rle_it g (nat (n + 1)) = ((0, mxv, mnv, int (g ! Suc (nat n)), nl), its @ rle_emit (cc + 1) mn nl pl)"
          unfolding n1 RS if_not_P[OF that(1)] using that(2) by (simp del: rle_it.simps add: prod_eq_iff)
        then show ?thesis
          unfolding J_def prod.case using q
          by (intro conjI exI[of _ "its @ rle_emit (cc + 1) mn nl pl"]) (simp_all del: rle_it.simps)
      qed
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        unfolding ix rd
        subgoal using tb q by simp
        subgoal using R by simp
        subgoal using R by (simp add: INT_MAX_def)
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF sc_emit_correct])
          subgoal using R by simp
          subgoal using R by simp
          subgoal using nl16 by simp
          subgoal using nl16 by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
            using h apply (simp add: rle_lim_def)
           using h apply (auto simp: rle_lim_def)[1]
          using q by simp
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF sc_emit_correct])
          subgoal using R by simp
          subgoal using R by simp
          subgoal using nl16 by simp
          subgoal using nl16 by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
            using h apply (simp add: rle_lim_def)
           using h apply (auto simp: rle_lim_def)[1]
          using q by simp
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF sc_emit_correct])
          subgoal using R by simp
          subgoal using R by simp
          subgoal using nl16 by simp
          subgoal using nl16 by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
            using h apply (simp add: rle_lim_def)
           using h apply (auto simp: rle_lim_def)[1]
          using q by simp
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF sc_emit_correct])
          subgoal using R by simp
          subgoal using R by simp
          subgoal using nl16 by simp
          subgoal using nl16 by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
            using h apply (simp add: rle_lim_def)
           using h apply (auto simp: rle_lim_def)[1]
          using q by simp
        done
    qed
    done
qed

theorem scan_tree'_correct:
  fixes s :: lifted_globals and tr mxc :: int
  assumes tb: "0 \<le> tr" "0 \<le> mxc" "nat tr + nat mxc + 1 < 952"
    and sm: "\<forall>k \<le> nat mxc. unat (len_C (trees_'' s.[nat tr + k])) < 16"
  defines "ls \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[nat tr + k]))) [0..<Suc (nat mxc)]"
  shows "scan_tree' tr mxc \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    t = trees_''_update (\<lambda>_. foldl bl_inc (fupdate (nat tr + nat mxc + 1) (len_C_update (\<lambda>_. 0xFFFF)) (trees_'' s)) (rle ls)) s\<rbrace>"
proof -
  have ix: "unat (word_of_int tr + word_of_int mxc + 1 :: 32 signed word) = nat tr + nat mxc + 1"
  proof -
    have "(word_of_int tr + word_of_int mxc + 1 :: 32 signed word) = word_of_int (tr + mxc + 1)"
      by simp
    then show ?thesis
      using uw_small[of "tr + mxc + 1"] tb by (simp add: nat_add_distrib)
  qed
  define T0 where "T0 = fupdate (nat tr + nat mxc + 1) (len_C_update (\<lambda>_. 0xFFFF)) (trees_'' s)"
  define t0 where "t0 = trees_''_update (\<lambda>_. T0) s"
  have lt0: "len_C (T0.[nat tr + k]) = len_C (trees_'' s.[nat tr + k])" if "k \<le> nat mxc" for k
    unfolding T0_def using that tb by (simp add: fupdate_index)
  have ls0: "ls = map (\<lambda>k. unat (len_C (trees_'' t0.[nat tr + k]))) [0..<Suc (nat mxc)]"
    unfolding ls_def t0_def using lt0 by (simp del: upt_Suc)
  have g0: "unat (len_C (trees_'' t0.[nat tr + nat mxc + 1])) = 65535"
    unfolding t0_def T0_def using tb by (simp add: fupdate_index)
  have sm': "\<forall>x \<in> set ls. x < 16"
    unfolding ls_def using sm by (auto simp del: upt_Suc)
  have l0: "ls ! 0 = unat (len_C (trees_'' s.[nat tr]))"
    unfolding ls_def by (simp del: upt_Suc)
  have u0: "uint (len_C (trees_'' s.[nat tr])) = int (unat (len_C (trees_'' s.[nat tr])))"
    by (rule uint_nat)
  have st0: "trees_''_update (fupdate (unat (word_of_int tr + word_of_int mxc + 1 :: 32 signed word)) (len_C_update (\<lambda>a. 0xFFFF))) s = t0"
    unfolding ix t0_def T0_def by (subst trees_upd_eta) simp
  have i0: "rle_it (ls @ [65535]) 0 = ((0, fst (rle_lim (- 1) (uint (len_C (trees_'' s.[nat tr])))),
      snd (rle_lim (- 1) (uint (len_C (trees_'' s.[nat tr])))), uint (len_C (trees_'' s.[nat tr])), - 1), [])"
    using l0 u0 by (simp add: nth_append ls_def del: upt_Suc)
  show ?thesis
    unfolding scan_tree'_def sc_emit_def[symmetric]
    apply runs_to_vcg
    subgoal using tb by simp
    subgoal using tb by simp
    subgoal using tb by simp
    subgoal using tb by simp
    unfolding st0
    subgoal premises h
      apply (rule runs_to_weaken[OF scan_loop[OF tb ls0 g0 sm', of 138 3 "uint (len_C (trees_'' s.[nat tr]))"]])
      subgoal using i0 h by (simp add: rle_lim_def)
      subgoal by (clarsimp, runs_to_vcg, simp add: t0_def T0_def)
      done
    subgoal using tb by simp
    subgoal using tb by simp
    subgoal premises h
      apply (rule runs_to_weaken[OF scan_loop[OF tb ls0 g0 sm', of 7 4 "uint (len_C (trees_'' s.[nat tr]))"]])
      subgoal using i0 h by (simp add: rle_lim_def)
      subgoal by (clarsimp, runs_to_vcg, simp add: t0_def T0_def)
      done
    done
qed

lemma send_bl_sym:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s" and tr: "tree_ok bt 952 s" and lb: "length bt = 19"
    and x: "x < 19" "bt ! x \<noteq> 0"
  shows "send_bits' (uint (code_C (trees_'' s.[952 + x]))) (uint (len_C (trees_'' s.[952 + x]))) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ code_bits bt x) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  note T = tree_ok_sym[OF tr, of x, unfolded lb, OF x]
  show ?thesis
    using send_code_bits[OF bw m T(6) T(5) T(3) T(4)] by simp
qed

lemma send_rep_loop:
  fixes t :: lifted_globals and k cur :: int
  assumes bw: "bw_ok B t" and m: "omem_ok t" and tr: "tree_ok bt 952 t" and lb: "length bt = 19"
    and x: "0 \<le> cur" "cur < 16" "bt ! nat cur \<noteq> 0" and k: "0 \<le> k" "k < 200"
  shows "whileLoop (\<lambda>ccount s. ccount \<noteq> 0)
      (\<lambda>ccount. do {
         vl \<leftarrow> gets (\<lambda>s. uint (code_C (trees_'' s.[unat (0x3B8 + word_of_int cur :: 32 signed word)])));
         ln \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (0x3B8 + word_of_int cur :: 32 signed word)])));
         ret \<leftarrow> send_bits' vl ln;
         guard (\<lambda>s. - INT_MAX - 1 < ccount);
         guard (\<lambda>_. ccount \<le> INT_MAX + 1);
         return (ccount - 1) }) k \<bullet> t
    \<lbrace>\<lambda>r w. r = Result 0 \<and> bw_ok (B @ concat (replicate (nat k) (code_bits bt (nat cur)))) w \<and> bframe t w \<and> omem_ok w\<rbrace>"
proof -
  have ix: "unat ((0x3B8 :: 32 signed word) + word_of_int cur) = 952 + nat cur"
  proof -
    have "((0x3B8 :: 32 signed word) + word_of_int cur) = word_of_int (952 + cur)"
      by simp
    then show ?thesis
      using uw_small[of "952 + cur"] x by (simp add: nat_add_distrib)
  qed
  define I where "I = (\<lambda>(j :: int) (w :: lifted_globals). 0 \<le> j \<and> j \<le> k \<and>
    bw_ok (B @ concat (replicate (nat (k - j)) (code_bits bt (nat cur)))) w \<and> bframe t w \<and> omem_ok w)"
  show ?thesis
    unfolding ix
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(j :: int, w :: lifted_globals). nat j)"])
    subgoal by simp
    subgoal unfolding I_def using bw m k by (simp add: bframe_def)
    subgoal premises p for j w
      using p unfolding I_def by simp
    subgoal premises p for j w
    proof -
      have q: "0 \<le> j" "j \<le> k" "bw_ok (B @ concat (replicate (nat (k - j)) (code_bits bt (nat cur)))) w"
          "bframe t w" "omem_ok w"
        using p(2) unfolding I_def by simp_all
      have trw: "tree_ok bt 952 w"
        using tr tree_ok_bframe[OF q(4)] by simp
      have x19: "nat cur < 19"
        using x by simp
      note S = send_bl_sym[OF q(3) q(5) trw lb x19 x(3)]
      have rr: "replicate (nat (k - (j - 1))) y = replicate (nat (k - j)) y @ [y]" for y :: "bool list"
      proof -
        have "nat (k - (j - 1)) = Suc (nat (k - j))"
          using q p(1) by simp
        then show ?thesis
          by (simp add: replicate_append_same)
      qed
      show ?thesis
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF S])
        subgoal premises r for res ta
        proof -
          have r1: "res = Result ()" "bw_ok (B @ concat (replicate (nat (k - j)) (code_bits bt (nat cur))) @ code_bits bt (nat cur)) ta"
              "bframe w ta" "omem_ok ta"
            using r by simp_all
          have i: "I (j - 1) ta"
            unfolding I_def using q p(1) rr r1(2,4) bframe_trans[OF q(4) r1(3)] by simp
          show ?thesis
            unfolding r1(1) apply simp
            apply runs_to_vcg
            using i q p(1) k by (simp_all add: INT_MAX_def)
        qed
        done
    qed
    done
qed

lemma item_bits_lit: "x < 16 \<Longrightarrow> item_bits bt (x, 0) = code_bits bt x"
proof -
  have "lsb_bits 0 0 = []"
    using length_lsb_bits[of 0 0] by (simp only: length_0_conv)
  then show "x < 16 \<Longrightarrow> item_bits bt (x, 0) = code_bits bt x"
    by (simp add: item_bits_def)
qed

lemma st_emit_correct:
  fixes s :: lifted_globals and c mn cur prev :: int
  assumes bw: "bw_ok B s" and m: "omem_ok s" and tr: "tree_ok bt 952 s" and lb: "length bt = 19"
    and c: "1 \<le> c" "c \<le> 138" and cur: "0 \<le> cur" "cur < 16"
    and mn: "\<not> c < mn \<longrightarrow> 3 \<le> c" "cur \<noteq> 0 \<and> cur \<noteq> prev \<and> \<not> c < mn \<longrightarrow> 4 \<le> c"
    and its: "\<forall>it \<in> set (rle_emit c mn cur prev). item_ok it \<and> bt ! fst it \<noteq> 0"
  shows "st_emit c mn cur prev \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ concat (map (item_bits bt) (rle_emit c mn cur prev))) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  have ix: "unat ((0x3B8 :: 32 signed word) + word_of_int cur) = 952 + nat cur"
  proof -
    have "((0x3B8 :: 32 signed word) + word_of_int cur) = word_of_int (952 + cur)"
      by simp
    then show ?thesis
      using uw_small[of "952 + cur"] cur by (simp add: nat_add_distrib)
  qed
  have x19: "nat cur < 19"
    using cur by simp
  have x16: "nat cur < 16"
    using cur by simp
  have SB: "send_bits' (uint (code_C (trees_'' w.[952 + x]))) (uint (len_C (trees_'' w.[952 + x]))) \<bullet> w
      \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B' @ code_bits bt x) t \<and> bframe w t \<and> omem_ok t\<rbrace>"
    if "bw_ok B' w" "omem_ok w" "bframe s w" "x < 19" "bt ! x \<noteq> 0" for B' w x
    by (rule send_bl_sym[OF that(1,2) _ lb that(4,5)]) (use tr tree_ok_bframe[OF that(3)] in simp)
  have SV: "send_bits' v l \<bullet> w \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B' @ lsb_bits (nat l) (nat v)) t \<and> bframe w t \<and> omem_ok t\<rbrace>"
    if "bw_ok B' w" "omem_ok w" "0 \<le> v" "v < 2 ^ nat l" "1 \<le> l" "l \<le> 15" for B' w v l
    by (rule send_bits'_correct[OF that])
  show ?thesis
    unfolding st_emit_def
    apply runs_to_vcg
    subgoal using cur by simp
    subgoal using cur by simp
    subgoal premises h
    proof -
      have E: "rle_emit c mn cur prev = replicate (nat c) (nat cur, 0)"
        using h by (simp add: rle_emit_def)
      have nz: "bt ! nat cur \<noteq> 0"
        using its c unfolding E by auto
      note S0 = SB[OF bw m bframe_refl x19 nz, folded ix]
      show ?thesis
        apply (rule runs_to_weaken[OF S0])
        subgoal premises r for res t1
        proof -
          have r1: "res = Result ()" "bw_ok (B @ code_bits bt (nat cur)) t1" "bframe s t1" "omem_ok t1"
            using r by simp_all
          have tr1: "tree_ok bt 952 t1"
            using tr tree_ok_bframe[OF r1(3)] by simp
          note L = send_rep_loop[OF r1(2,4) tr1 lb cur nz, of "c - 1"]
          have rep: "B @ concat (map (item_bits bt) (rle_emit c mn cur prev)) =
              (B @ code_bits bt (nat cur)) @ concat (replicate (nat (c - 1)) (code_bits bt (nat cur)))"
          proof -
            have "nat c = Suc (nat (c - 1))"
              using c by simp
            then show ?thesis
              unfolding E using cur by (simp add: item_bits_lit map_replicate_const)
          qed
          show ?thesis
            unfolding r1(1) apply simp
            apply runs_to_vcg
              using c apply (simp add: INT_MAX_def)
             using c apply (simp add: INT_MAX_def)
            apply (rule runs_to_weaken[OF L])
              using c apply simp
             using c apply simp
            apply clarsimp
            apply runs_to_vcg
            using rep r1(3) bframe_trans by auto
        qed
        done
    qed
    subgoal using cur by simp
    subgoal using cur by simp
    subgoal premises h
    proof -
      have E: "rle_emit c mn cur prev = [(nat cur, 0), (16, nat (c - 4))]"
        using h by (simp add: rle_emit_def)
      have nzc: "bt ! nat cur \<noteq> 0" and nz16: "bt ! 16 \<noteq> 0" and rv: "nat (c - 4) < 4"
        using its unfolding E by (auto simp: item_ok_def)
      have cc: "4 \<le> c" "c \<le> 138"
        using h mn c by auto
      note S0 = SB[OF bw m bframe_refl x19 nzc, folded ix]
      show ?thesis
        apply (rule runs_to_weaken[OF S0])
        subgoal premises r for res w0
        proof -
          have r1: "res = Result ()" "bw_ok (B @ code_bits bt (nat cur)) w0" "bframe s w0" "omem_ok w0"
            using r by simp_all
          have wfr: "bframe s w0"
            by (rule r1(3))
          show ?thesis
            unfolding r1(1) apply simp
            apply runs_to_vcg
              using cc apply - apply (simp_all add: INT_MAX_def)?
            unfolding E
            apply (rule runs_to_weaken[OF SB[OF r1(2) r1(4) r1(3), of 16, simplified]])
          subgoal using nz16 by simp
          subgoal premises r2 for res2 t2
          proof -
            have r2': "res2 = Result ()" "bw_ok (B @ code_bits bt (nat cur) @ code_bits bt 16) t2" "bframe w0 t2" "omem_ok t2"
              using r2 by simp_all
            show ?thesis
              unfolding r2'(1) apply simp
              apply runs_to_vcg
              using cc apply - apply (simp_all add: INT_MAX_def)?
              apply (rule runs_to_weaken[OF SV[OF r2'(2,4)]])
                  using cc rv apply - apply simp_all
              using r2'(3) bframe_trans wfr by (auto simp: item_bits_lit[OF x16] item_bits_def[of _ "(16, nat (c - 4))"])
          qed
          done
        qed
        done
    qed
    subgoal premises h
    proof -
      have E: "rle_emit c mn cur prev = [(16, nat (c - 3))]"
        using h by (simp add: rle_emit_def)
      have nz16: "bt ! 16 \<noteq> 0" and rv: "nat (c - 3) < 4"
        using its unfolding E by (auto simp: item_ok_def)
      have cc: "3 \<le> c" "c \<le> 138"
        using h mn c by auto
      define w0 where "w0 = s"
      have wfr: "bframe s w0"
        unfolding w0_def by simp
      show ?thesis
        unfolding E
      apply (rule runs_to_weaken[OF SB[OF bw m bframe_refl, of 16, simplified]])
      subgoal using nz16 by simp
      subgoal premises r2 for res2 t2
      proof -
        have r2': "res2 = Result ()" "bw_ok (B @ code_bits bt 16) t2" "bframe w0 t2" "omem_ok t2"
          using r2 unfolding w0_def by simp_all
        show ?thesis
          unfolding r2'(1) apply simp
          apply runs_to_vcg
            using cc apply - apply (simp_all add: INT_MAX_def)?
          apply (rule runs_to_weaken[OF SV[OF r2'(2,4), of "c - 3" 2]])
              using cc rv apply - apply simp_all
          using r2'(3) bframe_trans wfr by (auto simp: rle_emit_def item_bits_def)
      qed
      done
    qed
    subgoal premises h
    proof -
      have E: "rle_emit c mn cur prev = [(17, nat (c - 3))]"
        using h by (simp add: rle_emit_def)
      have nz17: "bt ! 17 \<noteq> 0" and rv: "nat (c - 3) < 8"
        using its unfolding E by (auto simp: item_ok_def)
      have cc: "3 \<le> c" "c \<le> 138"
        using h mn c by auto
      define w0 where "w0 = s"
      have wfr: "bframe s w0"
        unfolding w0_def by simp
      show ?thesis
        unfolding E
      apply (rule runs_to_weaken[OF SB[OF bw m bframe_refl, of 17, simplified]])
      subgoal using nz17 by simp
      subgoal premises r2 for res2 t2
      proof -
        have r2': "res2 = Result ()" "bw_ok (B @ code_bits bt 17) t2" "bframe w0 t2" "omem_ok t2"
          using r2 unfolding w0_def by simp_all
        show ?thesis
          unfolding r2'(1) apply simp
          apply runs_to_vcg
           using cc apply - apply (simp_all add: INT_MAX_def)?
          apply (rule runs_to_weaken[OF SV[OF r2'(2,4), of "c - 3" 3]])
              using cc rv apply - apply simp_all
          using r2'(3) bframe_trans wfr by (auto simp: rle_emit_def item_bits_def)
      qed
      done
    qed
    subgoal premises h
    proof -
      have E: "rle_emit c mn cur prev = [(18, nat (c - 11))]"
        using h by (simp add: rle_emit_def)
      have nz18: "bt ! 18 \<noteq> 0" and rv: "nat (c - 11) < 128"
        using its unfolding E by (auto simp: item_ok_def)
      have cc: "11 \<le> c" "c \<le> 138"
        using h mn c by auto
      define w0 where "w0 = s"
      have wfr: "bframe s w0"
        unfolding w0_def by simp
      show ?thesis
        unfolding E
      apply (rule runs_to_weaken[OF SB[OF bw m bframe_refl, of 18, simplified]])
      subgoal using nz18 by simp
      subgoal premises r2 for res2 t2
      proof -
        have r2': "res2 = Result ()" "bw_ok (B @ code_bits bt 18) t2" "bframe w0 t2" "omem_ok t2"
          using r2 unfolding w0_def by simp_all
        show ?thesis
          unfolding r2'(1) apply simp
          apply runs_to_vcg
           using cc apply - apply (simp_all add: INT_MAX_def)?
          apply (rule runs_to_weaken[OF SV[OF r2'(2,4), of "c - 11" 7]])
              using cc rv apply - apply simp_all
          using r2'(3) bframe_trans wfr by (auto simp: rle_emit_def item_bits_def)
      qed
      done
    qed
    done
qed

lemma rle_it_prefix: "n \<le> m \<Longrightarrow> \<exists>zs. snd (rle_it g m) = snd (rle_it g n) @ zs"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  show ?case
  proof (cases "n = Suc m")
    case True
    then show ?thesis by simp
  next
    case False
    then obtain zs where z: "snd (rle_it g m) = snd (rle_it g n) @ zs"
      using Suc by auto
    obtain ck mx mn cur prev its where st: "rle_it g m = ((ck, mx, mn, cur, prev), its)"
      by (metis prod.collapse)
    show ?thesis
      using z st by (auto simp: Let_def)
  qed
qed

lemma send_loop:
  fixes t0 :: lifted_globals and tr mxc :: int and ls :: "nat list"
  assumes tb: "0 \<le> tr" "0 \<le> mxc" "nat tr + nat mxc + 1 < 952"
    and ls: "ls = map (\<lambda>k. unat (len_C (trees_'' t0.[nat tr + k]))) [0..<Suc (nat mxc)]"
    and g: "unat (len_C (trees_'' t0.[nat tr + nat mxc + 1])) = 65535"
    and sm: "\<forall>x \<in> set ls. x < 16"
    and i0: "rle_it (ls @ [65535]) 0 = ((0, mx0, mn0, nl0, - 1), [])"
    and bw: "bw_ok B0 t0" and m: "omem_ok t0" and trb: "tree_ok bt 952 t0" and lb: "length bt = 19"
    and vi: "\<forall>it \<in> set (rle ls). bt ! fst it \<noteq> 0"
  shows "whileLoop (\<lambda>(cc, max_count, min_count, n, nextlen, prevlen) s. n \<le> mxc)
       (\<lambda>(cc, max_count, min_count, n, nextlen, prevlen). do {
         guard (\<lambda>s. tr + n < 990);
         guard (\<lambda>s. 0 \<le> tr + n + 1);
         guard (\<lambda>s. 0 \<le> 2147483649 + cc);
         guard (\<lambda>s. cc < INT_MAX);
         nextlena \<leftarrow> gets (\<lambda>s. uint (len_C (trees_'' s.[unat (word_of_int tr + word_of_int n + 1 :: 32 signed word)])));
         cc \<leftarrow> return (cc + 1);
         (cc, max_count, min_count, prevlen) \<leftarrow> condition (\<lambda>s. cc < max_count \<and> nextlen = nextlena)
            (return (cc, max_count, min_count, prevlen))
            (do { ret \<leftarrow> st_emit cc min_count nextlen prevlen;
                  (max_count, min_count) \<leftarrow> return (if nextlena = 0 then (138, 3) else if nextlen = nextlena then (6, 3) else (7, 4));
                  return (0, max_count, min_count, nextlen) });
         return (cc, max_count, min_count, n + 1, nextlena, prevlen) }) (0, mx0, mn0, 0, nl0, - 1) \<bullet> t0
    \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> bw_ok (B0 @ concat (map (item_bits bt) (rle ls))) t \<and> bframe t0 t \<and> omem_ok t\<rbrace>"
proof -
  define g where "g = ls @ [65535]"
  have lg: "length ls = Suc (nat mxc)"
    unfolding ls by simp
  have gn: "int (g ! k) = uint (len_C (trees_'' t0.[nat tr + k]))" if "k \<le> Suc (nat mxc)" for k
  proof -
    have u: "uint (len_C (trees_'' t0.[nat tr + k])) = int (unat (len_C (trees_'' t0.[nat tr + k])))"
      by (rule uint_nat)
    have "g ! k = unat (len_C (trees_'' t0.[nat tr + k]))"
    proof (cases "k = Suc (nat mxc)")
      case True
      then show ?thesis
        unfolding g_def using g lg by (simp add: nth_append)
    next
      case False
      then show ?thesis
        unfolding g_def ls using that by (simp add: nth_append del: upt_Suc)
    qed
    then show ?thesis
      using u by simp
  qed
  have it_ok: "\<forall>it \<in> set (rle ls). item_ok it"
    by (rule rle_facts(2)[OF sm])
  define J where "J = (\<lambda>(cc :: int, mx :: int, mn :: int, n :: int, nl :: int, pl :: int) (t :: lifted_globals).
    0 \<le> n \<and> n \<le> mxc + 1 \<and> (\<exists>its. rle_it g (nat n) = ((cc, mx, mn, nl, pl), its) \<and>
      bw_ok (B0 @ concat (map (item_bits bt) its)) t \<and> bframe t0 t \<and> omem_ok t))"
  have j0: "J (0, mx0, mn0, 0, nl0, - 1) t0"
    unfolding J_def prod.case g_def using tb bw m by (intro conjI exI[of _ "[]"]) (simp_all add: i0 del: rle_it.simps)
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = J and
          R = "measure (\<lambda>((cc :: int, mx :: int, mn :: int, n :: int, nl :: int, pl :: int), t :: lifted_globals). nat (mxc + 1 - n))"])
    subgoal by simp
    subgoal by (rule j0)
    subgoal premises p for v t
    proof -
      obtain cc mx mn n nl pl where v: "v = (cc, mx, mn, n, nl, pl)"
        by (cases v) auto
      have pn: "\<not> n \<le> mxc" "n \<le> mxc + 1"
        using p unfolding v J_def by simp_all
      obtain its where q0: "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
          "bw_ok (B0 @ concat (map (item_bits bt) its)) t" "bframe t0 t" "omem_ok t"
        using p(2) unfolding v J_def prod.case by blast
      have nl: "nat n = length ls"
        using pn lg tb by simp
      have "its = rle ls"
        using q0(1) unfolding nl rle_def g_def by (simp del: rle_it.simps)
      then show ?thesis
        using q0 unfolding v by simp
    qed
    subgoal premises p for v t
    proof -
      obtain cc mx mn n nl pl where v: "v = (cc, mx, mn, n, nl, pl)"
        by (cases v) auto
      have pn: "0 \<le> n" "n \<le> mxc"
        using p unfolding v J_def by simp_all
      obtain its where q0: "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
          "bw_ok (B0 @ concat (map (item_bits bt) its)) t" "bframe t0 t" "omem_ok t"
        using p(2) unfolding v J_def prod.case by blast
      have q: "0 \<le> n" "n \<le> mxc" "rle_it g (nat n) = ((cc, mx, mn, nl, pl), its)"
        using pn q0 by simp_all
      have ri: "rle_inv ls (nat n) (rle_it g (nat n))"
        unfolding g_def by (rule rle_inv_all[OF sm]) (use q lg in simp)
      have RI: "0 \<le> cc \<and> cc < mx \<and> nl = int ((ls @ [65535]) ! nat n) \<and> (nl = 0 \<longrightarrow> mx = 138 \<and> mn = 3) \<and>
          (nl \<noteq> 0 \<and> nl = pl \<longrightarrow> mx = 6 \<and> mn = 3) \<and> (nl \<noteq> 0 \<and> nl \<noteq> pl \<longrightarrow> mx = 7 \<and> mn = 4)"
        using ri unfolding q(3) rle_inv_def case_prod_conv by blast
      have R4: "mx \<le> 138 \<and> mn \<le> mx \<and> 3 \<le> mn \<and> (nl \<noteq> 0 \<and> nl \<noteq> pl \<longrightarrow> mn = 4)"
        using RI by (cases "nl = 0"; cases "nl = pl") auto
      have R: "0 \<le> cc" "cc < mx" "nl = int (g ! nat n)" "mx \<le> 138" "mn \<le> mx" "3 \<le> mn"
          "nl \<noteq> 0 \<and> nl \<noteq> pl \<longrightarrow> mn = 4"
        using RI R4 unfolding g_def by blast+
      have nl16: "0 \<le> nl" "nl < 16"
      proof -
        have "nat n < length ls"
          using q lg by simp
        then show "0 \<le> nl" "nl < 16"
          using R(3) sm unfolding g_def by (auto simp: nth_append)
      qed
      have ix: "unat (word_of_int tr + word_of_int n + 1 :: 32 signed word) = nat tr + Suc (nat n)"
      proof -
        have "(word_of_int tr + word_of_int n + 1 :: 32 signed word) = word_of_int (tr + n + 1)"
          by simp
        then show ?thesis
          using uw_small[of "tr + n + 1"] tb q by (simp add: nat_add_distrib)
      qed
      have rd: "uint (len_C (trees_'' t.[nat tr + Suc (nat n)])) = int (g ! Suc (nat n))"
        using gn[of "Suc (nat n)"] q bframe_sel(1)[OF q0(3)] by simp
      have n1: "nat (n + 1) = Suc (nat n)"
        using q by simp
      note RS = rle_it_Suc_eq[OF q(3)]
      have stepC: "J (cc + 1, mx, mn, n + 1, int (g ! Suc (nat n)), pl) t"
        if "cc + 1 < mx" "nl = int (g ! Suc (nat n))"
        unfolding J_def prod.case n1 using that q q0 RS
        by (intro conjI exI[of _ its]) (simp_all del: rle_it.simps)
      have trt: "tree_ok bt 952 t"
        using trb tree_ok_bframe[OF q0(3)] by simp
      have sub: "set (rle_emit (cc + 1) mn nl pl) \<subseteq> set (rle ls)" if "\<not> (cc + 1 < mx \<and> nl = int (g ! Suc (nat n)))"
      proof -
        have "rle_it g (Suc (nat n)) = ((0, fst (rle_lim nl (int (g ! Suc (nat n)))), snd (rle_lim nl (int (g ! Suc (nat n)))),
            int (g ! Suc (nat n)), nl), its @ rle_emit (cc + 1) mn nl pl)"
          unfolding RS if_not_P[OF that] ..
        moreover have "Suc (nat n) \<le> length ls"
          using q lg by simp
        then obtain zs where "snd (rle_it g (length ls)) = snd (rle_it g (Suc (nat n))) @ zs"
          using rle_it_prefix by blast
        ultimately show ?thesis
          unfolding rle_def g_def[symmetric] by auto
      qed
      have stepE: "J (0, mxv, mnv, n + 1, int (g ! Suc (nat n)), nl) t' \<and> 0 \<le> n \<and> n \<le> mxc"
        if "\<not> (cc + 1 < mx \<and> nl = int (g ! Suc (nat n)))" "(mxv, mnv) = rle_lim nl (int (g ! Suc (nat n)))"
          "bw_ok ((B0 @ concat (map (item_bits bt) its)) @ concat (map (item_bits bt) (rle_emit (cc + 1) mn nl pl))) t'"
          "bframe t t'" "omem_ok t'" for mxv mnv t'
      proof -
        have "rle_it g (nat (n + 1)) = ((0, mxv, mnv, int (g ! Suc (nat n)), nl), its @ rle_emit (cc + 1) mn nl pl)"
          unfolding n1 RS if_not_P[OF that(1)] using that(2) by (simp del: rle_it.simps add: prod_eq_iff)
        then show ?thesis
          unfolding J_def prod.case using q that(3,4,5) bframe_trans[OF q0(3) that(4)]
          by (intro conjI exI[of _ "its @ rle_emit (cc + 1) mn nl pl"]) (simp_all del: rle_it.simps)
      qed
      have SE: "st_emit (cc + 1) mn nl pl \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and>
          bw_ok ((B0 @ concat (map (item_bits bt) its)) @ concat (map (item_bits bt) (rle_emit (cc + 1) mn nl pl))) t' \<and>
          bframe t t' \<and> omem_ok t'\<rbrace>"
        if "\<not> (cc + 1 < mx \<and> nl = int (g ! Suc (nat n)))"
      proof (rule st_emit_correct[OF q0(2,4) trt lb])
        show "1 \<le> cc + 1" "cc + 1 \<le> 138" "0 \<le> nl" "nl < 16"
          using R nl16 by simp_all
        show "\<not> cc + 1 < mn \<longrightarrow> 3 \<le> cc + 1" "nl \<noteq> 0 \<and> nl \<noteq> pl \<and> \<not> cc + 1 < mn \<longrightarrow> 4 \<le> cc + 1"
          using R by auto
        show "\<forall>it \<in> set (rle_emit (cc + 1) mn nl pl). item_ok it \<and> bt ! fst it \<noteq> 0"
          using sub[OF that] vi it_ok by blast
      qed
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        unfolding ix rd
        subgoal using tb q by simp
        subgoal using tb q by simp
        subgoal using R by simp
        subgoal using R by (simp add: INT_MAX_def)
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF SE])
          subgoal using h by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
               using h apply (simp add: rle_lim_def)
              using h apply (auto simp: rle_lim_def)[1]
          using q by simp_all
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF SE])
          subgoal using h by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
               using h apply (simp add: rle_lim_def)
              using h apply (auto simp: rle_lim_def)[1]
          using q by simp_all
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF SE])
          subgoal using h by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
               using h apply (simp add: rle_lim_def)
              using h apply (auto simp: rle_lim_def)[1]
          using q by simp_all
        subgoal premises h by (rule stepC) (use h in simp_all)
        subgoal using q by simp
        subgoal premises h
          apply (rule runs_to_weaken[OF SE])
          subgoal using h by simp
          apply clarsimp
          apply runs_to_vcg
          apply (rule conjI)
           apply (rule stepE[THEN conjunct1])
               using h apply (simp add: rle_lim_def)
              using h apply (auto simp: rle_lim_def)[1]
          using q by simp_all
        done
    qed
    done
qed

theorem send_tree'_correct:
  fixes s :: lifted_globals and tr mxc :: int
  assumes tb: "0 \<le> tr" "0 \<le> mxc" "nat tr + nat mxc + 1 < 952"
    and sm: "\<forall>k \<le> nat mxc. unat (len_C (trees_'' s.[nat tr + k])) < 16"
    and g: "unat (len_C (trees_'' s.[nat tr + nat mxc + 1])) = 65535"
    and bw: "bw_ok B s" and m: "omem_ok s" and trb: "tree_ok bt 952 s" and lb: "length bt = 19"
  defines "ls \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[nat tr + k]))) [0..<Suc (nat mxc)]"
  assumes vi: "\<forall>it \<in> set (rle ls). bt ! fst it \<noteq> 0"
  shows "send_tree' tr mxc \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ concat (map (item_bits bt) (rle ls))) t \<and>
    bframe s t \<and> omem_ok t\<rbrace>"
proof -
  have sm': "\<forall>x \<in> set ls. x < 16"
    unfolding ls_def using sm by (auto simp del: upt_Suc)
  have l0: "ls ! 0 = unat (len_C (trees_'' s.[nat tr]))"
    unfolding ls_def by (simp del: upt_Suc)
  have u0: "uint (len_C (trees_'' s.[nat tr])) = int (unat (len_C (trees_'' s.[nat tr])))"
    by (rule uint_nat)
  have i0: "rle_it (ls @ [65535]) 0 = ((0, fst (rle_lim (- 1) (uint (len_C (trees_'' s.[nat tr])))),
      snd (rle_lim (- 1) (uint (len_C (trees_'' s.[nat tr])))), uint (len_C (trees_'' s.[nat tr])), - 1), [])"
    using l0 u0 by (simp add: nth_append ls_def del: upt_Suc)
  note L = send_loop[OF tb ls_def[THEN meta_eq_to_obj_eq] g sm' _ bw m trb lb vi]
  show ?thesis
    unfolding send_tree'_def st_emit_def[symmetric]
    apply runs_to_vcg
    subgoal using tb by simp
    subgoal using tb by simp
    subgoal premises h
      apply (rule runs_to_weaken[OF L[of 138 3 "uint (len_C (trees_'' s.[nat tr]))"]])
      subgoal using i0 h by (simp add: rle_lim_def)
      subgoal premises r for res tt
      proof -
        obtain v where rv: "res = Result v"
          using r by blast
        obtain a b c d e f where v: "v = (a, b, c, d, e, f)"
          by (cases v) auto
        show ?thesis
          unfolding rv v apply simp
          apply runs_to_vcg
          using r by simp
      qed
      done
    subgoal premises h
      apply (rule runs_to_weaken[OF L[of 7 4 "uint (len_C (trees_'' s.[nat tr]))"]])
      subgoal using i0 h by (simp add: rle_lim_def)
      subgoal premises r for res tt
      proof -
        obtain v where rv: "res = Result v"
          using r by blast
        obtain a b c d e f where v: "v = (a, b, c, d, e, f)"
          by (cases v) auto
        show ?thesis
          unfolding rv v apply simp
          apply runs_to_vcg
          using r by simp
      qed
      done
    done
qed

section \<open>The result of \<open>build_tree\<close> in one predicate\<close>

lemma ct_eq_len: "len_C_update (\<lambda>_. 0) x = len_C_update (\<lambda>_. 0) y \<Longrightarrow> len_C x = len_C y \<Longrightarrow> x = y"
  by (cases x, cases y) simp

lemma ct_eq_code: "code_C_update (\<lambda>_. 0) x = code_C_update (\<lambda>_. 0) y \<Longrightarrow> len_C x = len_C y"
  by (cases x, cases y) simp

lemma bt_erase_g [simp]: "bt_erase (g_erase y) = bt_erase y"
  by (simp add: bt_erase_def g_erase_def)

definition bt_res :: "lifted_globals \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bt_res s d mxc t \<longleftrightarrow> (let D = descs_'' s.[nat d]; tr = sint (dyn_tree_C D); E = sint (elems_C D);
     mx = nat (sint (max_length_C D));
     ls = map (\<lambda>k. unat (len_C (trees_'' t.[nat tr + k]))) [0..<Suc (nat mxc)] in
     0 \<le> mxc \<and> mxc < E \<and>
     bt_erase t = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mxc))) s) \<and>
     (\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' t.[i] = trees_'' s.[i]) \<and>
     (\<forall>k < nat E. nat mxc < k \<longrightarrow> len_C (trees_'' t.[nat tr + k]) = 0) \<and>
     kraft mx ls = 2 ^ mx \<and> (\<forall>x \<in> set ls. x \<le> mx) \<and> mx \<le> 15 \<and>
     (\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxc \<and> ls ! k \<noteq> 0) \<and>
     tree_ok ls tr t)"

theorem build_tree'_res:
  fixes s :: lifted_globals
  assumes ok: "descs_ok s" "0 \<le> d" "d < 3" and et: "etabs_ok s" and so: "static_ok s"
  shows "build_tree' d \<bullet> s \<lbrace>\<lambda>r t'. r = Result () \<and> (\<exists>mxc. bt_res s d mxc t') \<and> gbl_bnd s d t'\<rbrace>"
proof (rule runs_to_weaken[OF build_tree'_full[OF ok et so]])
  fix r t'
  assume "r = Result () \<and> (\<exists>mxc u t. bt_post s d mxc u \<and> gbl_post s d mxc u t \<and>
    codes_post (sint (dyn_tree_C (descs_'' s.[nat d]))) mxc t t') \<and> gbl_bnd s d t'"
  then obtain mxc u t where r: "r = Result ()" and B: "bt_post s d mxc u" and G: "gbl_post s d mxc u t"
      and C: "codes_post (sint (dyn_tree_C (descs_'' s.[nat d]))) mxc t t'" and Bn: "gbl_bnd s d t'"
    by (timed 20 \<open>blast\<close>)
  define D where "D = descs_'' s.[nat d]"
  define tr where "tr = sint (dyn_tree_C D)"
  define E where "E = sint (elems_C D)"
  define mx where "mx = nat (sint (max_length_C D))"
  note df = desc_facts[OF ok, folded D_def, folded tr_def E_def]
  define ls where "ls = map (\<lambda>k. unat (len_C (trees_'' t.[nat tr + k]))) [0..<Suc (nat mxc)]"
  note P = gbl_codes_pre[OF ok B G tr_def[unfolded D_def] mx_def[unfolded D_def] ls_def]
  obtain trs where C1: "t' = trees_''_update (\<lambda>_. trs) t"
      "\<forall>i < 991. code_C_update (\<lambda>_. 0) (trs.[i]) = code_C_update (\<lambda>_. 0) (trees_'' t.[i])"
      "\<forall>i < 991. (i < nat tr \<or> nat tr + nat mxc < i) \<longrightarrow> trs.[i] = trees_'' t.[i]"
      "\<forall>k \<le> nat mxc. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (trs.[nat tr + k]))"
    using C unfolding codes_post_def Let_def tr_def[unfolded D_def, symmetric] ls_def[symmetric] by (timed 20 \<open>blast\<close>)
  have lent: "len_C (trees_'' t'.[i]) = len_C (trees_'' t.[i])" if "i < 991" for i
    using ct_eq_code[OF C1(2)[rule_format, OF that]] unfolding C1(1) by (timed 20 \<open>simp\<close>)
  have B0: "0 \<le> mxc" "mxc < E" "bt_erase u = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mxc))) s)"
      "\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' u.[i] = trees_'' s.[i]"
    using B unfolding bt_post_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] by (timed 20 \<open>simp_all\<close>)
  obtain S nd T where A: "aforest (nat E) S nd [T] (map (hv u) [Suc (nat (sint (heap_max_'' u)))..<573]) (dad tr u)"
      "nat mxc \<in> S" "\<forall>x \<in> S. x \<le> nat mxc" "\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<in> S"
      "\<forall>k < nat E. k \<notin> S \<longrightarrow> len_C (trees_'' u.[nat tr + k]) = 0" "gb_post tr mx S T u t"
    using G unfolding gbl_post_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] mx_def[symmetric] by (timed 20 \<open>blast\<close>)
  note af = aforest_facts[OF A(1)]
  have Gg: "g_erase t = g_erase u"
    using A(6) unfolding gb_post_def by (elim conjE) assumption
  have Gfr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> len_C (trees_'' t.[i]) = len_C (trees_'' u.[i])"
    using A(6) unfolding gb_post_def by (elim conjE) assumption
  have cS: "card S \<le> nat E"
  proof -
    have "S \<subseteq> {..<nat E}"
      using af(5) by (timed 20 \<open>auto\<close>)
    then show ?thesis
      using card_mono[of "{..<nat E}" S] by (timed 20 \<open>simp\<close>)
  qed
  have ndb: "nd + 1 \<le> 2 * nat E"
  proof -
    have "1 + (nd - nat E) = card S"
      using af(7) by (timed 20 \<open>simp\<close>)
    then show ?thesis
      using af(6) cS by (timed 20 \<open>arith\<close>)
  qed
  have idsb: "\<forall>x \<in> set (ids T). x < nd"
    using af(2) by (timed 20 \<open>simp\<close>)
  have bte: "bt_erase t' = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mxc))) s)"
  proof -
    have "bt_erase t' = bt_erase t"
      unfolding C1(1) by (timed 20 \<open>simp\<close>)
    also have "\<dots> = bt_erase (g_erase t)"
      by (timed 20 \<open>simp\<close>)
    also have "\<dots> = bt_erase u"
      unfolding Gg by (timed 20 \<open>simp\<close>)
    finally show ?thesis
      using B0(3) by (timed 20 \<open>simp\<close>)
  qed
  have fr: "\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' t'.[i] = trees_'' s.[i]"
  proof (intro allI impI)
    fix i
    assume i: "i < 991" "i < nat tr \<or> nat tr + 2 * nat E \<le> i"
    have a: "trs.[i] = trees_'' t.[i]"
      using C1(3) i B0(1,2) by (timed 20 \<open>auto\<close>)
    have ni: "i \<notin> (\<lambda>x. nat tr + x) ` set (ids T)"
      using i idsb ndb by (timed 20 \<open>force\<close>)
    have b: "trees_'' t.[i] = trees_'' u.[i]"
    proof (rule ct_eq_len)
      show "len_C_update (\<lambda>_. 0) (trees_'' t.[i]) = len_C_update (\<lambda>_. 0) (trees_'' u.[i])"
        by (rule g_erase_trees[OF Gg i(1)])
      show "len_C (trees_'' t.[i]) = len_C (trees_'' u.[i])"
        using Gfr i(1) ni by (timed 20 \<open>simp\<close>)
    qed
    show "trees_'' t'.[i] = trees_'' s.[i]"
      unfolding C1(1) using a b B0(4) i by (timed 20 \<open>simp\<close>)
  qed
  have Sl: "set (lids T) = S" and nl: "set (nids T) = {nat E..<nd}"
    using af(3,4) by (timed 20 \<open>simp_all\<close>)
  have mE: "nat mxc < nat E"
    using B0(1,2) by (timed 20 \<open>simp\<close>)
  have trb: "nat tr + nat mxc < 991"
    using P(1,2,3) by (timed 20 \<open>simp add: nat_add_distrib[symmetric]\<close>)
  have ls': "map (\<lambda>k. unat (len_C (trees_'' t'.[nat tr + k]))) [0..<Suc (nat mxc)] = ls"
    unfolding ls_def using lent trb by (timed 20 \<open>simp del: upt_Suc\<close>)
  have z: "\<forall>k < nat E. nat mxc < k \<longrightarrow> len_C (trees_'' t'.[nat tr + k]) = 0"
  proof (intro allI impI)
    fix k
    assume k: "k < nat E" "nat mxc < k"
    then have kS: "k \<notin> S"
      using A(3) by (timed 20 \<open>auto\<close>)
    have "k \<notin> set (ids T)"
      using kS k(1) Sl nl ids_split[of T] by (timed 20 \<open>auto\<close>)
    then have ni: "nat tr + k \<notin> (\<lambda>x. nat tr + x) ` set (ids T)"
      by (timed 20 \<open>auto\<close>)
    have kb: "nat tr + k < 991"
      using k df(1,2) by (timed 20 \<open>linarith\<close>)
    show "len_C (trees_'' t'.[nat tr + k]) = 0"
      using lent[OF kb] Gfr kb ni A(5) k(1) kS by (timed 20 \<open>simp\<close>)
  qed
  have fq: "\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<le> nat mxc \<and> ls ! k \<noteq> 0"
    using A(3,4) P(9) by (timed 20 \<open>blast\<close>)
  have tok: "tree_ok ls tr t'"
    unfolding tree_ok_def
  proof (intro conjI allI impI)
    show "0 \<le> tr"
      using df(1) .
    show "nat tr + length ls \<le> 991"
      using trb unfolding ls_def by (timed 20 \<open>simp\<close>)
    fix n
    assume n: "n < length ls" "ls ! n \<noteq> 0"
    then have nm: "n \<le> nat mxc"
      unfolding ls_def by (timed 20 \<open>simp\<close>)
    have nb: "nat tr + n < 991"
      using nm trb by (timed 20 \<open>simp\<close>)
    show "ls ! n \<le> 15"
      using P(4,5) n(1) nth_mem by (timed 20 \<open>fastforce\<close>)
    show "unat (len_C (trees_'' t'.[nat tr + n])) = ls ! n"
      unfolding ls_def using lent[OF nb] nm by (timed 20 \<open>simp del: upt_Suc\<close>)
    show "code_ok ls n (code_C (trees_'' t'.[nat tr + n]))"
      unfolding C1(1) using C1(4) nm n(2) by (timed 20 \<open>simp\<close>)
  qed
  have "bt_res s d mxc t'"
    unfolding bt_res_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] mx_def[symmetric] ls'
    using B0(1,2) bte fr z P(6,4,5) fq tok by (intro conjI)
  then show "r = Result () \<and> (\<exists>mxc. bt_res s d mxc t') \<and> gbl_bnd s d t'"
    using r Bn by blast
qed

lemma bl_order_list: "map (\<lambda>i. unat (bl_order.[i])) [0..<19] = Deflate_Spec.border"
  unfolding upt19' by (simp add: bl_order_def Deflate_Spec.border_def arr_fupdate_same arr_fupdate_other)

lemma bl_order_nth: "k < 19 \<Longrightarrow> unat (bl_order.[k]) = Deflate_Spec.border ! k"
  using arg_cong[OF bl_order_list, of "\<lambda>xs. xs ! k"] by simp

lemma freq_foldl:
  assumes "\<forall>it \<in> set its. fst it < 39" "x < 39" "unat (freq_C (T.[952 + x])) + length its < 65536"
  shows "unat (freq_C ((foldl bl_inc T its).[952 + x])) = unat (freq_C (T.[952 + x])) + length (filter (\<lambda>it. fst it = x) its)"
  using assms
proof (induction its arbitrary: T)
  case Nil
  then show ?case by simp
next
  case (Cons it its)
  have f: "unat (freq_C ((bl_inc T it).[952 + x])) = unat (freq_C (T.[952 + x])) + (if fst it = x then 1 else 0)"
  proof (cases "fst it = x")
    case True
    have "unat (freq_C (T.[952 + x]) + 1) = unat (freq_C (T.[952 + x])) + unat (1 :: 16 word)"
      by (rule unat_add_lem[THEN iffD1]) (use Cons.prems(3) in simp)
    then show ?thesis
      unfolding bl_inc_def using True Cons.prems(2) by (simp add: fupdate_index)
  next
    case False
    then show ?thesis
      unfolding bl_inc_def using Cons.prems(1,2) by (simp add: fupdate_index)
  qed
  have "unat (freq_C ((bl_inc T it).[952 + x])) + length its < 65536"
    using f Cons.prems(3) by simp
  then show ?case
    using Cons.IH[of "bl_inc T it"] Cons.prems f by simp
qed

definition bl_max :: "(int, lifted_globals) res_monad" where
  "bl_max = finally (whileLoop (\<lambda>(max_blindex::int) s::lifted_globals. (3::int) \<le> max_blindex) (\<lambda>max_blindex::int. do { liftE (do { guard (\<lambda>_. uint (bl_order.[nat max_blindex]) < (39::int)); guard (\<lambda>_. max_blindex < (19::int)) }); condition (\<lambda>s::lifted_globals. uint (len_C (trees_'' s.[unat ((0x3B8::32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[nat max_blindex]))])) \<noteq> 0) (throw max_blindex) skip; return (max_blindex - 1) }) (18::int))"

lemma bl_max_correct:
  fixes s :: lifted_globals
  defines "bt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[952 + k]))) [0..<19]"
  assumes ex: "\<exists>k. 3 \<le> k \<and> k < 19 \<and> bt ! (Deflate_Spec.border ! k) \<noteq> 0"
  shows "bl_max \<bullet> s \<lbrace>\<lambda>r t. \<exists>mbi. r = Result mbi \<and> t = s \<and> 3 \<le> mbi \<and> mbi \<le> 18 \<and>
    bt ! (Deflate_Spec.border ! nat mbi) \<noteq> 0 \<and> (\<forall>k. nat mbi < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0)\<rbrace>"
proof -
  have bo: "Deflate_Spec.border ! k < 19" if "k < 19" for k
    using border_set border_facts(1) nth_mem[of k Deflate_Spec.border] that by (timed 20 \<open>auto\<close>)
  have ix: "unat ((0x3B8 :: 32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[k])) = 952 + Deflate_Spec.border ! k"
    if "k < 19" for k
  proof -
    have u: "UCAST(8 \<rightarrow> 32 signed) (bl_order.[k]) = of_nat (unat (bl_order.[k]))"
      by (timed 20 \<open>simp add: ucast_nat_def\<close>)
    have "((0x3B8 :: 32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[k])) = word_of_int (952 + int (Deflate_Spec.border ! k))"
      unfolding u bl_order_nth[OF that] by (timed 20 \<open>simp\<close>)
    then show ?thesis
      using uw_small[of "952 + int (Deflate_Spec.border ! k)"] bo[OF that] by (timed 20 \<open>simp add: nat_add_distrib\<close>)
  qed
  have bk: "uint (len_C (trees_'' s.[952 + Deflate_Spec.border ! k])) = int (bt ! (Deflate_Spec.border ! k))" if "k < 19" for k
  proof -
    have "uint (len_C (trees_'' s.[952 + Deflate_Spec.border ! k])) = int (unat (len_C (trees_'' s.[952 + Deflate_Spec.border ! k])))"
      by (timed 20 \<open>rule uint_nat\<close>)
    then show ?thesis
      unfolding bt_def using bo[OF that] by (timed 20 \<open>simp\<close>)
  qed
  have bl39: "uint (bl_order.[k]) < 39" if "k < 19" for k
  proof -
    have "uint (bl_order.[k]) = int (unat (bl_order.[k]))"
      by (timed 20 \<open>rule uint_nat\<close>)
    then show ?thesis
      using bl_order_nth[OF that] bo[OF that] by (timed 20 \<open>simp\<close>)
  qed
  define LI where "LI = (\<lambda>(r :: (int option, int) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>m. r = Result m \<longrightarrow> 2 \<le> m \<and> m \<le> 18 \<and> (\<forall>k. nat m < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0)) \<and>
    (\<forall>m. r = Exn m \<longrightarrow> 3 \<le> m \<and> m \<le> 18 \<and> bt ! (Deflate_Spec.border ! nat m) \<noteq> 0 \<and>
       (\<forall>k. nat m < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0)))"
  show ?thesis
    unfolding bl_max_def
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(m :: int, t :: lifted_globals). nat m)"])
    subgoal by (timed 20 \<open>simp\<close>)
    subgoal unfolding LI_def by (timed 20 \<open>simp\<close>)
    subgoal premises p for m t
    proof -
      have q: "m < 3" "2 \<le> m" "\<forall>k. nat m < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0"
        using p unfolding LI_def by (timed 20 \<open>auto\<close>)
      obtain k where k: "3 \<le> k" "k < 19" "bt ! (Deflate_Spec.border ! k) \<noteq> 0"
        using ex by (timed 20 \<open>blast\<close>)
      have "m = 2"
        using q(1,2) by (timed 20 \<open>simp\<close>)
      then have "nat m < k"
        using k(1) by (timed 20 \<open>simp\<close>)
      then have False
        using q(3)[rule_format, of k] k by (timed 20 \<open>simp\<close>)
      then show ?thesis
        by (rule FalseE)
    qed
    subgoal premises p for e t
      using p unfolding LI_def by (timed 20 \<open>auto\<close>)
    subgoal premises p for m t
    proof -
      have q: "3 \<le> m" "m \<le> 18" "\<forall>k. nat m < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0" "t = s"
        using p unfolding LI_def by (timed 20 \<open>auto\<close>)
      have m19: "nat m < 19"
        using q by (timed 20 \<open>simp\<close>)
      have i: "unat ((0x3B8 :: 32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[nat m])) = 952 + Deflate_Spec.border ! nat m"
        by (timed 20 \<open>rule ix[OF m19]\<close>)
      show ?thesis
        apply runs_to_vcg
        unfolding i q(4)
        subgoal by (rule bl39[OF m19])
        subgoal using q by simp
        subgoal premises h
        proof -
          have "bt ! (Deflate_Spec.border ! nat m) \<noteq> 0"
            using h bk[OF m19] by simp
          then show ?thesis
            unfolding LI_def using q by simp
        qed
        subgoal premises h
        proof -
          have z: "bt ! (Deflate_Spec.border ! nat m) = 0"
            using h bk[OF m19] by simp
          have "\<forall>k. nat (m - 1) < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0"
          proof (intro allI impI)
            fix k
            assume k: "nat (m - 1) < k \<and> k < 19"
            show "bt ! (Deflate_Spec.border ! k) = 0"
            proof (cases "k = nat m")
              case True
              then show ?thesis
                using z by simp
            next
              case False
              then have "nat m < k"
                using k q(1) by linarith
              then show ?thesis
                using q(3) k by blast
            qed
          qed
          then show ?thesis
            unfolding LI_def using q by simp
        qed
        subgoal using q by simp
        done
    qed
    done
qed

definition bbt_post :: "lifted_globals \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bbt_post s mbi mcB t \<longleftrightarrow> (let mcL = sint (max_code_C (descs_'' s.[0])); mcD = sint (max_code_C (descs_'' s.[1]));
     lt = map (\<lambda>k. unat (len_C (trees_'' s.[k]))) [0..<Suc (nat mcL)];
     dt = map (\<lambda>k. unat (len_C (trees_'' s.[573 + k]))) [0..<Suc (nat mcD)];
     bt = map (\<lambda>k. unat (len_C (trees_'' t.[952 + k]))) [0..<19] in
     3 \<le> mbi \<and> mbi \<le> 18 \<and> bt ! (Deflate_Spec.border ! nat mbi) \<noteq> 0 \<and>
     (\<forall>k. nat mbi < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0) \<and>
     (\<forall>x \<in> set bt. x \<le> 7) \<and> kraft 7 bt = 2 ^ 7 \<and> tree_ok bt 952 t \<and>
     (\<forall>it \<in> set (rle lt @ rle dt). bt ! fst it \<noteq> 0) \<and>
     (\<forall>i < 952. trees_'' t.[i] = (if i = nat mcL + 1 \<or> i = 573 + nat mcD + 1
        then len_C_update (\<lambda>_. 0xFFFF) (trees_'' s.[i]) else trees_'' s.[i])) \<and>
     bt_erase t = bt_erase (descs_''_update (fupdate 2 (max_code_C_update (\<lambda>_. word_of_int mcB))) s))"

lemma foldl_bl_inc_low: "i < 952 \<Longrightarrow> (foldl bl_inc T its).[i] = T.[i]"
proof (induction its arbitrary: T)
  case Nil
  then show ?case by simp
next
  case (Cons it its)
  have "(bl_inc T it).[i] = T.[i]"
    unfolding bl_inc_def using Cons.prems by (cases "952 + fst it < 991") (simp_all add: fupdate_def)
  then show ?case
    using Cons by simp
qed

lemma bt_erase_descs_upd: "bt_erase (descs_''_update f x) = descs_''_update f (bt_erase x)"
  by (simp add: bt_erase_def)

lemma code_ok_pad: "n < length xs \<Longrightarrow> code_ok (xs @ replicate k 0) n c = code_ok xs n c"
  unfolding code_ok_def by (simp add: code_bits_pad nth_append)

definition bbt_bnd :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bbt_bnd s t \<longleftrightarrow> (\<exists>V. opt_len_'' t = opt_len_'' s + word_of_int V \<and> static_len_'' t = static_len_'' s \<and>
     0 \<le> V \<and> V \<le> 34865071)"

theorem build_bl_tree'_correct:
  fixes s :: lifted_globals
  assumes ok: "descs_ok s" and et: "etabs_ok s"
    and mL: "0 \<le> sint (max_code_C (descs_'' s.[0]))" "sint (max_code_C (descs_'' s.[0])) < 286"
    and mD: "0 \<le> sint (max_code_C (descs_'' s.[1]))" "sint (max_code_C (descs_'' s.[1])) < 30"
    and lL: "\<forall>k \<le> nat (sint (max_code_C (descs_'' s.[0]))). unat (len_C (trees_'' s.[k])) < 16"
    and lD: "\<forall>k \<le> nat (sint (max_code_C (descs_'' s.[1]))). unat (len_C (trees_'' s.[573 + k])) < 16"
    and nzL: "\<exists>k \<le> nat (sint (max_code_C (descs_'' s.[0]))). unat (len_C (trees_'' s.[k])) \<noteq> 0"
    and bz: "\<forall>k < 19. freq_C (trees_'' s.[952 + k]) = 0" and so: "static_ok s"
  shows "build_bl_tree' \<bullet> s \<lbrace>\<lambda>r t. \<exists>mbi mcB. r = Result mbi \<and> bbt_post s mbi mcB t \<and> bbt_bnd s t\<rbrace>"
proof -
  define mcL where "mcL = sint (max_code_C (descs_'' s.[0]))"
  define mcD where "mcD = sint (max_code_C (descs_'' s.[1]))"
  define lt where "lt = map (\<lambda>k. unat (len_C (trees_'' s.[k]))) [0..<Suc (nat mcL)]"
  define dt where "dt = map (\<lambda>k. unat (len_C (trees_'' s.[573 + k]))) [0..<Suc (nat mcD)]"
  have smL: "\<forall>x \<in> set lt. x < 16" and smD: "\<forall>x \<in> set dt. x < 16"
    unfolding lt_def dt_def mcL_def[symmetric] mcD_def[symmetric] using lL lD
    unfolding mcL_def[symmetric] mcD_def[symmetric] by (auto simp del: upt_Suc)
  define T1 where "T1 = foldl bl_inc (fupdate (nat mcL + 1) (len_C_update (\<lambda>_. 0xFFFF)) (trees_'' s)) (rle lt)"
  define s1 where "s1 = trees_''_update (\<lambda>_. T1) s"
  have SC1: "scan_tree' 0 mcL \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> t = s1\<rbrace>"
  proof -
    have e: "map (\<lambda>k. unat (len_C (trees_'' s.[nat 0 + k]))) [0..<Suc (nat mcL)] = lt"
      unfolding lt_def by simp
    show ?thesis
      using scan_tree'_correct[of 0 mcL s] mL lL unfolding mcL_def[symmetric] e s1_def T1_def by simp
  qed
  have lenT1: "len_C (T1.[i]) = len_C (trees_'' s.[i])" if "i < 991" "i \<noteq> nat mcL + 1" for i
  proof -
    have "nat mcL + 1 < 991"
      using mL[folded mcL_def] by simp
    then show ?thesis
      unfolding T1_def using that len_foldl_bl_inc[OF that(1)] by (simp add: fupdate_index)
  qed
  have dt1: "map (\<lambda>k. unat (len_C (trees_'' s1.[nat 573 + k]))) [0..<Suc (nat mcD)] = dt"
    unfolding dt_def s1_def using lenT1 mL mD unfolding mcL_def[symmetric] mcD_def[symmetric] by (simp del: upt_Suc)
  define T2 where "T2 = foldl bl_inc (fupdate (573 + nat mcD + 1) (len_C_update (\<lambda>_. 0xFFFF)) T1) (rle dt)"
  define s2 where "s2 = trees_''_update (\<lambda>_. T2) s"
  have SC2: "scan_tree' 573 mcD \<bullet> s1 \<lbrace>\<lambda>r t. r = Result () \<and> t = s2\<rbrace>"
  proof -
    have l: "\<forall>k \<le> nat mcD. unat (len_C (trees_'' s1.[nat 573 + k])) < 16"
    proof (intro allI impI)
      fix k
      assume k: "k \<le> nat mcD"
      have "573 + k < 991" "573 + k \<noteq> nat mcL + 1"
        using k mL mD unfolding mcL_def[symmetric] mcD_def[symmetric] by simp_all
      then show "unat (len_C (trees_'' s1.[nat 573 + k])) < 16"
        unfolding s1_def using lenT1 lD k unfolding mcD_def[symmetric] by simp
    qed
    have tb: "0 \<le> (573 :: int)" "0 \<le> mcD" "nat 573 + nat mcD + 1 < 952"
      using mD[folded mcD_def] by simp_all
    note S = scan_tree'_correct[of 573 mcD s1, unfolded dt1, OF tb l]
    show ?thesis
      by (rule runs_to_weaken[OF S]) (simp add: s2_def T2_def s1_def)
  qed
  have md1: "sint (max_code_C (descs_'' s1.[Suc 0])) = mcD"
    unfolding s1_def mcD_def by simp
  have ok2: "descs_ok s2" "0 \<le> (2 :: int)" "(2 :: int) < 3"
    using ok unfolding s2_def descs_ok_def by simp_all
  have et2: "etabs_ok s2"
    by (rule etabs_ok_cong[THEN iffD2, OF _ _ et]) (simp_all add: s2_def)
  have so2: "static_ok s2"
  proof -
    have e: "trees_'' s2.[i] = trees_'' s.[i]" if "634 \<le> i" "i < 952" for i
    proof -
      have a: "T2.[i] = (fupdate (573 + nat mcD + 1) (len_C_update (\<lambda>_. 0xFFFF)) T1).[i]"
        unfolding T2_def using foldl_bl_inc_low[OF that(2)] .
      have b: "T1.[i] = (fupdate (nat mcL + 1) (len_C_update (\<lambda>_. 0xFFFF)) (trees_'' s)).[i]"
        unfolding T1_def using foldl_bl_inc_low[OF that(2)] .
      have c: "573 + nat mcD + 1 < 634" "nat mcL + 1 < 634"
        using mL mD unfolding mcL_def[symmetric] mcD_def[symmetric] by simp_all
      show ?thesis
        unfolding s2_def using a b c that by (simp add: fupdate_index)
    qed
    show ?thesis
      using so e unfolding static_ok_def by simp
  qed
  show ?thesis
    unfolding build_bl_tree'_def bl_max_def[symmetric]
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF SC1[unfolded mcL_def]])
    apply clarsimp
    apply runs_to_vcg
    unfolding md1
    apply (rule runs_to_weaken[OF SC2])
    apply clarsimp
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF build_tree'_res[OF ok2 et2 so2]])
    subgoal premises p for r t3
    proof -
      obtain mcB where r: "r = Result ()" and BR: "bt_res s2 2 mcB t3" and Bn: "gbl_bnd s2 2 t3"
        using p by blast
      have bnd_upd: "bbt_bnd s (opt_len_''_update f t3)"
        if "f (opt_len_'' t3) = opt_len_'' t3 + word_of_int (3 * (mbi + 1) + 14)" "3 \<le> mbi" "mbi \<le> 18" for f mbi
      proof -
        obtain V W where v: "opt_len_'' t3 = opt_len_'' s2 + word_of_int V" "static_len_'' t3 = static_len_'' s2 + word_of_int W"
            "0 \<le> V" "V \<le> 1835000 * 19" "W = 0"
          using Bn ok2(1) unfolding gbl_bnd_def Let_def descs_ok_def by auto
        show ?thesis
          unfolding bbt_bnd_def
          by (rule exI[of _ "V + (3 * (mbi + 1) + 14)"]) (use v that in \<open>simp add: s2_def of_int_add\<close>)
      qed
      have dd: "sint (dyn_tree_C (descs_'' s2.[nat 2])) = 952" "sint (elems_C (descs_'' s2.[nat 2])) = 19"
          "nat (sint (max_length_C (descs_'' s2.[nat 2]))) = 7"
        using ok2(1) unfolding descs_ok_def by simp_all
      define lsB where "lsB = map (\<lambda>k. unat (len_C (trees_'' t3.[nat 952 + k]))) [0..<Suc (nat mcB)]"
      have B: "0 \<le> mcB" "mcB < 19"
          "bt_erase t3 = bt_erase (descs_''_update (fupdate (nat 2) (max_code_C_update (\<lambda>_. word_of_int mcB))) s2)"
          "\<forall>i < 991. (i < nat 952 \<or> nat 952 + 2 * nat 19 \<le> i) \<longrightarrow> trees_'' t3.[i] = trees_'' s2.[i]"
          "\<forall>k < nat 19. nat mcB < k \<longrightarrow> len_C (trees_'' t3.[nat 952 + k]) = 0"
          "kraft 7 lsB = 2 ^ 7" "\<forall>x \<in> set lsB. x \<le> 7"
          "\<forall>k < nat 19. freq_C (trees_'' s2.[nat 952 + k]) \<noteq> 0 \<longrightarrow> k \<le> nat mcB \<and> lsB ! k \<noteq> 0"
          "tree_ok lsB 952 t3"
        using BR unfolding bt_res_def Let_def dd lsB_def[symmetric] by blast+
      have lsBl: "length lsB = Suc (nat mcB)"
        unfolding lsB_def by simp
      define bt where "bt = map (\<lambda>k. unat (len_C (trees_'' t3.[952 + k]))) [0..<19]"
      have btn: "bt ! k = (if k \<le> nat mcB then lsB ! k else 0)" if "k < 19" for k
      proof (cases "k \<le> nat mcB")
        case True
        then show ?thesis
          unfolding bt_def lsB_def using that by (simp del: upt_Suc)
      next
        case False
        then show ?thesis
          unfolding bt_def using that B(5) by simp
      qed
      have btp: "bt = lsB @ replicate (18 - nat mcB) 0"
      proof (rule nth_equalityI)
        show "length bt = length (lsB @ replicate (18 - nat mcB) 0)"
          unfolding bt_def using lsBl B(2) by simp
        fix k
        assume "k < length bt"
        then have k: "k < 19"
          unfolding bt_def by simp
        show "bt ! k = (lsB @ replicate (18 - nat mcB) 0) ! k"
          using btn[OF k] lsBl k by (simp add: nth_append)
      qed
      have bt7: "\<forall>x \<in> set bt. x \<le> 7"
        unfolding btp using B(7) by auto
      have btk: "kraft 7 bt = 2 ^ 7"
        unfolding btp kraft_pad by (rule B(6))
      have tob: "tree_ok bt 952 t3"
        unfolding tree_ok_def
      proof (intro conjI allI impI)
        have T: "0 \<le> (952 :: int)" "nat 952 + length lsB \<le> 991"
            "\<forall>n < length lsB. lsB ! n \<noteq> 0 \<longrightarrow> lsB ! n \<le> 15 \<and> unat (len_C (trees_'' t3.[nat 952 + n])) = lsB ! n \<and>
              code_ok lsB n (code_C (trees_'' t3.[nat 952 + n]))"
          using B(9) unfolding tree_ok_def by blast+
        show "0 \<le> (952 :: int)" "nat 952 + length bt \<le> 991"
          unfolding bt_def by simp_all
        fix n
        assume n: "n < length bt" "bt ! n \<noteq> 0"
        then have n19: "n < 19"
          unfolding bt_def by simp
        then have nm: "n \<le> nat mcB" "bt ! n = lsB ! n"
          using btn[OF n19] n(2) by (auto split: if_splits)
        have nl: "n < length lsB"
          using nm lsBl by simp
        show "bt ! n \<le> 15" "unat (len_C (trees_'' t3.[nat 952 + n])) = bt ! n"
            "code_ok bt n (code_C (trees_'' t3.[nat 952 + n]))"
          using T(3)[rule_format, OF nl] nm n(2) code_ok_pad[OF nl] unfolding btp by simp_all
      qed
      have iok: "\<forall>it \<in> set (rle lt @ rle dt). fst it < 19"
        using rle_facts(2)[OF smL] rle_facts(2)[OF smD] by (auto simp: item_ok_def)
      have lL: "length (rle lt) \<le> 286" and lD: "length (rle dt) \<le> 30"
        using length_rle[OF smL] length_rle[OF smD] mL[folded mcL_def] mD[folded mcD_def]
        unfolding lt_def dt_def by simp_all
      have gL: "nat mcL + 1 < 952" and gD: "573 + nat mcD + 1 < 952"
        using mL[folded mcL_def] mD[folded mcD_def] by simp_all
      have fq: "freq_C (trees_'' s2.[952 + fst it]) \<noteq> 0" if "it \<in> set (rle lt @ rle dt)" for it
      proof -
        define x where "x = fst it"
        have x: "x < 19"
          using iok that unfolding x_def by blast
        have il: "\<forall>it \<in> set (rle lt). fst it < 39"
        proof
          fix it
          assume "it \<in> set (rle lt)"
          then have "fst it < 19"
            using iok by simp
          then show "fst it < 39"
            by simp
        qed
        have id: "\<forall>it \<in> set (rle dt). fst it < 39"
        proof
          fix it
          assume "it \<in> set (rle dt)"
          then have "fst it < 19"
            using iok by simp
          then show "fst it < 39"
            by simp
        qed
        have f0: "unat (freq_C ((fupdate (nat mcL + 1) (len_C_update (\<lambda>_. 0xFFFF)) (trees_'' s)).[952 + x])) = 0"
          using bz x gL by (simp add: fupdate_index)
        have f1: "unat (freq_C (T1.[952 + x])) = length (filter (\<lambda>it. fst it = x) (rle lt))"
          unfolding T1_def using freq_foldl[OF il, of x] f0 lL x by simp
        have f1': "unat (freq_C ((fupdate (573 + nat mcD + 1) (len_C_update (\<lambda>_. 0xFFFF)) T1).[952 + x])) =
            length (filter (\<lambda>it. fst it = x) (rle lt))"
          using f1 x gD by (simp add: fupdate_index)
        have lf: "length (filter (\<lambda>it. fst it = x) (rle lt)) \<le> 286"
          using length_filter_le[of _ "rle lt"] lL by (meson order.trans)
        have f2: "unat (freq_C (T2.[952 + x])) = length (filter (\<lambda>it. fst it = x) (rle lt)) + length (filter (\<lambda>it. fst it = x) (rle dt))"
          unfolding T2_def using freq_foldl[OF id, of x] f1' lf lD x by simp
        have "0 < length (filter (\<lambda>it. fst it = x) (rle lt)) + length (filter (\<lambda>it. fst it = x) (rle dt))"
          using that unfolding x_def by (auto simp: filter_empty_conv length_greater_0_conv[symmetric] simp del: length_greater_0_conv)
        then show ?thesis
          using f2 unfolding x_def s2_def by (auto simp del: unat_eq_zero)
      qed
      have itnz: "\<forall>it \<in> set (rle lt @ rle dt). bt ! fst it \<noteq> 0"
      proof
        fix it
        assume it: "it \<in> set (rle lt @ rle dt)"
        have x: "fst it < 19"
          using iok it by blast
        have "fst it \<le> nat mcB \<and> lsB ! fst it \<noteq> 0"
          using B(8) fq[OF it] x by simp
        then show "bt ! fst it \<noteq> 0"
          using btn[OF x] by simp
      qed
      have nzL': "\<exists>v \<in> set lt. v \<noteq> 0"
        using nzL unfolding lt_def mcL_def[symmetric] by (auto simp del: upt_Suc)
      obtain x rr where xr: "0 < x" "x < 16" "(x, rr) \<in> set (rle lt)"
        using rle_has_lit[OF smL nzL'] unfolding has_lit_def by blast
      have "(x, rr) \<in> set (rle lt @ rle dt)"
        using xr(3) by simp
      then have bx: "bt ! x \<noteq> 0"
        using bspec[OF itnz] by fastforce
      have "x \<in> set Deflate_Spec.border"
        using border_set xr(2) by simp
      then obtain kx where kx0: "kx < length Deflate_Spec.border" "Deflate_Spec.border ! kx = x"
        by (auto simp: in_set_conv_nth)
      have kx: "kx < 19" "Deflate_Spec.border ! kx = x"
        using kx0 border_facts(1) by simp_all
      have k3: "3 \<le> kx"
      proof (rule ccontr)
        assume "\<not> 3 \<le> kx"
        then have "kx = 0 \<or> kx = 1 \<or> kx = 2"
          by auto
        then show False
          using kx(2) xr(2) by (auto simp: Deflate_Spec.border_def)
      qed
      have ex: "\<exists>k. 3 \<le> k \<and> k < 19 \<and> bt ! (Deflate_Spec.border ! k) \<noteq> 0"
        using k3 kx bx by blast
      have trf: "\<forall>i < 952. trees_'' t3.[i] = (if i = nat mcL + 1 \<or> i = 573 + nat mcD + 1
          then len_C_update (\<lambda>_. 0xFFFF) (trees_'' s.[i]) else trees_'' s.[i])"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 952"
        have a: "trees_'' t3.[i] = T2.[i]"
          using B(4) i unfolding s2_def by simp
        have b: "T2.[i] = (fupdate (573 + nat mcD + 1) (len_C_update (\<lambda>_. 0xFFFF)) T1).[i]"
          unfolding T2_def using foldl_bl_inc_low[OF i] .
        have c: "T1.[i] = (fupdate (nat mcL + 1) (len_C_update (\<lambda>_. 0xFFFF)) (trees_'' s)).[i]"
          unfolding T1_def using foldl_bl_inc_low[OF i] .
        have ne: "nat mcL + 1 \<noteq> 573 + nat mcD + 1"
          using mL[folded mcL_def] by simp
        show "trees_'' t3.[i] = (if i = nat mcL + 1 \<or> i = 573 + nat mcD + 1
          then len_C_update (\<lambda>_. 0xFFFF) (trees_'' s.[i]) else trees_'' s.[i])"
          unfolding a b using c i gL gD ne by (auto simp: fupdate_index)
      qed
      have bte: "bt_erase t3 = bt_erase (descs_''_update (fupdate 2 (max_code_C_update (\<lambda>_. word_of_int mcB))) s)"
        using B(3) unfolding s2_def by (simp add: bt_erase_descs_upd)
      have post: "bbt_post s mbi mcB (opt_len_''_update f t3)"
        if Q: "3 \<le> mbi" "mbi \<le> 18" "bt ! (Deflate_Spec.border ! nat mbi) \<noteq> 0"
          "\<forall>k. nat mbi < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0" for mbi f
      proof -
        have b4: "map (\<lambda>k. unat (len_C (trees_'' (opt_len_''_update f t3).[952 + k]))) [0..<19] = bt"
          unfolding bt_def by simp
        have to4: "tree_ok bt 952 (opt_len_''_update f t3)"
          using tob unfolding tree_ok_def by simp
        have tr4: "\<forall>i < 952. trees_'' (opt_len_''_update f t3).[i] = (if i = nat mcL + 1 \<or> i = 573 + nat mcD + 1
            then len_C_update (\<lambda>_. 0xFFFF) (trees_'' s.[i]) else trees_'' s.[i])"
          using trf by simp
        have be4: "bt_erase (opt_len_''_update f t3) = bt_erase (descs_''_update (fupdate 2 (max_code_C_update (\<lambda>_. word_of_int mcB))) s)"
          using bte by (simp add: bt_erase_def)
        show ?thesis
          unfolding bbt_post_def Let_def mcL_def[symmetric] mcD_def[symmetric] lt_def[symmetric] dt_def[symmetric] b4
          by (intro conjI Q bt7 btk to4 itnz tr4 be4)
      qed
      show ?thesis
        unfolding r apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF bl_max_correct[of t3, folded bt_def, OF ex]])
        subgoal premises q for res t4
        proof -
          obtain mbi where Q: "res = Result mbi" "t4 = t3" "3 \<le> mbi" "mbi \<le> 18"
              "bt ! (Deflate_Spec.border ! nat mbi) \<noteq> 0"
              "\<forall>k. nat mbi < k \<and> k < 19 \<longrightarrow> bt ! (Deflate_Spec.border ! k) = 0"
            using q by blast
          show ?thesis
            unfolding Q(1,2) apply simp
            apply runs_to_vcg
                  using Q(3,4) apply (simp_all add: INT_MAX_def)
            apply (rule exI[of _ mcB])
             apply (rule post[OF Q(3,4,5,6)])
            apply (rule bnd_upd[OF _ Q(3,4)])
            using Q(3,4) ulg_scast_wi[of "17 + 3 * mbi"] by (simp add: INT_MAX_def)
        qed
        done
    qed
    done
qed

theorem send_all_trees'_correct:
  fixes s :: lifted_globals and lc dc blc :: int
  defines "lt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[k]))) [0..<nat lc]"
    and "dt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[573 + k]))) [0..<nat dc]"
    and "bt \<equiv> map (\<lambda>k. unat (len_C (trees_'' s.[952 + k]))) [0..<19]"
  assumes lc: "257 \<le> lc" "lc \<le> 286" and dc: "1 \<le> dc" "dc \<le> 30" and blc: "4 \<le> blc" "blc \<le> 19"
    and lL: "\<forall>x \<in> set lt. x < 16" and lD: "\<forall>x \<in> set dt. x < 16"
    and gL: "unat (len_C (trees_'' s.[nat lc])) = 65535" and gD: "unat (len_C (trees_'' s.[573 + nat dc])) = 65535"
    and b8: "\<forall>x \<in> set bt. x < 8" and trb: "tree_ok bt 952 s"
    and vi: "\<forall>it \<in> set (rle lt @ rle dt). bt ! fst it \<noteq> 0"
    and bw: "bw_ok B s" and m: "omem_ok s"
  shows "send_all_trees' lc dc blc \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    bw_ok (B @ dyn_bits (nat blc) bt lt dt (rle lt @ rle dt)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  have lb: "length bt = 19"
    unfolding bt_def by simp
  have bo: "Deflate_Spec.border ! k < 19" if "k < 19" for k
    using border_set border_facts(1) nth_mem[of k Deflate_Spec.border] that by auto
  have rk: "uint (len_C (trees_'' w.[unat ((0x3B8 :: 32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[k]))])) =
      int (bt ! (Deflate_Spec.border ! k))" if "k < 19" "trees_'' w = trees_'' s" for k w
  proof -
    have u: "UCAST(8 \<rightarrow> 32 signed) (bl_order.[k]) = of_nat (unat (bl_order.[k]))"
      by (simp add: ucast_nat_def)
    have "((0x3B8 :: 32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[k])) = word_of_int (952 + int (Deflate_Spec.border ! k))"
      unfolding u bl_order_nth[OF that(1)] by simp
    then have ix: "unat ((0x3B8 :: 32 signed word) + UCAST(8 \<rightarrow> 32 signed) (bl_order.[k])) = 952 + Deflate_Spec.border ! k"
      using uw_small[of "952 + int (Deflate_Spec.border ! k)"] bo[OF that(1)] by (simp add: nat_add_distrib)
    have "uint (len_C (trees_'' s.[952 + Deflate_Spec.border ! k])) = int (unat (len_C (trees_'' s.[952 + Deflate_Spec.border ! k])))"
      by (rule uint_nat)
    then show ?thesis
      unfolding ix that(2) bt_def using bo[OF that(1)] by simp
  qed
  have bl39: "uint (bl_order.[k]) < 39" if "k < 19" for k
  proof -
    have "uint (bl_order.[k]) = int (unat (bl_order.[k]))"
      by (rule uint_nat)
    then show ?thesis
      using bl_order_nth[OF that] bo[OF that] by simp
  qed
  show ?thesis
    unfolding send_all_trees'_def
    apply runs_to_vcg
      using lc apply simp
     using lc apply simp
    apply (rule runs_to_weaken[OF send_bits'_correct[OF bw m]])
        using lc apply simp_all
    subgoal premises p1 for t1
    proof -
      have p1': "bw_ok (B @ lsb_bits 5 (nat (lc - 257))) t1" "bframe s t1" "omem_ok t1"
        using p1 by simp_all
      show ?thesis
        apply runs_to_vcg
          using dc apply (simp add: INT_MAX_def)
         using dc apply (simp add: INT_MAX_def)
        apply (rule runs_to_weaken[OF send_bits'_correct[OF p1'(1,3)]])
            using dc apply simp_all
        subgoal premises p2 for t2
        proof -
          have p2': "bw_ok ((B @ lsb_bits 5 (nat (lc - 257))) @ lsb_bits 5 (nat (dc - 1))) t2" "bframe s t2" "omem_ok t2"
            using p2 p1'(2) bframe_trans by auto
          show ?thesis
            apply runs_to_vcg
              using blc apply simp
             using blc apply simp
            apply (rule runs_to_weaken[OF send_bits'_correct[OF p2'(1,3)]])
                using blc apply simp_all
            subgoal premises p3 for t3
            proof -
              define B3 where "B3 = ((B @ lsb_bits 5 (nat (lc - 257))) @ lsb_bits 5 (nat (dc - 1))) @ lsb_bits 4 (nat (blc - 4))"
              have p3': "bw_ok B3 t3" "bframe s t3" "omem_ok t3"
                using p3 p2'(2) bframe_trans unfolding B3_def by auto
              define I where "I = (\<lambda>(rank :: int) (w :: lifted_globals). 0 \<le> rank \<and> rank \<le> blc \<and>
                bw_ok (B3 @ concat (map (\<lambda>k. lsb_bits 3 (bt ! (Deflate_Spec.border ! k))) [0..<nat rank])) w \<and>
                bframe s w \<and> omem_ok w)"
              show ?thesis
                apply runs_to_vcg
                apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(rank :: int, w :: lifted_globals). nat (blc - rank))"])
                subgoal by simp
                subgoal unfolding I_def using p3' blc by simp
                prefer 2
                subgoal premises q for rank w
                proof -
                  have q': "0 \<le> rank" "rank < blc"
                      "bw_ok (B3 @ concat (map (\<lambda>k. lsb_bits 3 (bt ! (Deflate_Spec.border ! k))) [0..<nat rank])) w"
                      "bframe s w" "omem_ok w"
                    using q unfolding I_def by simp_all
                  have r19: "nat rank < 19"
                    using q' blc by simp
                  have tw: "trees_'' w = trees_'' s"
                    using bframe_sel(1)[OF q'(4)] .
                  have bv: "bt ! (Deflate_Spec.border ! nat rank) < 8"
                    using b8 bo[OF r19] lb by simp
                  show ?thesis
                    apply runs_to_vcg
                       using bl39[OF r19] apply simp
                      using r19 apply simp
                     using q' apply simp
                    unfolding rk[OF r19 tw]
                    apply (rule runs_to_weaken[OF send_bits'_correct[OF q'(3,5)]])
                        using bv apply simp_all
                    subgoal premises z for w'
                    proof -
                      have "nat (rank + 1) = Suc (nat rank)"
                        using q' by simp
                      then show ?thesis
                        unfolding I_def using z q' bframe_trans[OF q'(4)] by simp
                    qed
                    done
                qed
                subgoal premises q for rank w
                proof -
                  have q': "rank = blc"
                      "bw_ok (B3 @ concat (map (\<lambda>k. lsb_bits 3 (bt ! (Deflate_Spec.border ! k))) [0..<nat blc])) w"
                      "bframe s w" "omem_ok w"
                    using q unfolding I_def by auto
                  define B4 where "B4 = B3 @ concat (map (\<lambda>k. lsb_bits 3 (bt ! (Deflate_Spec.border ! k))) [0..<nat blc])"
                  have tw: "trees_'' w = trees_'' s"
                    using bframe_sel(1)[OF q'(3)] .
                  have trw: "tree_ok bt 952 w"
                    using trb tree_ok_bframe[OF q'(3)] by simp
                  have lw: "map (\<lambda>k. unat (len_C (trees_'' w.[nat 0 + k]))) [0..<Suc (nat (lc - 1))] = lt"
                  proof -
                    have "Suc (nat (lc - 1)) = nat lc"
                      using lc by simp
                    then show ?thesis
                      unfolding lt_def tw by simp
                  qed
                  have tbL: "0 \<le> (0 :: int)" "0 \<le> lc - 1" "nat 0 + nat (lc - 1) + 1 < 952"
                    using lc by simp_all
                  have smL: "\<forall>k \<le> nat (lc - 1). unat (len_C (trees_'' w.[nat 0 + k])) < 16"
                    using lL unfolding lt_def tw using lc by (auto simp del: upt_Suc)
                  have gL': "unat (len_C (trees_'' w.[nat 0 + nat (lc - 1) + 1])) = 65535"
                  proof -
                    have "nat 0 + nat (lc - 1) + 1 = nat lc"
                      using lc by simp
                    then show ?thesis
                      unfolding tw using gL by simp
                  qed
                  have viL: "\<forall>it \<in> set (rle lt). bt ! fst it \<noteq> 0"
                    using vi by simp
                  note S1 = send_tree'_correct[of 0 "lc - 1" w, unfolded lw, OF tbL smL gL' q'(2)[folded B4_def] q'(4) trw lb viL]
                  show ?thesis
                    apply simp
                    apply runs_to_vcg
                     using lc apply (simp add: INT_MAX_def)
                    apply (rule runs_to_weaken[OF S1])
                    subgoal premises z for res t6
                    proof -
                      have z': "res = Result ()" "bw_ok (B4 @ concat (map (item_bits bt) (rle lt))) t6" "bframe w t6" "omem_ok t6"
                        using z by simp_all
                      have t6: "trees_'' t6 = trees_'' s"
                        using bframe_sel(1)[OF z'(3)] tw by simp
                      have tr6: "tree_ok bt 952 t6"
                        using trw tree_ok_bframe[OF z'(3)] by simp
                      have ld: "map (\<lambda>k. unat (len_C (trees_'' t6.[nat 573 + k]))) [0..<Suc (nat (dc - 1))] = dt"
                      proof -
                        have "Suc (nat (dc - 1)) = nat dc"
                          using dc by simp
                        then show ?thesis
                          unfolding dt_def t6 by simp
                      qed
                      have tbD: "0 \<le> (573 :: int)" "0 \<le> dc - 1" "nat 573 + nat (dc - 1) + 1 < 952"
                        using dc by simp_all
                      have smD: "\<forall>k \<le> nat (dc - 1). unat (len_C (trees_'' t6.[nat 573 + k])) < 16"
                        using lD unfolding dt_def t6 using dc by (auto simp del: upt_Suc)
                      have gD': "unat (len_C (trees_'' t6.[nat 573 + nat (dc - 1) + 1])) = 65535"
                      proof -
                        have e: "nat 573 + nat (dc - 1) + 1 = 573 + nat dc"
                          using dc by simp
                        show ?thesis
                          unfolding t6 e using gD .
                      qed
                      have viD: "\<forall>it \<in> set (rle dt). bt ! fst it \<noteq> 0"
                        using vi by simp
                      note S2 = send_tree'_correct[of 573 "dc - 1" t6, unfolded ld, OF tbD smD gD' z'(2) z'(4) tr6 lb viD]
                      have dyn: "B @ dyn_bits (nat blc) bt lt dt (rle lt @ rle dt) =
                          (B4 @ concat (map (item_bits bt) (rle lt))) @ concat (map (item_bits bt) (rle dt))"
                      proof -
                        have "length lt = nat lc" "length dt = nat dc"
                          unfolding lt_def dt_def by simp_all
                        moreover have "nat lc - 257 = nat (lc - 257)" "nat dc - 1 = nat (dc - 1)" "nat blc - 4 = nat (blc - 4)"
                          using lc dc blc by simp_all
                        ultimately show ?thesis
                          unfolding B4_def B3_def dyn_bits_def cl_bits_def by simp
                      qed
                      show ?thesis
                        unfolding z'(1) apply simp
                        apply (rule runs_to_weaken[OF S2])
                        using dyn bframe_trans[OF q'(3) z'(3)] bframe_trans by auto
                    qed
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

end

end
