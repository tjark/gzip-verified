theory Zip_Build_Tree
  imports Zip_Build_Forest
begin

context gzip_core_global_addresses
begin

lemma desc_facts:
  assumes "descs_ok s" "0 \<le> d" "d < 3"
  defines "D \<equiv> descs_'' s.[nat d]"
  shows "0 \<le> sint (dyn_tree_C D)" "sint (dyn_tree_C D) + 2 * sint (elems_C D) \<le> 992"
    "3 \<le> sint (elems_C D)" "sint (elems_C D) \<le> 286" "1 \<le> sint (max_length_C D)" "sint (max_length_C D) \<le> 15"
    "sint (elems_C D) \<le> 2 ^ nat (sint (max_length_C D))"
    "sint (static_tree_C D) = - 1 \<or> (0 \<le> sint (static_tree_C D) \<and> sint (static_tree_C D) + sint (elems_C D) \<le> 991)"
    "0 \<le> sint (extra_base_C D)"
    "d = 0 \<longrightarrow> sint (extra_base_C D) = 257 \<and> sint (elems_C D) = 286"
    "d = 1 \<longrightarrow> sint (extra_base_C D) = 0 \<and> sint (elems_C D) = 30"
    "d = 2 \<longrightarrow> sint (extra_base_C D) = 0 \<and> sint (elems_C D) = 19"
    "sint (static_tree_C D) = - 1 \<or> sint (dyn_tree_C D) + 2 * sint (elems_C D) \<le> sint (static_tree_C D)"
proof -
  have "d = 0 \<or> d = 1 \<or> d = 2"
    using assms(2,3) by auto
  then show "0 \<le> sint (dyn_tree_C D)" "sint (dyn_tree_C D) + 2 * sint (elems_C D) \<le> 992"
    "3 \<le> sint (elems_C D)" "sint (elems_C D) \<le> 286" "1 \<le> sint (max_length_C D)" "sint (max_length_C D) \<le> 15"
    "sint (elems_C D) \<le> 2 ^ nat (sint (max_length_C D))"
    "sint (static_tree_C D) = - 1 \<or> (0 \<le> sint (static_tree_C D) \<and> sint (static_tree_C D) + sint (elems_C D) \<le> 991)"
    "0 \<le> sint (extra_base_C D)"
    "d = 0 \<longrightarrow> sint (extra_base_C D) = 257 \<and> sint (elems_C D) = 286"
    "d = 1 \<longrightarrow> sint (extra_base_C D) = 0 \<and> sint (elems_C D) = 30"
    "d = 2 \<longrightarrow> sint (extra_base_C D) = 0 \<and> sint (elems_C D) = 19"
    "sint (static_tree_C D) = - 1 \<or> sint (dyn_tree_C D) + 2 * sint (elems_C D) \<le> sint (static_tree_C D)"
    using assms(1) unfolding D_def descs_ok_def by auto
qed

definition bt_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "bt_erase y = y\<lparr>heap_'' := undefined, heap_len_'' := 0, heap_max_'' := 0, depth_'' := undefined,
     bl_count_'' := undefined, opt_len_'' := 0, static_len_'' := 0,
     trees_'' := undefined\<rparr>"

lemma bt_erase_upd [simp]:
  "bt_erase (heap_''_update f1 y) = bt_erase y" "bt_erase (heap_len_''_update f2 y) = bt_erase y"
  "bt_erase (heap_max_''_update f3 y) = bt_erase y" "bt_erase (depth_''_update f4 y) = bt_erase y"
  "bt_erase (bl_count_''_update f5 y) = bt_erase y"
  "bt_erase (opt_len_''_update f7 y) = bt_erase y" "bt_erase (static_len_''_update f8 y) = bt_erase y"
  "bt_erase (trees_''_update f9 y) = bt_erase y"
  by (simp_all add: bt_erase_def)

lemma bt_erase_mf [simp]: "bt_erase (mf_erase y) = bt_erase y"
  by (simp add: bt_erase_def mf_erase_def)

lemma bt_erase_descs:
  assumes "bt_erase y = bt_erase z"
  shows "bt_erase (descs_''_update f y) = bt_erase (descs_''_update f z)"
proof -
  have e: "bt_erase (descs_''_update f x) = descs_''_update f (bt_erase x)" for x
    by (simp add: bt_erase_def)
  show ?thesis
    unfolding e assms ..
qed

lemma mfr_len:
  assumes m: "mfr tr e s t" and i: "i < 991"
  shows "len_C (trees_'' t.[i]) = len_C (trees_'' s.[i])"
proof -
  have "(ARRAY i. dad_C_update (\<lambda>_. 0) (freq_C_update (\<lambda>_. 0) (trees_'' t.[i])) :: ct_data_C[991]) =
      (ARRAY i. dad_C_update (\<lambda>_. 0) (freq_C_update (\<lambda>_. 0) (trees_'' s.[i])))"
    using arg_cong[OF m[unfolded mfr_def, THEN conjunct1], of trees_''] by (simp add: mf_erase_def)
  then have "dad_C_update (\<lambda>_. 0) (freq_C_update (\<lambda>_. 0) (trees_'' t.[i])) =
      dad_C_update (\<lambda>_. 0) (freq_C_update (\<lambda>_. 0) (trees_'' s.[i]))"
    using i by (simp add: cart_eq)
  then have "len_C (dad_C_update (\<lambda>_. 0) (freq_C_update (\<lambda>_. 0) (trees_'' t.[i]))) =
      len_C (dad_C_update (\<lambda>_. 0) (freq_C_update (\<lambda>_. 0) (trees_'' s.[i])))"
    by (rule arg_cong)
  then show ?thesis
    by simp
qed

definition bt_tail :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "bt_tail d tr mxc = do { ret \<leftarrow> gen_bitlen' d; gen_codes' tr mxc }"

text \<open>What \<open>build_tree\<close> establishes for \<open>gen_bitlen\<close>: frames, the leaf set \<open>S\<close> (all used symbols,
  at least two, the largest is \<open>max_code\<close>), and one tree whose node ids are listed parent-first
  in \<open>heap[heap_max..572]\<close>, root first.\<close>

definition bt_post :: "lifted_globals \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bt_post s d mxc u \<longleftrightarrow> (let tr = sint (dyn_tree_C (descs_'' s.[nat d])); E = sint (elems_C (descs_'' s.[nat d]));
     st = sint (static_tree_C (descs_'' s.[nat d])); hm = nat (sint (heap_max_'' u)) in
     bt_erase u = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mxc))) s) \<and>
     (\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' u.[i] = trees_'' s.[i]) \<and>
     0 \<le> mxc \<and> mxc < E \<and> 1 \<le> hm \<and> hm < 573 \<and> (\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' u.[i])) \<and>
     (\<exists>S nd T. aforest (nat E) S nd [T] (map (hv u) [Suc hm..<573]) (dad tr u) \<and> hv u hm = rid T \<and>
       nat mxc \<in> S \<and> (\<forall>x \<in> S. x \<le> nat mxc) \<and> 2 \<le> card S \<and>
       (\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<in> S) \<and>
       (\<forall>k < nat E. k \<notin> S \<longrightarrow> len_C (trees_'' u.[nat tr + k]) = 0) \<and>
       (\<forall>k \<in> S. freq_C (trees_'' s.[nat tr + k]) = 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = 1) \<and>
       card {k \<in> S. freq_C (trees_'' s.[nat tr + k]) = 0} \<le> 2 \<and>
       opt_len_'' u = opt_len_'' s - word_of_nat (card {k \<in> S. freq_C (trees_'' s.[nat tr + k]) = 0}) \<and>
       static_len_'' u = static_len_'' s - word_of_int (if st = - 1 then 0 else
         \<Sum>k \<in> {k \<in> S. freq_C (trees_'' s.[nat tr + k]) = 0}. uint (len_C (trees_'' s.[nat st + k]))) \<and>
       (\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = freq_C (trees_'' s.[nat tr + k]))))"

lemma sint_inc:
  fixes w :: "32 signed word"
  assumes "0 \<le> sint w" "sint w < 2147483647"
  shows "sint (w + 1) = sint w + 1"
  using sint_add_small[of w 1] assms by simp

lemma sorted_le_last: "sorted xs \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<le> last xs"
proof (induction xs rule: rev_induct)
  case Nil
  then show ?case
    by simp
next
  case (snoc y ys)
  then show ?case
    by (auto simp: sorted_append)
qed

lemma hlist_snoc:
  assumes "Suc hl < 573"
  shows "hlist (Suc hl) (Arrays.update H (Suc hl) x) = hlist hl H @ [x]"
proof -
  have a: "hlist (Suc hl) A = hlist hl A @ [A.[Suc hl]]" for A
    by (simp add: hlist_def)
  show ?thesis
    unfolding a using assms by (simp add: hlist_beyond)
qed

lemma hlist_upd_irr: "hl < i \<Longrightarrow> i < 573 \<Longrightarrow> hlist hl (Arrays.update H i x) = hlist hl H"
  by (rule hlist_beyond)

lemma heapify_loop:
  fixes u :: lifted_globals and tr k0 :: int
  assumes tr: "0 \<le> tr" and ok: "hp_ok tr hl (heap_'' u)" and len: "sint (heap_len_'' u) = int hl"
    and hl: "hl \<le> 572" and k0: "0 \<le> k0" "k0 \<le> int hl"
  shows "whileLoop (\<lambda>n s. 1 \<le> n) (\<lambda>n. do { ret \<leftarrow> pqdownheap' tr n; guard (\<lambda>_. n \<le> INT_MAX + 1); return (n - 1) }) k0 \<bullet> u
    \<lbrace>\<lambda>r t. (\<exists>v. r = Result v) \<and> (\<exists>A. t = heap_''_update (\<lambda>_. A) u \<and> hperm hl A (heap_'' u))\<rbrace>"
proof -
  define I3 where "I3 = (\<lambda>(k :: int) (v :: lifted_globals). 0 \<le> k \<and> k \<le> int hl \<and>
    (\<exists>A. v = heap_''_update (\<lambda>_. A) u \<and> hperm hl A (heap_'' u)))"
  have I_intro: "I3 k (heap_''_update (\<lambda>_. A) u)" if "0 \<le> k" "k \<le> int hl" "hperm hl A (heap_'' u)" for k A
    unfolding I3_def using that by blast
  have i0: "I3 k0 u"
    using I_intro[OF k0 hperm_refl[of hl "heap_'' u"]] by simp
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I3 and R = "measure (\<lambda>(k :: int, v :: lifted_globals). nat k)"])
    subgoal by simp
    subgoal by (rule i0)
    subgoal premises p for k v
      using p(2) unfolding I3_def by blast
    subgoal premises p for k v
    proof -
      obtain A where A: "v = heap_''_update (\<lambda>_. A) u" "hperm hl A (heap_'' u)" "0 \<le> k" "k \<le> int hl"
        using p(2) unfolding I3_def by blast
      have lv: "sint (heap_len_'' v) = int hl"
        using A(1) len by simp
      have hv: "heap_'' v = A"
        using A(1) by simp
      show ?thesis
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF pqdownheap'_correct[where k = k]])
             apply (rule tr)
            using p(1) apply simp
           unfolding lv apply (rule A(4))
          using hl apply simp
         unfolding lv hv nat_int apply (rule hp_ok_hperm[OF A(2) ok])
        apply clarsimp
        subgoal premises q for A'
        proof -
          have e: "v\<lparr>heap_'' := A'\<rparr> = heap_''_update (\<lambda>_. A') u"
            using A(1) by simp
          have h: "hperm hl A' A"
            using q unfolding lv hv nat_int .
          have i: "I3 (k - 1) (v\<lparr>heap_'' := A'\<rparr>)"
            unfolding e using p(1) A(4) hperm_trans[OF h A(2)] by (intro I_intro) simp_all
          show ?thesis
            apply runs_to_vcg
            using i p(1) A(4) hl by (simp_all add: INT_MAX_def)
        qed
        done
    qed
    done
qed

lemma mfr_refl [simp]: "mfr tree elems s s"
  by (simp add: mfr_def)

lemma mfr_trans: "mfr tree elems s t \<Longrightarrow> mfr tree elems t w \<Longrightarrow> mfr tree elems s w"
  by (simp add: mfr_def)

lemma merge_loop:
  fixes t0 :: lifted_globals and tr nd0 :: int
  assumes F0: "forest tr elems S (nat nd0) Ts0 t0" and l0: "1 \<le> sint (heap_len_'' t0)" "sint (heap_len_'' t0) \<le> 286"
    and nd0: "int elems \<le> nd0" and tb: "0 \<le> tr" "tr + 2 * int elems \<le> 992" "elems \<le> 286"
  shows "whileLoop (\<lambda>node s. 2 \<le>s heap_len_'' s)
      (\<lambda>node. do { guard (\<lambda>s. heap_len_'' s <s 0x23D); merge_blk tr node (return (node + 1)) }) nd0 \<bullet> t0
    \<lbrace>\<lambda>r t. \<exists>nd. r = Result nd \<and> nd0 \<le> nd \<and> (\<exists>T. forest tr elems S (nat nd) [T] t) \<and>
      sint (heap_len_'' t) = 1 \<and> mfr tr elems t0 t\<rbrace>"
proof -
  define I4 where "I4 = (\<lambda>(nd :: int) (t :: lifted_globals). nd0 \<le> nd \<and> (\<exists>Ts. forest tr elems S (nat nd) Ts t) \<and>
    1 \<le> sint (heap_len_'' t) \<and> sint (heap_len_'' t) \<le> 286 \<and> mfr tr elems t0 t)"
  have i0: "I4 nd0 t0"
    unfolding I4_def using F0 l0 by auto
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I4 and R = "measure (\<lambda>(nd :: int, t :: lifted_globals). nat (sint (heap_len_'' t)))"])
    subgoal by simp
    subgoal by (rule i0)
    subgoal premises p for nd t
    proof -
      obtain Ts where q: "nd0 \<le> nd" "forest tr elems S (nat nd) Ts t" "1 \<le> sint (heap_len_'' t)" "mfr tr elems t0 t"
        using p(2) unfolding I4_def by blast
      have l1: "sint (heap_len_'' t) = 1"
        using p(1) q(3) by (simp add: word_sle_eq)
      have "length Ts = 1"
        using forest_facts(5)[OF q(2)] l1 by simp
      then obtain T where "Ts = [T]"
        by (cases Ts) auto
      then show ?thesis
        using q l1 by blast
    qed
    subgoal premises p for nd t
    proof -
      obtain Ts where q: "nd0 \<le> nd" "forest tr elems S (nat nd) Ts t" "1 \<le> sint (heap_len_'' t)"
          "sint (heap_len_'' t) \<le> 286" "mfr tr elems t0 t"
        using p(2) unfolding I4_def by blast
      have h2: "2 \<le> sint (heap_len_'' t)"
        using p(1) by (simp add: word_sle_eq)
      have nd: "0 \<le> nd" "int elems \<le> nd"
        using q(1) nd0 by simp_all
      show ?thesis
        apply runs_to_vcg
         using q(4) apply (simp add: word_sless_alt)
        apply (rule merge_step[OF q(2) h2 nd tb])
        subgoal premises r for t' Ts'
        proof -
          have i: "I4 (nd + 1) t'"
            unfolding I4_def using r q h2 nd mfr_trans[OF q(5) r(3)] by (auto simp: nat_add_distrib)
          show ?thesis
            apply runs_to_vcg
            using i r(2) h2 by simp_all
        qed
        done
    qed
    done
qed

theorem build_tree'_correct:
  fixes s :: lifted_globals
  assumes ok: "descs_ok s" "0 \<le> d" "d < 3"
    and HG: "\<And>u mxc. bt_post s d mxc u \<Longrightarrow> bt_tail d (sint (dyn_tree_C (descs_'' s.[nat d]))) mxc \<bullet> u \<lbrace>Q\<rbrace>"
  shows "build_tree' d \<bullet> s \<lbrace>Q\<rbrace>"
proof -
  define D where "D = descs_'' s.[nat d]"
  define tr where "tr = sint (dyn_tree_C D)"
  define E where "E = sint (elems_C D)"
  note df = desc_facts[OF ok, folded D_def, folded tr_def E_def]
  define fq where "fq k = freq_C (trees_'' s.[nat tr + k])" for k
  define st where "st = sint (static_tree_C D)"
  define Lf where "Lf n = filter (\<lambda>k. fq k \<noteq> 0) [0..<n]" for n
  define I1 where "I1 = (\<lambda>(mc :: int, n :: int) (t :: lifted_globals). 0 \<le> n \<and> n \<le> E \<and>
    bt_erase t = bt_erase s \<and> sint (heap_max_'' t) = 573 \<and>
    sint (heap_len_'' t) = int (length (Lf (nat n))) \<and>
    hlist (length (Lf (nat n))) (heap_'' t) = map wid (Lf (nat n)) \<and>
    mc = (if Lf (nat n) = [] then - 1 else int (last (Lf (nat n)))) \<and>
    (\<forall>i < 991. trees_'' t.[i] = (if nat tr \<le> i \<and> i < nat tr + nat n \<and> fq (i - nat tr) = 0
        then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])) \<and>
    opt_len_'' t = opt_len_'' s \<and> static_len_'' t = static_len_'' s)"
  show ?thesis
    unfolding build_tree'_def merge_blk_def[symmetric] bt_tail_def[symmetric] D_def[symmetric] tr_def[symmetric] E_def[symmetric]
    apply runs_to_vcg
      apply (simp add: ok)
     apply (simp add: ok)
    apply (rule runs_to_whileLoop_res'[where I = I1 and
          R = "measure (\<lambda>((mc :: int, n :: int), t :: lifted_globals). nat (E - n))"])
    subgoal by simp
    subgoal
      unfolding I1_def Lf_def using df by (auto simp: bt_erase_def hlist_def)
    prefer 2
    subgoal premises p for v t
    proof -
      obtain mc n where v: "v = (mc, n)"
        by (cases v)
      have q: "0 \<le> n" "n < E" "bt_erase t = bt_erase s" "sint (heap_max_'' t) = 573"
          "sint (heap_len_'' t) = int (length (Lf (nat n)))"
          "hlist (length (Lf (nat n))) (heap_'' t) = map wid (Lf (nat n))"
          "mc = (if Lf (nat n) = [] then - 1 else int (last (Lf (nat n))))"
          "\<forall>i < 991. trees_'' t.[i] = (if nat tr \<le> i \<and> i < nat tr + nat n \<and> fq (i - nat tr) = 0
              then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])"
        using p unfolding v I1_def prod.case D_def[symmetric] tr_def[symmetric] E_def[symmetric] by simp_all
      have q10: "opt_len_'' t = opt_len_'' s" "static_len_'' t = static_len_'' s"
        using p unfolding v I1_def prod.case by simp_all
      have lL: "length (Lf (nat n)) \<le> nat n"
        unfolding Lf_def using length_filter_le[of _ "[0..<nat n]"] by simp
      have idx: "unat (word_of_int tr + word_of_int n :: 32 signed word) = nat tr + nat n"
      proof -
        have e: "(word_of_int tr + word_of_int n :: 32 signed word) = of_int (tr + n)"
          by simp
        show ?thesis
          unfolding e using q(1,2) df(1,2,4) unat_of_int_small[where 'a = "32 signed" and x = "tr + n"]
          by (simp add: nat_add_distrib)
      qed
      have dt: "dyn_tree_C D = word_of_int tr"
        unfolding tr_def by simp
      have idx': "unat (dyn_tree_C D + word_of_int n) = nat tr + nat n"
        using idx unfolding dt .
      have lb: "length (Lf (nat n)) < 286"
      proof -
        have "nat n < 286"
          using q(1,2) df(4) by (simp add: nat_less_iff)
        then show ?thesis
          using lL by simp
      qed
      have hl1: "sint (heap_len_'' t + 1) = int (length (Lf (nat n))) + 1"
        using sint_inc[of "heap_len_'' t"] q(5) lL q(2) df(4) by simp
      have uhl1: "unat (heap_len_'' t + 1) = Suc (length (Lf (nat n)))"
        using unat_sint[of "heap_len_'' t + 1"] hl1 by simp
      have wn: "word_of_int n = wid (nat n)"
        unfolding wid_def using q(1) by simp
      have ft: "trees_'' t.[nat tr + nat n] = trees_'' s.[nat tr + nat n]"
        using q(8) q(1,2) df(1,2,4) by simp
      have Lsuc: "Lf (Suc (nat n)) = Lf (nat n) @ (if fq (nat n) \<noteq> 0 then [nat n] else [])"
        unfolding Lf_def by simp
      have nn: "nat (n + 1) = Suc (nat n)"
        using q(1) by simp
      have bnd: "nat tr + nat n < 991"
        using q(1,2) df(1,2,4) by linarith
      have T1: "\<forall>i < 991. trees_'' t.[i] = (if nat tr \<le> i \<and> i < Suc (nat tr + nat n) \<and> fq (i - nat tr) = 0
          then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])" if "fq (nat n) \<noteq> 0"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 991"
        show "trees_'' t.[i] = (if nat tr \<le> i \<and> i < Suc (nat tr + nat n) \<and> fq (i - nat tr) = 0
          then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])"
          using q(8)[rule_format, OF i] that by (cases "i = nat tr + nat n") auto
      qed
      have T2: "\<forall>i < 991. (fupdate (nat tr + nat n) (len_C_update (\<lambda>a. 0)) (trees_'' t)).[i] =
          (if nat tr \<le> i \<and> i < Suc (nat tr + nat n) \<and> fq (i - nat tr) = 0
          then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])" if "fq (nat n) = 0"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 991"
        show "(fupdate (nat tr + nat n) (len_C_update (\<lambda>a. 0)) (trees_'' t)).[i] =
          (if nat tr \<le> i \<and> i < Suc (nat tr + nat n) \<and> fq (i - nat tr) = 0
          then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])"
          using q(8)[rule_format, OF i] that ft bnd i by (cases "i = nat tr + nat n") (auto simp: fupdate_index)
      qed
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        unfolding D_def[symmetric] tr_def[symmetric] E_def[symmetric] idx'
        unfolding I1_def
                       apply (solves \<open>use q q10 lL lb df hl1 uhl1 ft Lsuc nn T1 T2 in \<open>simp (no_asm_simp) add: word_sless_alt word_sle_eq INT_MAX_def fq_def[symmetric] hlist_snoc wn comp_def fupdate_index uint_0_iff\<close>\<close> |
                         use q q10 lL lb df hl1 uhl1 ft Lsuc nn T1 T2 in \<open>simp add: word_sless_alt word_sle_eq INT_MAX_def fq_def[symmetric] hlist_snoc wn comp_def fupdate_index uint_0_iff\<close>)+
        done
    qed
    subgoal premises p for v t
    proof -
      obtain mc n where v: "v = (mc, n)"
        by (cases v)
      have q: "n = E" "bt_erase t = bt_erase s" "sint (heap_max_'' t) = 573"
          "sint (heap_len_'' t) = int (length (Lf (nat E)))"
          "hlist (length (Lf (nat E))) (heap_'' t) = map wid (Lf (nat E))"
          "mc = (if Lf (nat E) = [] then - 1 else int (last (Lf (nat E))))"
          "\<forall>i < 991. trees_'' t.[i] = (if nat tr \<le> i \<and> i < nat tr + nat E \<and> fq (i - nat tr) = 0
              then len_C_update (\<lambda>_. 0) (trees_'' s.[i]) else trees_'' s.[i])"
        using p unfolding v I1_def prod.case D_def[symmetric] tr_def[symmetric] E_def[symmetric] by auto
      have q9: "opt_len_'' t = opt_len_'' s" "static_len_'' t = static_len_'' s"
        using p unfolding v I1_def prod.case by simp_all
      define I2 where "I2 = (\<lambda>(mc :: int) (u :: lifted_globals). \<exists>L'. distinct L' \<and> (\<forall>x \<in> set L'. x < nat E) \<and>
        set (Lf (nat E)) \<subseteq> set L' \<and> length L' \<le> max 2 (length (Lf (nat E))) \<and>
        sint (heap_len_'' u) = int (length L') \<and> hlist (length L') (heap_'' u) = map wid L' \<and>
        - 1 \<le> mc \<and> mc < E \<and> (L' = [] \<longrightarrow> mc = - 1) \<and> (L' \<noteq> [] \<longrightarrow> nat mc \<in> set L' \<and> 0 \<le> mc \<and> (\<forall>x \<in> set L'. x \<le> nat mc)) \<and>
        bt_erase u = bt_erase s \<and> sint (heap_max_'' u) = 573 \<and>
        (\<forall>k < nat E. k \<notin> set L' \<longrightarrow> len_C (trees_'' u.[nat tr + k]) = 0) \<and>
        (\<forall>i < 991. (i < nat tr \<or> nat tr + nat E \<le> i) \<longrightarrow> trees_'' u.[i] = trees_'' s.[i]) \<and>
        (\<forall>k \<in> set L'. fq k = 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = 1) \<and>
        opt_len_'' u = opt_len_'' s - word_of_nat (length (filter (\<lambda>k. fq k = 0) L')) \<and>
        static_len_'' u = static_len_'' s - word_of_int (if st = - 1 then 0 else
          \<Sum>k\<leftarrow>filter (\<lambda>k. fq k = 0) L'. uint (len_C (trees_'' s.[nat st + k]))) \<and>
        (\<forall>k < nat E. fq k \<noteq> 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = fq k))"
      show ?thesis
        unfolding v
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_whileLoop_res'[where I = I2 and
              R = "measure (\<lambda>(mc :: int, u :: lifted_globals). nat (2 - sint (heap_len_'' u)))"])
        subgoal by simp
        subgoal
          unfolding I2_def
        proof (intro exI[of _ "Lf (nat E)"] conjI)
          show "distinct (Lf (nat E))" "\<forall>x \<in> set (Lf (nat E)). x < nat E" "set (Lf (nat E)) \<subseteq> set (Lf (nat E))"
              "length (Lf (nat E)) \<le> max 2 (length (Lf (nat E)))"
            unfolding Lf_def by auto
          show "sint (heap_len_'' t) = int (length (Lf (nat E)))" "hlist (length (Lf (nat E))) (heap_'' t) = map wid (Lf (nat E))"
              "bt_erase t = bt_erase s" "sint (heap_max_'' t) = 573"
            using q by simp_all
          have srt: "sorted (Lf (nat E))"
            unfolding Lf_def by (rule sorted_wrt_filter) simp
          have lt: "Lf (nat E) \<noteq> [] \<Longrightarrow> last (Lf (nat E)) < nat E"
          proof -
            assume "Lf (nat E) \<noteq> []"
            then have "last (Lf (nat E)) \<in> set (Lf (nat E))"
              by (rule last_in_set)
            then show ?thesis
              unfolding Lf_def by simp
          qed
          show "- 1 \<le> mc" "mc < E" "Lf (nat E) = [] \<longrightarrow> mc = - 1"
              "Lf (nat E) \<noteq> [] \<longrightarrow> nat mc \<in> set (Lf (nat E)) \<and> 0 \<le> mc \<and> (\<forall>x \<in> set (Lf (nat E)). x \<le> nat mc)"
            using q(6) lt df(3) sorted_le_last[OF srt] by auto
          show "\<forall>k < nat E. k \<notin> set (Lf (nat E)) \<longrightarrow> len_C (trees_'' t.[nat tr + k]) = 0"
          proof (intro allI impI)
            fix k
            assume k: "k < nat E" "k \<notin> set (Lf (nat E))"
            then have "fq k = 0"
              unfolding Lf_def by simp
            then show "len_C (trees_'' t.[nat tr + k]) = 0"
              using q(7)[rule_format, of "nat tr + k"] k df(1,2,4) by simp
          qed
          show "\<forall>i < 991. (i < nat tr \<or> nat tr + nat E \<le> i) \<longrightarrow> trees_'' t.[i] = trees_'' s.[i]"
            using q(7) by auto
          have f0: "filter (\<lambda>k. fq k = 0) (Lf (nat E)) = []"
            unfolding Lf_def by (simp add: filter_empty_conv)
          show "\<forall>k \<in> set (Lf (nat E)). fq k = 0 \<longrightarrow> freq_C (trees_'' t.[nat tr + k]) = 1"
            unfolding Lf_def by simp
          show "opt_len_'' t = opt_len_'' s - word_of_nat (length (filter (\<lambda>k. fq k = 0) (Lf (nat E))))"
            using q9 unfolding f0 by simp
          show "static_len_'' t = static_len_'' s - word_of_int (if st = - 1 then 0 else
              \<Sum>k\<leftarrow>filter (\<lambda>k. fq k = 0) (Lf (nat E)). uint (len_C (trees_'' s.[nat st + k])))"
            using q9 unfolding f0 by simp
          show "\<forall>k < nat E. fq k \<noteq> 0 \<longrightarrow> freq_C (trees_'' t.[nat tr + k]) = fq k"
          proof (intro allI impI)
            fix k
            assume k: "k < nat E" "fq k \<noteq> 0"
            then show "freq_C (trees_'' t.[nat tr + k]) = fq k"
              using q(7)[rule_format, of "nat tr + k"] df(1,2,4) unfolding fq_def by simp
          qed
        qed
        prefer 2
        subgoal premises p for mc u
        proof -
          obtain L' where L: "distinct L'" "\<forall>x \<in> set L'. x < nat E" "set (Lf (nat E)) \<subseteq> set L'"
              "length L' \<le> max 2 (length (Lf (nat E)))"
              "sint (heap_len_'' u) = int (length L')" "hlist (length L') (heap_'' u) = map wid L'"
              "- 1 \<le> mc" "mc < E" "L' = [] \<longrightarrow> mc = - 1"
              "L' \<noteq> [] \<longrightarrow> nat mc \<in> set L' \<and> 0 \<le> mc \<and> (\<forall>x \<in> set L'. x \<le> nat mc)"
              "bt_erase u = bt_erase s" "sint (heap_max_'' u) = 573"
              "\<forall>k < nat E. k \<notin> set L' \<longrightarrow> len_C (trees_'' u.[nat tr + k]) = 0"
              "\<forall>i < 991. (i < nat tr \<or> nat tr + nat E \<le> i) \<longrightarrow> trees_'' u.[i] = trees_'' s.[i]"
              "\<forall>k \<in> set L'. fq k = 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = 1"
              "opt_len_'' u = opt_len_'' s - word_of_nat (length (filter (\<lambda>k. fq k = 0) L'))"
              "static_len_'' u = static_len_'' s - word_of_int (if st = - 1 then 0 else
                \<Sum>k\<leftarrow>filter (\<lambda>k. fq k = 0) L'. uint (len_C (trees_'' s.[nat st + k])))"
              "\<forall>k < nat E. fq k \<noteq> 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = fq k"
            using p(2) unfolding I2_def by blast
          have l1: "length L' \<le> 1"
            using p(1) L(5) by (simp add: word_sless_alt)
          have hl1: "sint (heap_len_'' u + 1) = int (length L') + 1"
            using sint_inc[of "heap_len_'' u"] L(5) l1 by simp
          have uhl1: "unat (heap_len_'' u + 1) = Suc (length L')"
            using unat_sint[of "heap_len_'' u + 1"] hl1 by simp
          have I2_step: "I2 mc' u'"
            if a: "bt_erase u' = bt_erase s" "sint (heap_max_'' u') = 573"
              "sint (heap_len_'' u') = int (length L') + 1"
              "heap_'' u' = Arrays.update (heap_'' u) (Suc (length L')) (wid nw)"
              "\<forall>i < 991. i \<noteq> nat tr + nw \<longrightarrow> trees_'' u'.[i] = trees_'' u.[i]"
              "len_C (trees_'' u'.[nat tr + nw]) = len_C (trees_'' u.[nat tr + nw])"
              and nw: "nw \<notin> set L'" "nw < nat E"
              and m: "- 1 \<le> mc'" "mc' < E" "nat mc' \<in> set (L' @ [nw])" "0 \<le> mc'"
                "\<forall>x \<in> set (L' @ [nw]). x \<le> nat mc'"
              and b: "freq_C (trees_'' u'.[nat tr + nw]) = 1" "opt_len_'' u' = opt_len_'' u - 1"
                "static_len_'' u' = static_len_'' u - word_of_int (if st = - 1 then 0 else uint (len_C (trees_'' s.[nat st + nw])))"
            for mc' u' nw
            unfolding I2_def
          proof (intro exI[of _ "L' @ [nw]"] conjI)
            have fq0: "fq nw = 0"
            proof (rule ccontr)
              assume "fq nw \<noteq> 0"
              then have "nw \<in> set (Lf (nat E))"
                unfolding Lf_def using nw(2) by simp
              then show False
                using L(3) nw(1) by blast
            qed
            show "\<forall>k \<in> set (L' @ [nw]). fq k = 0 \<longrightarrow> freq_C (trees_'' u'.[nat tr + k]) = 1"
            proof (intro ballI impI)
              fix k
              assume k: "k \<in> set (L' @ [nw])" "fq k = 0"
              show "freq_C (trees_'' u'.[nat tr + k]) = 1"
              proof (cases "k = nw")
                case True
                then show ?thesis
                  using b(1) by simp
              next
                case False
                then have kL: "k \<in> set L'"
                  using k(1) by simp
                have "nat tr + k < 991"
                  using L(2) kL df(1,2,3) by fastforce
                then have "trees_'' u'.[nat tr + k] = trees_'' u.[nat tr + k]"
                  using a(5) False by simp
                then show ?thesis
                  using L(15) kL k(2) by simp
              qed
            qed
            show "opt_len_'' u' = opt_len_'' s - word_of_nat (length (filter (\<lambda>k. fq k = 0) (L' @ [nw])))"
              using L(16) b(2) fq0 by simp
            show "static_len_'' u' = static_len_'' s - word_of_int (if st = - 1 then 0 else
                \<Sum>k\<leftarrow>filter (\<lambda>k. fq k = 0) (L' @ [nw]). uint (len_C (trees_'' s.[nat st + k])))"
              using L(17) b(3) fq0 by (cases "st = - 1") simp_all
            show "distinct (L' @ [nw])" "\<forall>x \<in> set (L' @ [nw]). x < nat E" "set (Lf (nat E)) \<subseteq> set (L' @ [nw])"
                "length (L' @ [nw]) \<le> max 2 (length (Lf (nat E)))"
              using L(1,2,3) nw l1 by auto
            show "sint (heap_len_'' u') = int (length (L' @ [nw]))"
              using a(3) by simp
            show "hlist (length (L' @ [nw])) (heap_'' u') = map wid (L' @ [nw])"
              using a(4) L(6) l1 hlist_snoc[of "length L'" "heap_'' u" "wid nw"] by simp
            show "- 1 \<le> mc'" "mc' < E" "L' @ [nw] = [] \<longrightarrow> mc' = - 1"
                "L' @ [nw] \<noteq> [] \<longrightarrow> nat mc' \<in> set (L' @ [nw]) \<and> 0 \<le> mc' \<and> (\<forall>x \<in> set (L' @ [nw]). x \<le> nat mc')"
              using m by simp_all
            show "bt_erase u' = bt_erase s" "sint (heap_max_'' u') = 573"
              using a(1,2) by simp_all
            show "\<forall>k < nat E. k \<notin> set (L' @ [nw]) \<longrightarrow> len_C (trees_'' u'.[nat tr + k]) = 0"
              using L(13) a(5) df(1,2,4) by auto
            show "\<forall>i < 991. (i < nat tr \<or> nat tr + nat E \<le> i) \<longrightarrow> trees_'' u'.[i] = trees_'' s.[i]"
              using L(14) a(5) nw(2) by auto
            show "\<forall>k < nat E. fq k \<noteq> 0 \<longrightarrow> freq_C (trees_'' u'.[nat tr + k]) = fq k"
            proof (intro allI impI)
              fix k
              assume k: "k < nat E" "fq k \<noteq> 0"
              have kn: "k \<noteq> nw"
                using k(2) fq0 by auto
              have "nat tr + k < 991"
                using k(1) df(1,2,4) by linarith
              then have "trees_'' u'.[nat tr + k] = trees_'' u.[nat tr + k]"
                using a(5) kn by simp
              then show "freq_C (trees_'' u'.[nat tr + k]) = fq k"
                using L(18) k by simp
            qed
          qed
          have dt: "dyn_tree_C D = word_of_int tr"
            unfolding tr_def by simp
          have ix: "unat (dyn_tree_C D + word_of_nat x) = nat tr + x" if "x < nat E" for x
            unfolding dt using idx_tree[of tr x] df(1,2,4) that by simp
          have c1: "mc < 2 \<Longrightarrow> nat (mc + 1) \<notin> set L' \<and> nat (mc + 1) < nat E \<and>
              nat (mc + 1) \<in> set (L' @ [nat (mc + 1)]) \<and> (\<forall>x \<in> set (L' @ [nat (mc + 1)]). x \<le> nat (mc + 1))"
          proof -
            assume m: "mc < 2"
            have a: "\<forall>x \<in> set L'. x < nat (mc + 1)"
            proof (cases "L' = []")
              case False
              then show ?thesis
                using L(10) by auto
            qed simp
            have "nat (mc + 1) < nat E"
              using m L(7) df(3) by simp
            then show ?thesis
              using a by auto
          qed
          have c2: "\<not> mc < 2 \<Longrightarrow> 0 \<notin> set L' \<and> 0 < nat E \<and> nat mc \<in> set (L' @ [0]) \<and>
              (\<forall>x \<in> set (L' @ [0]). x \<le> nat mc)"
          proof -
            assume m: "\<not> mc < 2"
            then have "L' \<noteq> []"
              using L(9) by auto
            then have "L' = [nat mc]"
              using l1 L(10) by (cases L') auto
            then show ?thesis
              using m df(3) by auto
          qed
          have wm: "(word_of_int mc + 1 :: 32 signed word) = word_of_nat (nat (mc + 1))"
            using L(7) by simp
          have sv: "sint (word_of_int mc + 1 :: 32 signed word) = mc + 1" if "mc < 2"
          proof -
            have "(word_of_int mc + 1 :: 32 signed word) = word_of_int (mc + 1)"
              by simp
            then show ?thesis
              using L(7) that by (simp only:) (subst sint_of_int_eq, simp_all)
          qed
          have ix0: "unat (dyn_tree_C D) = nat tr"
            using ix[of 0] df(3) by simp
          have stf: "0 \<le> st \<and> st + E \<le> 991 \<and> tr + 2 * E \<le> st" if "st \<noteq> - 1"
            using df(8,13) that unfolding st_def tr_def E_def by auto
          have ixs: "unat (static_tree_C D + word_of_nat x) = nat st + x" if "st \<noteq> - 1" "x < nat E" for x
          proof -
            have "static_tree_C D = word_of_int st"
              unfolding st_def by simp
            moreover have "st + int x < 991"
              using stf[OF that(1)] that(2) by linarith
            ultimately show ?thesis
              using idx_tree[of st x] stf[OF that(1)] by simp
          qed
          have stn: "st \<noteq> - 1" if "static_tree_C D \<noteq> - 1"
          proof
            assume "st = - 1"
            then have "sint (static_tree_C D) = sint (- 1 :: 32 signed word)"
              unfolding st_def by simp
            then have "static_tree_C D = - 1"
              by (rule word_sint.Rep_inject[THEN iffD1])
            with that show False
              by simp
          qed
          have ixs0: "unat (static_tree_C D) = nat st" if "st \<noteq> - 1"
            using ixs[OF that, of 0] df(3) by simp
          have I2_step2: "I2 mc' (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u)))))"
            if j: "j = nat tr + nw" and w: "w = wid nw" and nw: "nw \<notin> set L'" "nw < nat E"
              and m: "- 1 \<le> mc'" "mc' < E" "nat mc' \<in> set (L' @ [nw])" "0 \<le> mc'" "\<forall>x \<in> set (L' @ [nw]). x \<le> nat mc'"
              and gh: "g (opt_len_'' u) = opt_len_'' u - 1" and st1: "st = - 1"
            for mc' g h j w nw
          proof (rule I2_step[OF _ _ _ _ _ _ nw m])
            have jb: "j < 991"
            proof -
              have "int nw < E"
                using nw(2) by (simp add: zless_nat_eq_int_zless)
              moreover have "int j = tr + int nw"
                using j df(1) by simp
              ultimately show ?thesis
                using df(2,3) by linarith
            qed
            show "\<forall>i < 991. i \<noteq> nat tr + nw \<longrightarrow> trees_'' (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u))))).[i] = trees_'' u.[i]"
              using jb unfolding j[symmetric] by (simp add: fupdate_index)
            show "len_C (trees_'' (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u))))).[nat tr + nw]) = len_C (trees_'' u.[nat tr + nw])"
              using jb unfolding j[symmetric] by (simp add: fupdate_index)
            show "freq_C (trees_'' (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u))))).[nat tr + nw]) = 1"
              using jb unfolding j[symmetric] by (simp add: fupdate_index)
            show "opt_len_'' (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u))))) = opt_len_'' u - 1"
              using gh by simp
            show "static_len_'' (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u))))) = static_len_'' u - word_of_int (if st = - 1 then 0 else uint (len_C (trees_'' s.[nat st + nw])))"
              using st1 by simp
          qed (use L(11,12) hl1 w in simp_all)
          have I2_step2s: "I2 mc' (static_len_''_update f (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u))))))"
            if j: "j = nat tr + nw" and w: "w = wid nw" and nw: "nw \<notin> set L'" "nw < nat E"
              and m: "- 1 \<le> mc'" "mc' < E" "nat mc' \<in> set (L' @ [nw])" "0 \<le> mc'" "\<forall>x \<in> set (L' @ [nw]). x \<le> nat mc'"
              and gh: "g (opt_len_'' u) = opt_len_'' u - 1" and st2: "st \<noteq> - 1"
              and fh: "f (static_len_'' u) = static_len_'' u - word_of_int (uint (len_C (trees_'' s.[nat st + nw])))"
            for mc' f g h j w nw
          proof (rule I2_step[OF _ _ _ _ _ _ nw m])
            have jb: "j < 991"
            proof -
              have "int nw < E"
                using nw(2) by (simp add: zless_nat_eq_int_zless)
              moreover have "int j = tr + int nw"
                using j df(1) by simp
              ultimately show ?thesis
                using df(2,3) by linarith
            qed
            show "\<forall>i < 991. i \<noteq> nat tr + nw \<longrightarrow> trees_'' (static_len_''_update f (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u)))))).[i] = trees_'' u.[i]"
              using jb unfolding j[symmetric] by (simp add: fupdate_index)
            show "len_C (trees_'' (static_len_''_update f (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u)))))).[nat tr + nw]) = len_C (trees_'' u.[nat tr + nw])"
              using jb unfolding j[symmetric] by (simp add: fupdate_index)
            show "freq_C (trees_'' (static_len_''_update f (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u)))))).[nat tr + nw]) = 1"
              using jb unfolding j[symmetric] by (simp add: fupdate_index)
            show "opt_len_'' (static_len_''_update f (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u)))))) = opt_len_'' u - 1"
              using gh by simp
            show "static_len_'' (static_len_''_update f (opt_len_''_update g (depth_''_update h (trees_''_update (fupdate j (freq_C_update (\<lambda>_. 1)))
              (heap_''_update (\<lambda>a. Arrays.update a (Suc (length L')) w) (heap_len_''_update (\<lambda>a. a + 1) u)))))) = static_len_'' u - word_of_int (if st = - 1 then 0 else uint (len_C (trees_'' s.[nat st + nw])))"
              using st2 fh by simp
          qed (use L(11,12) hl1 w in simp_all)
          have sfr: "len_C ((fupdate j (freq_C_update (\<lambda>_. 1)) (trees_'' u)).[nat st + x]) = len_C (trees_'' s.[nat st + x])"
            if "st \<noteq> - 1" "x < nat E" "j = nat tr + nw" "nw < nat E" for x j nw
          proof -
            note sf = stf[OF that(1)]
            have b1: "nat st + x < 991" "nat tr + nat E \<le> nat st + x"
              using sf that(2) df(1,3) by linarith+
            have b2: "j \<noteq> nat st + x" "j < 991"
              using sf that(3,4) df(1,2,3) by linarith+
            show ?thesis
              using L(14) b1 b2 by (simp add: fupdate_index)
          qed
          show ?thesis
            apply runs_to_vcg
            unfolding D_def[symmetric] tr_def[symmetric] E_def[symmetric]
            using L(5,7,8) l1 hl1 uhl1 df(1-8) sv
                                          apply (simp_all add: word_sless_alt word_sle_eq INT_MAX_def)
            subgoal premises g
              apply (rule I2_step2s[where nw = "nat (mc + 1)"])
              subgoal using ix[of "nat (mc + 1)"] c1[OF g(1)] unfolding wm by simp
              subgoal by (simp only: wm wid_nat)
              using c1[OF g(1)] L(7) df(3) g apply (simp_all add: st_def[symmetric])
              using c1[OF g(1)] L(7) df(3) g stn ixs[of "nat (mc + 1)"] ix[of "nat (mc + 1)"]
                sfr[of "nat (mc + 1)" "nat tr + nat (mc + 1)" "nat (mc + 1)"]
              unfolding wm by (simp add: st_def[symmetric])
            subgoal premises g
              apply (rule I2_step2[where nw = "nat (mc + 1)"])
              subgoal using ix[of "nat (mc + 1)"] c1[OF g(1)] unfolding wm by simp
              subgoal by (simp only: wm wid_nat)
              using c1[OF g(1)] L(7) df(3) g apply (simp_all add: st_def[symmetric])
              using g by (simp add: st_def)
            subgoal premises g
              apply (rule I2_step2s[where nw = 0])
              subgoal using ix0 by simp
              subgoal by (simp add: wid_def)
              using c2[OF g(1)] g L(7,8) df(3) apply (simp_all add: st_def[symmetric])
              using c2[OF g(1)] g L(7,8) df(3) stn ixs0 ix0 sfr[of 0 "nat tr" 0]
              by (simp add: st_def[symmetric])
            subgoal premises g
              apply (rule I2_step2[where nw = 0])
              subgoal using ix0 by simp
              subgoal by (simp add: wid_def)
              using c2[OF g(1)] g L(7,8) apply (simp_all add: st_def[symmetric])
              using g by (simp add: st_def)
            done
        qed
        subgoal premises p for mc u
        proof -
          obtain L' where L: "distinct L'" "\<forall>x \<in> set L'. x < nat E" "set (Lf (nat E)) \<subseteq> set L'"
              "length L' \<le> max 2 (length (Lf (nat E)))"
              "sint (heap_len_'' u) = int (length L')" "hlist (length L') (heap_'' u) = map wid L'"
              "- 1 \<le> mc" "mc < E" "L' = [] \<longrightarrow> mc = - 1"
              "L' \<noteq> [] \<longrightarrow> nat mc \<in> set L' \<and> 0 \<le> mc \<and> (\<forall>x \<in> set L'. x \<le> nat mc)"
              "bt_erase u = bt_erase s" "sint (heap_max_'' u) = 573"
              "\<forall>k < nat E. k \<notin> set L' \<longrightarrow> len_C (trees_'' u.[nat tr + k]) = 0"
              "\<forall>i < 991. (i < nat tr \<or> nat tr + nat E \<le> i) \<longrightarrow> trees_'' u.[i] = trees_'' s.[i]"
              "\<forall>k \<in> set L'. fq k = 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = 1"
              "opt_len_'' u = opt_len_'' s - word_of_nat (length (filter (\<lambda>k. fq k = 0) L'))"
              "static_len_'' u = static_len_'' s - word_of_int (if st = - 1 then 0 else
                \<Sum>k\<leftarrow>filter (\<lambda>k. fq k = 0) L'. uint (len_C (trees_'' s.[nat st + k])))"
              "\<forall>k < nat E. fq k \<noteq> 0 \<longrightarrow> freq_C (trees_'' u.[nat tr + k]) = fq k"
            using p(2) unfolding I2_def by blast
          have l2: "2 \<le> length L'"
            using p(1) L(5) by (simp add: word_sless_alt)
          have lE: "length L' \<le> nat E"
          proof -
            have "set L' \<subseteq> {..<nat E}"
              using L(2) by auto
            then show ?thesis
              using distinct_card[OF L(1)] card_mono[of "{..<nat E}" "set L'"] by simp
          qed
          define u1 where "u1 = descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>a. word_of_int mc))) u"
          define hl where "hl = length L'"
          have hlE: "hl \<le> 286"
            using lE df(4) unfolding hl_def by linarith
          have hd0: "sint (heap_len_'' u) sdiv 2 = int hl div 2"
            unfolding L(5) hl_def[symmetric] by (cases "hl = 0") (simp_all add: sdiv_int_def)
          have hd: "sint (heap_len_'' u sdiv 2) = int hl div 2"
          proof -
            have s2: "sint (2 :: 32 signed word) = 2"
              by simp
            have "sint (heap_len_'' u sdiv 2) = signed_take_bit (LENGTH(32 signed) - 1) (int hl div 2)"
              using signed_div_arith[of "heap_len_'' u" 2] unfolding s2 hd0 .
            moreover have "0 \<le> int hl div 2" "int hl div 2 < 2 ^ 31"
              using hlE by simp_all
            ultimately show ?thesis
              by (simp add: signed_take_bit_int_eq_self)
          qed
          have hp0: "hp_ok tr hl (heap_'' u1)"
          proof (rule hp_ok_ids, intro ballI)
            fix w
            assume "w \<in> set (hlist hl (heap_'' u1))"
            then have "w \<in> set (map wid L')"
              using L(6) unfolding u1_def hl_def by simp
            then obtain x where x: "x \<in> set L'" "w = wid x"
              by auto
            have "x < nat E"
              using L(2) x(1) by blast
            then have xE: "int x < E"
              by (simp add: zless_nat_eq_int_zless)
            show "\<exists>x. w = wid x \<and> x < 573 \<and> tr + int x < 991"
            proof (intro exI[of _ x] conjI)
              show "w = wid x"
                by (rule x(2))
              show "x < 573"
                using xE df(4) by linarith
              show "tr + int x < 991"
                using xE df(2,3) by linarith
            qed
          qed
          have lu1: "sint (heap_len_'' u1) = int hl"
            unfolding u1_def hl_def using L(5) by simp
          have k0: "0 \<le> int hl div 2" "int hl div 2 \<le> int hl"
            by simp_all
          show ?thesis
            apply simp
            apply runs_to_vcg
            unfolding D_def[symmetric] tr_def[symmetric] E_def[symmetric] u1_def[symmetric]
              using hlE apply (simp add: hd0 INT_MAX_def)
             using hlE apply (simp add: hd0 INT_MAX_def)
            unfolding hd
            apply (rule runs_to_weaken[OF heapify_loop[OF df(1) hp0 lu1 _ k0]])
             using hlE apply simp
            apply clarsimp
            subgoal premises pA for A
            proof -
              define s0 where "s0 = u1\<lparr>heap_'' := A\<rparr>"
              have cL: "card (set L') = hl"
                using distinct_card[OF L(1)] unfolding hl_def .
              have cm: "concat (map (\<lambda>x. [x]) xs) = xs" for xs :: "nat list"
                by (induction xs) simp_all
              have l0: "sint (heap_len_'' s0) = int hl" "sint (heap_max_'' s0) = 573"
                unfolding s0_def u1_def hl_def using L(5,12) by simp_all
              have ms: "mset (hlist hl (heap_'' s0)) = mset (map wid L')"
                using hperm_mset[OF pA] L(6) unfolding s0_def u1_def hl_def by simp
              have F: "forest tr (nat E) (set L') (nat E) (map Leaf L') s0"
                unfolding forest_def aforest_def Let_def l0
                using ms cL hlE L(1,2) by (simp add: comp_def cm hl_def)
              have h2: "2 \<le> sint (heap_len_'' s0)"
                using l0(1) l2 unfolding hl_def by simp
              have nd: "0 \<le> E" "int (nat E) \<le> E"
                using df(3) by simp_all
              have tb: "0 \<le> tr" "tr + 2 * int (nat E) \<le> 992" "nat E \<le> 286"
                using df(1,2,3,4) by simp_all
              show ?thesis
                unfolding s0_def[symmetric]
                apply runs_to_vcg
                  using l0(1) hlE apply (simp add: word_sless_alt)
                 using l0(1) apply (simp add: word_sle_eq)
                apply (rule merge_step[OF F h2 nd tb])
                subgoal premises r for t Ts'
                proof -
                  have e: "nat (E + 1) = Suc (nat E)"
                    using df(3) by simp
                  show ?thesis
                    apply runs_to_vcg
                    apply (rule runs_to_weaken[OF merge_loop[OF r(1)[folded e] _ _ _ tb]])
                       using r(2) h2 apply simp
                      using r(2) l0(1) hlE apply simp
                     using df(3) apply simp
                    subgoal premises w for rr t2
                    proof -
                      obtain nd T where W: "rr = Result nd" "E + 1 \<le> nd" "forest tr (nat E) (set L') (nat nd) [T] t2"
                          "sint (heap_len_'' t2) = 1" "mfr tr (nat E) t t2"
                        using w by blast
                      have M: "mfr tr (nat E) s0 t2"
                        by (rule mfr_trans[OF r(3) W(5)])
                      note ff = forest_facts[OF W(3)]
                      note af = aforest_facts[OF ff(8)]
                      define hm where "hm = nat (sint (heap_max_'' t2))"
                      have hmv: "sint (heap_max_'' t2) = int hm"
                        unfolding hm_def using ff(2) by simp
                      have cnt: "Suc (nat nd - nat E) = hl"
                        using af(7) cL by simp
                      have l2': "2 \<le> hl"
                        using l2 unfolding hl_def .
                      have hmb: "3 \<le> hm" "hm \<le> 571"
                        using ff(3) cnt hlE l2' unfolding hm_def[symmetric] by arith+
                      have h1: "heap_'' t2.[1] = wid (rid T)"
                      proof -
                        have "mset (hlist 1 (heap_'' t2)) = mset [wid (rid T)]"
                          using ff(6) W(4) by simp
                        then show ?thesis
                          by (simp add: hlist_def)
                      qed
                      have ndv: "nat nd = nat E + (hl - 1)"
                        using af(6) cnt by arith
                      have rT: "rid T < 2 ^ 31"
                      proof -
                        have "rid T < nat nd"
                          using af(2) rid_in_ids[of T] by simp
                        then have "rid T < 600"
                          using ndv hlE tb(3) by arith
                        then show ?thesis
                          by simp
                      qed
                      have dm: "sint (heap_max_'' t2 - 1) = int hm - 1"
                        using sint_dec[of "heap_max_'' t2"] hmv hmb by simp
                      have um: "unat (heap_max_'' t2 - 1) = hm - 1"
                        using unat_sint[of "heap_max_'' t2 - 1"] dm hmb by simp
                      define w where "w = heap_''_update (\<lambda>a. Arrays.update a (hm - 1) (a.[Suc 0])) (heap_max_''_update (\<lambda>a. a - 1) t2)"
                      have h1': "heap_'' t2.[Suc 0] = wid (rid T)"
                        using h1 by simp
                      have wh: "heap_'' w = Arrays.update (heap_'' t2) (hm - 1) (wid (rid T))"
                        using h1' by (simp add: w_def)
                      have wm: "sint (heap_max_'' w) = int hm - 1"
                        using dm by (simp add: w_def)
                      have wt: "trees_'' w = trees_'' t2"
                        by (simp add: w_def)
                      have hmw: "nat (sint (heap_max_'' w)) = hm - 1"
                        using wm hmb by simp
                      have E1: "bt_erase w = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mc))) s)"
                      proof -
                        have "bt_erase w = bt_erase (mf_erase t2)"
                          by (simp add: w_def)
                        also have "\<dots> = bt_erase (mf_erase s0)"
                          using M unfolding mfr_def by simp
                        also have "\<dots> = bt_erase u1"
                          by (simp add: s0_def)
                        also have "\<dots> = bt_erase (descs_''_update (fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mc))) s)"
                          unfolding u1_def by (rule bt_erase_descs[OF L(11)])
                        finally show ?thesis .
                      qed
                      have TR: "\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' w.[i] = trees_'' s.[i]"
                      proof (intro allI impI)
                        fix i :: nat
                        assume i: "i < 991" and o: "i < nat tr \<or> nat tr + 2 * nat E \<le> i"
                        have a: "trees_'' t2.[i] = trees_'' s0.[i]"
                          using M i o unfolding mfr_def by blast
                        have o': "i < nat tr \<or> nat tr + nat E \<le> i"
                          using o by linarith
                        have b: "trees_'' u.[i] = trees_'' s.[i]"
                          using L(14) i o' by blast
                        show "trees_'' w.[i] = trees_'' s.[i]"
                          using a b unfolding wt by (simp add: s0_def u1_def)
                      qed
                      have Lne: "L' \<noteq> []"
                        using l2 by auto
                      have MC: "0 \<le> mc" "mc < E" "nat mc \<in> set L'" "\<forall>x \<in> set L'. x \<le> nat mc"
                        using L(8,10) Lne by simp_all
                      have HM: "1 \<le> hm - 1" "hm - 1 < 573"
                        using hmb by simp_all
                      have sw: "0 \<le> sint (wid (rid T))"
                        using sint_wid[OF rT] by simp
                      have NN: "\<forall>i. hm - 1 \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' w.[i])"
                      proof (intro allI impI)
                        fix i :: nat
                        assume i: "hm - 1 \<le> i \<and> i < 573"
                        show "0 \<le> sint (heap_'' w.[i])"
                        proof (cases "i = hm - 1")
                          case True
                          then show ?thesis
                            using sw hmb unfolding wh by simp
                        next
                          case False
                          then have "hm \<le> i"
                            using i hmb by linarith
                          then show ?thesis
                            using ff(7) i False unfolding wh hm_def[symmetric] by simp
                        qed
                      qed
                      have AF: "aforest (nat E) (set L') (nat nd) [T] (map (hv w) [Suc (hm - 1)..<573]) (dad tr w)"
                      proof -
                        have a: "Suc (hm - 1) = hm"
                          using hmb by simp
                        have b: "map (hv w) [hm..<573] = map (hv t2) [hm..<573]"
                        proof (rule map_cong)
                          fix x
                          assume "x \<in> set [hm..<573]"
                          then have x: "hm \<le> x" "x < 573"
                            by simp_all
                          then have "hm - 1 \<noteq> x"
                            using hmb by linarith
                          then show "hv w x = hv t2 x"
                            using x unfolding hv_def wh by simp
                        qed simp
                        have c: "dad tr w = dad tr t2"
                          by (rule ext) (simp add: dad_def wt)
                        show ?thesis
                          unfolding a b c using ff(8) unfolding hm_def .
                      qed
                      have HV: "hv w (hm - 1) = rid T"
                        using hmb nat_sint_wid[OF rT] unfolding hv_def wh by simp
                      have S1: "2 \<le> card (set L')"
                        using cL l2' by simp
                      have S2: "\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<in> set L'"
                      proof (intro allI impI)
                        fix k
                        assume k: "k < nat E" "freq_C (trees_'' s.[nat tr + k]) \<noteq> 0"
                        then have "k \<in> set (Lf (nat E))"
                          unfolding Lf_def fq_def by simp
                        then show "k \<in> set L'"
                          using L(3) by blast
                      qed
                      have S3: "\<forall>k < nat E. k \<notin> set L' \<longrightarrow> len_C (trees_'' w.[nat tr + k]) = 0"
                      proof (intro allI impI)
                        fix k
                        assume k: "k < nat E" "k \<notin> set L'"
                        have kb: "nat tr + k < 991"
                          using k(1) df(1,2,3) by linarith
                        have "len_C (trees_'' t2.[nat tr + k]) = len_C (trees_'' s0.[nat tr + k])"
                          by (rule mfr_len[OF M kb])
                        also have "\<dots> = len_C (trees_'' u.[nat tr + k])"
                          by (simp add: s0_def u1_def)
                        also have "\<dots> = 0"
                          using L(13) k by blast
                        finally show "len_C (trees_'' w.[nat tr + k]) = 0"
                          unfolding wt .
                      qed
                      have fqe: "fq k = freq_C (trees_'' s.[nat tr + k])" for k
                        unfolding fq_def ..
                      have e1: "set (filter (\<lambda>k. fq k \<noteq> 0) L') = set (Lf (nat E))"
                        using L(2,3) unfolding Lf_def by auto
                      have l1': "length (filter (\<lambda>k. fq k \<noteq> 0) L') = length (Lf (nat E))"
                      proof -
                        have "distinct (Lf (nat E))"
                          unfolding Lf_def by simp
                        then show ?thesis
                          using distinct_card[OF distinct_filter[OF L(1)], of "\<lambda>k. fq k \<noteq> 0"] distinct_card[of "Lf (nat E)"] e1 by simp
                      qed
                      have cL0: "length (filter (\<lambda>k. fq k = 0) L') \<le> 2"
                        using sum_length_filter_compl[of "\<lambda>k. fq k \<noteq> 0" L'] l1' L(4) by simp
                      have cf: "card {k \<in> set L'. freq_C (trees_'' s.[nat tr + k]) = 0} = length (filter (\<lambda>k. fq k = 0) L')"
                        using distinct_card[OF distinct_filter[OF L(1)], of "\<lambda>k. fq k = 0"] unfolding fqe by (simp add: set_filter)
                      have sf: "(\<Sum>k \<in> {k \<in> set L'. freq_C (trees_'' s.[nat tr + k]) = 0}. uint (len_C (trees_'' s.[nat st + k]))) =
                          (\<Sum>k\<leftarrow>filter (\<lambda>k. fq k = 0) L'. uint (len_C (trees_'' s.[nat st + k])))"
                        using sum_list_distinct_conv_sum_set[OF distinct_filter[OF L(1)], of "\<lambda>k. uint (len_C (trees_'' s.[nat st + k]))" "\<lambda>k. fq k = 0"]
                        unfolding fqe by (simp add: set_filter)
                      have S4: "\<forall>k \<in> set L'. freq_C (trees_'' s.[nat tr + k]) = 0 \<longrightarrow> freq_C (trees_'' w.[nat tr + k]) = 1"
                      proof (intro ballI impI)
                        fix k
                        assume k: "k \<in> set L'" "freq_C (trees_'' s.[nat tr + k]) = 0"
                        have kE: "k < nat E"
                          using L(2) k(1) by blast
                        have "freq_C (trees_'' t2.[nat tr + k]) = freq_C (trees_'' s0.[nat tr + k])"
                          using M kE unfolding mfr_def by blast
                        then show "freq_C (trees_'' w.[nat tr + k]) = 1"
                          using L(15) k unfolding wt fqe by (simp add: s0_def u1_def)
                      qed
                      have ow: "opt_len_'' w = opt_len_'' u" "static_len_'' w = static_len_'' u"
                        using arg_cong[OF M[unfolded mfr_def, THEN conjunct1], of opt_len_'']
                          arg_cong[OF M[unfolded mfr_def, THEN conjunct1], of static_len_'']
                        by (simp_all add: w_def mf_erase_def s0_def u1_def)
                      have S5: "card {k \<in> set L'. freq_C (trees_'' s.[nat tr + k]) = 0} \<le> 2"
                        using cL0 cf by simp
                      have S6: "opt_len_'' w = opt_len_'' s - word_of_nat (card {k \<in> set L'. freq_C (trees_'' s.[nat tr + k]) = 0})"
                        using ow L(16) cf by simp
                      have S7: "static_len_'' w = static_len_'' s - word_of_int (if st = - 1 then 0 else
                          \<Sum>k \<in> {k \<in> set L'. freq_C (trees_'' s.[nat tr + k]) = 0}. uint (len_C (trees_'' s.[nat st + k])))"
                        using ow L(17) sf by simp
                      have S8: "\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow>
                          freq_C (trees_'' w.[nat tr + k]) = freq_C (trees_'' s.[nat tr + k])"
                      proof (intro allI impI)
                        fix k
                        assume k: "k < nat E" "freq_C (trees_'' s.[nat tr + k]) \<noteq> 0"
                        have "freq_C (trees_'' t2.[nat tr + k]) = freq_C (trees_'' s0.[nat tr + k])"
                          using M k(1) unfolding mfr_def by blast
                        then show "freq_C (trees_'' w.[nat tr + k]) = freq_C (trees_'' s.[nat tr + k])"
                          using L(18) k unfolding wt fqe by (simp add: s0_def u1_def)
                      qed
                      have P: "bt_post s d mc w"
                        unfolding bt_post_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] st_def[symmetric] hmw
                        by (intro conjI exI[of _ "set L'"] exI[of _ "nat nd"] exI[of _ T] E1 TR MC HM NN AF HV S1 S2 S3 S4 S5 S6 S7 S8)
                      show ?thesis
                        unfolding W(1)
                        apply simp
                        apply runs_to_vcg
                        subgoal using hmv hmb by (simp add: INT_MAX_def)
                        subgoal using hmv hmb by (simp add: INT_MAX_def)
                        subgoal using dm hmb by (simp add: word_sless_alt)
                        subgoal using dm hmb by (simp add: word_sle_eq)
                        unfolding um
                        apply (rule HG[folded D_def tr_def])
                        subgoal using P unfolding w_def by assumption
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
    done
qed

end

end
