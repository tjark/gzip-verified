theory Zip_Pqdownheap
  imports Zip_Compress_Block Huffman_Tree "HOL-Library.Multiset"
begin

section \<open>\<open>pqdownheap\<close> permutes the heap\<close>

definition hlist :: "nat \<Rightarrow> 32 signed word[573] \<Rightarrow> 32 signed word list" where
  "hlist hl A = map (\<lambda>i. A.[i]) [1..<Suc hl]"

definition hperm :: "nat \<Rightarrow> 32 signed word[573] \<Rightarrow> 32 signed word[573] \<Rightarrow> bool" where
  "hperm hl A B \<longleftrightarrow> mset (hlist hl A) = mset (hlist hl B) \<and> (\<forall>i < 573. (i = 0 \<or> hl < i) \<longrightarrow> A.[i] = B.[i])"

definition hp_ok :: "int \<Rightarrow> nat \<Rightarrow> 32 signed word[573] \<Rightarrow> bool" where
  "hp_ok tree hl A \<longleftrightarrow> (\<forall>i. 1 \<le> i \<and> i \<le> hl \<longrightarrow> 0 \<le> sint (A.[i]) \<and> sint (A.[i]) < 573 \<and> tree + sint (A.[i]) < 991)"

lemma hperm_refl [simp]: "hperm hl A A"
  by (simp add: hperm_def)

lemma hperm_trans: "hperm hl A B \<Longrightarrow> hperm hl B C \<Longrightarrow> hperm hl A C"
  by (simp add: hperm_def)

lemma hlist_update:
  assumes "1 \<le> k" "k \<le> hl" "hl < 573"
  shows "hlist hl (Arrays.update A k x) = (hlist hl A)[k - 1 := x]"
  by (rule nth_equalityI) (use assms in \<open>auto simp: hlist_def nth_list_update simp del: upt_Suc\<close>)

lemma hlist_nth: "1 \<le> i \<Longrightarrow> i \<le> hl \<Longrightarrow> hlist hl A ! (i - 1) = A.[i]"
  by (simp add: hlist_def del: upt_Suc)

lemma length_hlist [simp]: "length (hlist hl A) = hl"
  by (simp add: hlist_def)

lemma hperm_swap:
  assumes "1 \<le> k" "k < j" "j \<le> hl" "hl < 573"
  shows "hperm hl (Arrays.update (Arrays.update A k (A.[j])) j v) (Arrays.update A k v)"
proof -
  define X where "X = hlist hl A"
  have a: "hlist hl (Arrays.update (Arrays.update A k (A.[j])) j v) = X[k - 1 := X ! (j - 1), j - 1 := v]"
  proof -
    have "hlist hl A ! (j - Suc 0) = A.[j]"
      using hlist_nth[of j hl A] assms by simp
    then show ?thesis
      using assms by (simp add: hlist_update X_def list_update_swap)
  qed
  have b: "hlist hl (Arrays.update A k v) = X[k - 1 := v]"
    using assms by (simp add: hlist_update X_def)
  have l: "k - 1 < length X" "j - 1 < length X" "k - 1 \<noteq> j - 1"
    using assms by (simp_all add: X_def)
  have "mset (X[k - 1 := X ! (j - 1), j - 1 := v]) = mset (X[k - 1 := v])"
    using l by (simp add: mset_update nth_list_update)
  moreover have "\<forall>i < 573. (i = 0 \<or> hl < i) \<longrightarrow>
      (Arrays.update (Arrays.update A k (A.[j])) j v).[i] = (Arrays.update A k v).[i]"
    using assms by auto
  ultimately show ?thesis
    unfolding hperm_def a b by simp
qed

lemma hp_ok_hperm:
  assumes "hperm hl B A" "hp_ok tree hl A"
  shows "hp_ok tree hl B"
  unfolding hp_ok_def
proof (intro allI impI)
  fix i
  assume i: "1 \<le> i \<and> i \<le> hl"
  have "i \<in> set [1..<Suc hl]"
    using i by (simp del: upt_Suc)
  then have "B.[i] \<in> set (hlist hl B)"
    unfolding hlist_def set_map by (rule imageI)
  also have "set (hlist hl B) = set (hlist hl A)"
    using assms(1) unfolding hperm_def by (metis set_mset_mset)
  finally obtain i' where "1 \<le> i'" "i' \<le> hl" "B.[i] = A.[i']"
    unfolding hlist_def by (auto simp del: upt_Suc)
  then show "0 \<le> sint (B.[i]) \<and> sint (B.[i]) < 573 \<and> tree + sint (B.[i]) < 991"
    using assms(2) unfolding hp_ok_def by simp
qed

context zip_pre
begin

theorem pqdownheap'_correct:
  fixes s :: lifted_globals and tree k :: int
  assumes tr: "0 \<le> tree" and k: "1 \<le> k" "k \<le> sint (heap_len_'' s)" and hl: "sint (heap_len_'' s) \<le> 572"
    and ok: "hp_ok tree (nat (sint (heap_len_'' s))) (heap_'' s)"
  shows "pqdownheap' tree k \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and>
    (\<exists>A. t = heap_''_update (\<lambda>_. A) s \<and> hperm (nat (sint (heap_len_'' s))) A (heap_'' s))\<rbrace>"
proof -
  define L where "L = sint (heap_len_'' s)"
  define n where "n = nat L"
  define H where "H = heap_'' s"
  define v where "v = H.[nat k]"
  define P where "P = (\<lambda>k' (t :: lifted_globals). 1 \<le> k' \<and> k' \<le> L \<and>
    (\<exists>A. t = heap_''_update (\<lambda>_. A) s \<and> hperm n (Arrays.update A (nat k') v) H))"
  define I where "I = (\<lambda>r (t :: lifted_globals). (\<forall>j k'. r = Result (j, k') \<longrightarrow> j = 2 * k' \<and> P k' t) \<and>
    (\<forall>k'. r = Exn k' \<longrightarrow> P k' t))"
  have P0: "P k (heap_''_update (\<lambda>_. heap_'' s) s)"
    unfolding P_def
    apply (intro conjI)
      apply (simp add: k(1))
     apply (simp add: k(2) L_def)
    apply (rule exI[of _ "heap_'' s"])
    by (simp add: v_def H_def)
  show ?thesis
    unfolding pqdownheap'_def ct_norm
    apply runs_to_vcg
    subgoal using k hl by simp
    subgoal using k by simp
    subgoal using k hl by simp
    apply (rule runs_to_whileLoop_exn[where I = I and R = "measure (\<lambda>((j, k'), t :: lifted_globals). nat (600 - k'))"])
    subgoal by simp
    subgoal using P0 unfolding I_def by simp
    subgoal premises p for a t'
    proof -
      obtain j k' where a: "a = (j, k')"
        by (cases a)
      have "P k' t'"
        using p(2) unfolding a I_def by simp
      then obtain A where pk: "1 \<le> k'" "k' \<le> L" "t' = heap_''_update (\<lambda>_. A) s"
          "hperm n (Arrays.update A (nat k') v) H"
        unfolding P_def by blast
      show ?thesis
        unfolding a pk(3)
        apply simp
        apply runs_to_vcg
        using pk hl unfolding n_def L_def H_def v_def by (auto simp: comp_def)
    qed
    subgoal premises p for e t'
    proof -
      have "P e t'"
        using p unfolding I_def by simp
      then obtain A where pk: "1 \<le> e" "e \<le> L" "t' = heap_''_update (\<lambda>_. A) s"
          "hperm n (Arrays.update A (nat e) v) H"
        unfolding P_def by blast
      show ?thesis
        unfolding pk(3)
        apply runs_to_vcg
        using pk hl unfolding n_def L_def H_def v_def by (auto simp: comp_def runs_to_iff)
    qed
    subgoal premises p for a t'
    proof -
      obtain j k' where a: "a = (j, k')"
        by (cases a)
      have jk: "j = 2 * k'" and "P k' t'"
        using p(2) unfolding a I_def by simp_all
      then obtain A where pk: "1 \<le> k'" "k' \<le> L" "t' = heap_''_update (\<lambda>_. A) s"
          "hperm n (Arrays.update A (nat k') v) H"
        unfolding P_def by blast
      have jL: "j \<le> L"
        using p(1) unfolding a pk(3) L_def by simp
      have ok': "hp_ok tree n (Arrays.update A (nat k') v)"
        using hp_ok_hperm[OF pk(4)] ok unfolding n_def L_def H_def by simp
      have kj: "k' < j" "0 \<le> k'"
        using jk pk(1) by simp_all
      have L572: "L \<le> 572"
        using hl unfolding L_def .
      have vj: "0 \<le> sint (A.[nat j])" "sint (A.[nat j]) < 573" "tree + sint (A.[nat j]) < 991"
      proof -
        have e: "(Arrays.update A (nat k') v).[nat j] = A.[nat j]"
          using kj jL L572 by simp
        have c: "1 \<le> nat j \<and> nat j \<le> n"
          using kj jL pk(1) unfolding n_def by (auto simp: le_nat_iff intro: nat_mono)
        have "0 \<le> sint ((Arrays.update A (nat k') v).[nat j]) \<and> sint ((Arrays.update A (nat k') v).[nat j]) < 573 \<and>
            tree + sint ((Arrays.update A (nat k') v).[nat j]) < 991"
          using ok' c unfolding hp_ok_def by blast
        then show "0 \<le> sint (A.[nat j])" "sint (A.[nat j]) < 573" "tree + sint (A.[nat j]) < 991"
          unfolding e by simp_all
      qed
      have vj1: "j < L \<Longrightarrow> 0 \<le> sint (A.[Suc (nat j)]) \<and> sint (A.[Suc (nat j)]) < 573 \<and>
          tree + sint (A.[Suc (nat j)]) < 991"
      proof -
        assume jl: "j < L"
        have e: "(Arrays.update A (nat k') v).[Suc (nat j)] = A.[Suc (nat j)]"
          using kj jl L572 by simp
        have c: "1 \<le> Suc (nat j) \<and> Suc (nat j) \<le> n"
          using kj jl pk(1) unfolding n_def by (auto simp: le_nat_iff intro: nat_mono)
        have "0 \<le> sint ((Arrays.update A (nat k') v).[Suc (nat j)]) \<and>
            sint ((Arrays.update A (nat k') v).[Suc (nat j)]) < 573 \<and>
            tree + sint ((Arrays.update A (nat k') v).[Suc (nat j)]) < 991"
          using ok' c unfolding hp_ok_def by blast
        then show ?thesis
          unfolding e .
      qed
      have vv: "0 \<le> sint v" "sint v < 573" "tree + sint v < 991"
      proof -
        have c: "1 \<le> nat k \<and> nat k \<le> nat (sint (heap_len_'' s))"
          using k by (auto simp: le_nat_iff intro: nat_mono)
        have "0 \<le> sint (heap_'' s.[nat k]) \<and> sint (heap_'' s.[nat k]) < 573 \<and> tree + sint (heap_'' s.[nat k]) < 991"
          using ok c unfolding hp_ok_def by blast
        then show "0 \<le> sint v" "sint v < 573" "tree + sint v < 991"
          unfolding v_def H_def by simp_all
      qed
      have idx1: "j < 572 \<Longrightarrow> unat (word_of_int j + 1 :: 32 signed word) = Suc (nat j)"
      proof -
        assume a: "j < 572"
        have e: "(word_of_int j + 1 :: 32 signed word) = of_int (j + 1)"
          by simp
        show ?thesis
          unfolding e using a kj unat_of_int_small[where 'a = "32 signed" and x = "j + 1"] by simp
      qed
      have Pstep: "P j' (heap_''_update (\<lambda>_. Arrays.update A (nat k') (A.[nat j'])) s)"
        if "k' < j'" "j' \<le> L" for j'
      proof -
        have "hperm n (Arrays.update (Arrays.update A (nat k') (A.[nat j'])) (nat j') v) (Arrays.update A (nat k') v)"
          by (rule hperm_swap) (use that pk(1) L572 in \<open>simp_all add: n_def\<close>)
        then have "hperm n (Arrays.update (Arrays.update A (nat k') (A.[nat j'])) (nat j') v) H"
          using pk(4) by (rule hperm_trans)
        then show ?thesis
          unfolding P_def using that pk(1) by auto
      qed
      have n1: "nat (2 * k' + 1) = Suc (nat (2 * k'))"
        using kj by simp
      have P1: "2 * k' + 1 \<le> L \<Longrightarrow>
          P (2 * k' + 1) (heap_''_update (\<lambda>_. Arrays.update A (nat k') (A.[Suc (nat (2 * k'))])) s)"
        using Pstep[of "2 * k' + 1"] kj unfolding n1 by simp
      have Pk': "P k' (heap_''_update (\<lambda>_. A) s)"
        using \<open>P k' t'\<close> unfolding pk(3) .
      have P2: "j < sint (heap_len_'' s) \<Longrightarrow>
          P (j + 1) (heap_''_update (\<lambda>_. Arrays.update A (nat k') (A.[nat (j + 1)])) s)"
        using Pstep[of "j + 1"] kj unfolding L_def by simp
      have vs: "sint v = sint (heap_'' s.[nat k])"
        unfolding v_def H_def ..
      have jn: "j < sint (heap_len_'' s) \<Longrightarrow> j < 572 \<and>
          0 \<le> tree + sint (A.[unat (word_of_int j + 1 :: 32 signed word)]) \<and>
          tree + sint (A.[unat (word_of_int j + 1 :: 32 signed word)]) < 991 \<and>
          0 \<le> sint (A.[unat (word_of_int j + 1 :: 32 signed word)]) \<and>
          sint (A.[unat (word_of_int j + 1 :: 32 signed word)]) < 573 \<and>
          0 \<le> sint (A.[nat (j + 1)]) \<and> sint (A.[nat (j + 1)]) < 573 \<and>
          0 \<le> tree + sint (A.[nat (j + 1)]) \<and> tree + sint (A.[nat (j + 1)]) < 991"
      proof -
        assume "j < sint (heap_len_'' s)"
        then have jl: "j < L"
          unfolding L_def .
        then have j5: "j < 572"
          using L572 by linarith
        have e: "nat (j + 1) = Suc (nat j)"
          using kj by simp
        show ?thesis
          unfolding e idx1[OF j5] using j5 vj1[OF jl] tr by simp
      qed
      show ?thesis
        unfolding a pk(3) prod.case
        apply runs_to_vcg
        unfolding I_def
        by (solves \<open>use vj vj1 vv idx1 Pstep P1 P2 n1 jL kj L572 jk Pk' tr in \<open>simp (no_asm_simp) add: comp_def L_def[symmetric] v_def[unfolded H_def, symmetric] INT_MAX_def\<close>\<close> |
            solves \<open>use kj jL L572 jk vj vj1 tr in linarith\<close> |
            solves \<open>blast dest: jn\<close> |
            use vj vj1 vv idx1 Pstep P1 n1 jL kj L572 jk Pk' tr in \<open>simp add: comp_def L_def[symmetric] v_def[unfolded H_def, symmetric] INT_MAX_def\<close>)+
    qed
    done
qed

end

end
