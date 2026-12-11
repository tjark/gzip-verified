theory Huffman_Tree
  imports Gzip.Deflate_Spec "HOL-Library.Multiset"
begin

section \<open>Code lengths from Huffman trees with a length limit\<close>

text \<open>
  \<open>build_tree\<close> combines nodes into a full binary tree; \<open>gen_bitlen\<close> gives every node the
  length \<open>min depth max_length\<close> and then repairs the code.  The identity below shows how far
  the clamped lengths exceed the Kraft sum: by half the number of clamped nodes.
\<close>

datatype htree = Leaf nat | Node nat htree htree

fun rid :: "htree \<Rightarrow> nat" where
  "rid (Leaf x) = x"
| "rid (Node x l r) = x"

text \<open>All nodes and the leaves with their depths, the root at depth \<open>d\<close>.\<close>

fun dps :: "nat \<Rightarrow> htree \<Rightarrow> (nat \<times> nat) list" where
  "dps d (Leaf x) = [(x, d)]"
| "dps d (Node x l r) = (x, d) # dps (Suc d) l @ dps (Suc d) r"

fun lps :: "nat \<Rightarrow> htree \<Rightarrow> (nat \<times> nat) list" where
  "lps d (Leaf x) = [(x, d)]"
| "lps d (Node x l r) = lps (Suc d) l @ lps (Suc d) r"

definition ovf :: "nat \<Rightarrow> nat \<Rightarrow> htree \<Rightarrow> nat" where
  "ovf mx d t = length (filter (\<lambda>(x, e). mx < e) (dps d t))"

lemma ovf_Leaf [simp]: "ovf mx d (Leaf x) = (if mx < d then 1 else 0)"
  by (simp add: ovf_def)

lemma ovf_Node [simp]: "ovf mx d (Node x l r) = (if mx < d then 1 else 0) + ovf mx (Suc d) l + ovf mx (Suc d) r"
  by (simp add: ovf_def)

lemma lps_depth: "(x, e) \<in> set (lps d t) \<Longrightarrow> d \<le> e"
  by (induction d t rule: lps.induct) fastforce+

lemma lps_ne: "lps d t \<noteq> []"
  by (induction d t rule: lps.induct) simp_all

theorem kraft_clamp:
  "(\<Sum>(x, e)\<leftarrow>lps d t. 2 ^ (mx + 1 - min e mx) :: nat) = 2 ^ (mx + 1 - d) + ovf mx d t"
proof (induction t arbitrary: d)
  case (Leaf x)
  then show ?case
    by (cases "mx < d") (simp_all add: min_def)
next
  case (Node x l r)
  have "(\<Sum>(x, e)\<leftarrow>lps d (Node x l r). 2 ^ (mx + 1 - min e mx) :: nat) =
      2 ^ (mx + 1 - Suc d) + 2 ^ (mx + 1 - Suc d) + ovf mx (Suc d) l + ovf mx (Suc d) r"
    using Node.IH[of "Suc d"] by simp
  moreover have "(2 :: nat) ^ (mx + 1 - Suc d) + 2 ^ (mx + 1 - Suc d) = 2 ^ (mx + 1 - d) + (if mx < d then 1 else 0)"
  proof (cases "mx < d")
    case True
    then show ?thesis
      by simp
  next
    case False
    then have "mx + 1 - d = Suc (mx + 1 - Suc d)"
      by simp
    then show ?thesis
      using False by simp
  qed
  ultimately show ?case
    by simp
qed

lemma ovf_deep: "mx < d \<Longrightarrow> ovf mx d t + 1 = 2 * length (lps d t)"
proof (induction t arbitrary: d)
  case (Leaf x)
  then show ?case
    by simp
next
  case (Node x l r)
  have "ovf mx (Suc d) l + 1 = 2 * length (lps (Suc d) l)" "ovf mx (Suc d) r + 1 = 2 * length (lps (Suc d) r)"
    using Node by simp_all
  then show ?case
    using Node.prems by simp
qed

lemma ovf_le: "ovf mx d t \<le> 2 * length (filter (\<lambda>(x, e). mx \<le> e) (lps d t))"
proof (induction t arbitrary: d)
  case (Leaf x)
  then show ?case
    by simp
next
  case (Node x l r)
  show ?case
  proof (cases "mx < d")
    case True
    have "\<forall>p \<in> set (lps d (Node x l r)). (\<lambda>(x, e). mx \<le> e) p"
      using lps_depth[of _ _ d "Node x l r"] True by fastforce
    then have "filter (\<lambda>(x, e). mx \<le> e) (lps d (Node x l r)) = lps d (Node x l r)"
      by (simp only: filter_True)
    then show ?thesis
      using ovf_deep[OF True, of "Node x l r"] by simp
  next
    case False
    then show ?thesis
      using Node.IH[of "Suc d"] by simp
  qed
qed

lemma even_sum_list': "(\<And>p. p \<in> set xs \<Longrightarrow> even (f p :: nat)) \<Longrightarrow> even (\<Sum>p\<leftarrow>xs. f p)"
  by (induction xs) simp_all

text \<open>With the root at depth 0, the number of clamped nodes is even.\<close>

lemma ovf_even:
  assumes "1 \<le> mx"
  shows "even (ovf mx 0 t)"
proof -
  have "even (\<Sum>(x, e)\<leftarrow>lps 0 t. 2 ^ (mx + 1 - min e mx) :: nat)"
  proof (rule even_sum_list')
    fix p
    assume "p \<in> set (lps 0 t)"
    show "even ((case p of (x, e) \<Rightarrow> 2 ^ (mx + 1 - min e mx)) :: nat)"
      by (cases p) simp
  qed
  then show ?thesis
    unfolding kraft_clamp using assms by simp
qed


subsection \<open>Structure\<close>

fun edges :: "htree \<Rightarrow> (nat \<times> nat) list" where
  "edges (Leaf x) = []"
| "edges (Node x l r) = (rid l, x) # (rid r, x) # edges l @ edges r"

fun nids :: "htree \<Rightarrow> nat list" where
  "nids (Leaf x) = []"
| "nids (Node x l r) = x # nids l @ nids r"

definition ids :: "htree \<Rightarrow> nat list" where
  "ids t = map fst (dps 0 t)"

definition lids :: "htree \<Rightarrow> nat list" where
  "lids t = map fst (lps 0 t)"

lemma map_fst_dps0: "map fst (dps d t) = map fst (dps 0 t)"
  by (induction t arbitrary: d) (simp_all, metis)

lemma map_fst_lps0: "map fst (lps d t) = map fst (lps 0 t)"
  by (induction t arbitrary: d) (simp_all, metis)

lemma map_fst_dps: "map fst (dps d t) = map fst (dps e t)"
  by (metis map_fst_dps0)

lemma ids_simps [simp]:
  "ids (Leaf x) = [x]" "ids (Node x l r) = x # ids l @ ids r"
  unfolding ids_def by (simp_all add: map_fst_dps0[of "Suc 0"])

lemma lids_simps [simp]:
  "lids (Leaf x) = [x]" "lids (Node x l r) = lids l @ lids r"
  unfolding lids_def by (simp_all add: map_fst_lps0[of "Suc 0"])

lemma rid_in_ids: "rid t \<in> set (ids t)"
  by (cases t) simp_all

lemma set_ids: "set (ids t) = set (lids t) \<union> set (nids t)"
  by (induction t) auto

lemma lps_in_dps: "p \<in> set (lps d t) \<Longrightarrow> p \<in> set (dps d t)"
  by (induction d t rule: lps.induct) auto

lemma root_dps: "(rid t, d) \<in> set (dps d t)"
  by (cases t) simp_all

lemma dps_fst: "(x, e) \<in> set (dps d t) \<Longrightarrow> x \<in> set (ids t)"
  unfolding ids_def using map_fst_dps[of 0 t d] by (metis fst_conv image_eqI list.set_map)

lemma ids_dps: "x \<in> set (ids t) \<Longrightarrow> \<exists>e. (x, e) \<in> set (dps d t)"
  unfolding ids_def using map_fst_dps[of 0 t d] by (metis (no_types, lifting) imageE list.set_map prod.collapse)

lemma edges_ids_snd: "(c, p) \<in> set (edges t) \<Longrightarrow> p \<in> set (ids t)"
  by (induction t) (auto simp: rid_in_ids)

lemma edges_ids_fst: "(c, p) \<in> set (edges t) \<Longrightarrow> c \<in> set (ids t)"
  by (induction t) (auto simp: rid_in_ids)

lemma edge_depth:
  assumes "(c, p) \<in> set (edges t)" "distinct (ids t)" "(p, e) \<in> set (dps d t)"
  shows "(c, Suc e) \<in> set (dps d t)"
  using assms
proof (induction t arbitrary: d)
  case (Leaf x)
  then show ?case
    by simp
next
  case (Node x l r)
  have dl: "distinct (ids l)" "distinct (ids r)" "x \<notin> set (ids l)" "x \<notin> set (ids r)"
      "set (ids l) \<inter> set (ids r) = {}"
    using Node.prems(2) by auto
  consider (a) "c = rid l" "p = x" | (b) "c = rid r" "p = x" | (c) "(c, p) \<in> set (edges l)"
    | (d) "(c, p) \<in> set (edges r)"
    using Node.prems(1) by auto
  then show ?case
  proof cases
    case a
    then have "e = d"
      using Node.prems(3) dl dps_fst by fastforce
    then show ?thesis
      using a root_dps[of l "Suc d"] by simp
  next
    case b
    then have "e = d"
      using Node.prems(3) dl dps_fst by fastforce
    then show ?thesis
      using b root_dps[of r "Suc d"] by simp
  next
    case c
    have "(p, e) \<in> set (dps (Suc d) l)"
    proof -
      have pl: "p \<in> set (ids l)"
        using c by (rule edges_ids_snd)
      then have "p \<noteq> x" "p \<notin> set (ids r)"
        using dl(3,5) by auto
      then show ?thesis
        using Node.prems(3) dps_fst by auto
    qed
    then show ?thesis
      using Node.IH(1)[OF c dl(1)] by simp
  next
    case d
    have "(p, e) \<in> set (dps (Suc d) r)"
    proof -
      have "p \<noteq> x"
        using d dl(4) by (metis edges_ids_snd)
      moreover have "p \<notin> set (ids l)"
        using d dl(5) by (metis disjoint_iff edges_ids_snd)
      ultimately show ?thesis
        using Node.prems(3) dps_fst by auto
    qed
    then show ?thesis
      using Node.IH(2)[OF d dl(2)] by simp
  qed
qed


subsection \<open>Forests during the merging\<close>

definition aforest :: "nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> htree list \<Rightarrow> nat list \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool" where
  "aforest elems S nd Ts Rl D \<longleftrightarrow> (let A = concat (map ids Ts); rs = map rid Ts in
     distinct A \<and> (\<forall>x \<in> set A. x < nd) \<and> set (concat (map nids Ts)) = {elems..<nd} \<and>
     set (concat (map lids Ts)) = S \<and> (\<forall>x \<in> S. x < elems) \<and> elems \<le> nd \<and>
     length Ts + (nd - elems) = card S \<and>
     distinct Rl \<and> set Rl = set A - set rs \<and>
     (\<forall>(c, p) \<in> set (concat (map edges Ts)). D c = p) \<and>
     (\<forall>i < length Rl. D (Rl ! i) \<in> set rs \<or> (\<exists>i' < i. Rl ! i' = D (Rl ! i))))"

lemma mset_concat_map: "mset xs = mset ys \<Longrightarrow> mset (concat (map f xs)) = mset (concat (map f ys))"
proof -
  have e: "mset (concat (map f zs)) = sum_mset (image_mset (mset \<circ> f) (mset zs))" for zs
    by (induction zs) simp_all
  show "mset xs = mset ys \<Longrightarrow> mset (concat (map f xs)) = mset (concat (map f ys))"
    unfolding e by simp
qed

lemma distinct_concat_disj:
  "distinct (concat (map f xs)) \<Longrightarrow> x \<in> set xs \<Longrightarrow> y \<in> set xs \<Longrightarrow> x \<noteq> y \<Longrightarrow> set (f x) \<inter> set (f y) = {}"
  by (induction xs) auto

lemma distinct_map_sel:
  "distinct (concat (map f xs)) \<Longrightarrow> \<forall>x \<in> set xs. g x \<in> set (f x) \<Longrightarrow> distinct (map g xs)"
proof (induction xs)
  case Nil
  then show ?case
    by simp
next
  case (Cons x xs)
  have d: "set (f x) \<inter> set (concat (map f xs)) = {}" "distinct (concat (map f xs))"
    using Cons.prems(1) by simp_all
  have a: "\<forall>y \<in> set xs. g y \<in> set (f y)" "g x \<in> set (f x)"
    using Cons.prems(2) by simp_all
  have ih: "distinct (map g xs)"
    using Cons.IH d(2) a(1) by blast
  have nx: "g x \<notin> g ` set xs"
  proof
    assume "g x \<in> g ` set xs"
    then obtain y where y: "y \<in> set xs" "g x = g y"
      by blast
    have "g y \<in> set (concat (map f xs))"
      using a(1) y(1) by (simp add: set_concat) blast
    then have "g x \<in> set (concat (map f xs))"
      using y(2) by simp
    then have "g x \<in> set (f x) \<inter> set (concat (map f xs))"
      using a(2) by simp
    then show False
      using d(1) by (metis empty_iff)
  qed
  show ?case
    using ih nx by simp
qed

lemma mset_remove1_add: "x \<in> set xs \<Longrightarrow> mset xs = add_mset x (mset (remove1 x xs))"
  by (simp add: insert_DiffM)

lemma edge_child:
  assumes "(c, p) \<in> set (edges t)" "distinct (ids t)"
  shows "c \<in> set (ids t)" "c \<noteq> rid t"
proof -
  show "c \<in> set (ids t)"
    using assms(1) by (rule edges_ids_fst)
  show "c \<noteq> rid t"
    using assms
  proof (induction t)
    case (Leaf x)
    then show ?case
      by simp
  next
    case (Node x l r)
    then show ?case
      using rid_in_ids[of l] rid_in_ids[of r] edges_ids_fst[of c p l] edges_ids_fst[of c p r] by auto
  qed
qed

lemma aforest_merge:
  assumes F: "aforest elems S nd Ts Rl D" and t: "Tn \<in> set Ts" "Tm \<in> set (remove1 Tn Ts)"
    and D': "D' (rid Tn) = nd" "D' (rid Tm) = nd" "\<And>x. x \<noteq> rid Tn \<Longrightarrow> x \<noteq> rid Tm \<Longrightarrow> x < nd \<Longrightarrow> D' x = D x"
  shows "aforest elems S (Suc nd) (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)) (rid Tm # rid Tn # Rl) D'"
proof -
  define rest where "rest = remove1 Tm (remove1 Tn Ts)"
  define A where "A = concat (map ids Ts)"
  define rs where "rs = map rid Ts"
  have f: "distinct A" "\<forall>x \<in> set A. x < nd" "set (concat (map nids Ts)) = {elems..<nd}"
      "set (concat (map lids Ts)) = S" "\<forall>x \<in> S. x < elems" "elems \<le> nd" "length Ts + (nd - elems) = card S"
      "distinct Rl" "set Rl = set A - set rs" "\<forall>(c, p) \<in> set (concat (map edges Ts)). D c = p"
      "\<forall>i < length Rl. D (Rl ! i) \<in> set rs \<or> (\<exists>i' < i. Rl ! i' = D (Rl ! i))"
    using F unfolding aforest_def Let_def A_def[symmetric] rs_def[symmetric] by simp_all
  have mT: "mset Ts = add_mset Tn (add_mset Tm (mset rest))"
  proof -
    have m1: "mset Ts = add_mset Tn (mset (remove1 Tn Ts))"
      by (rule mset_remove1_add[OF t(1)])
    have m2: "mset (remove1 Tn Ts) = add_mset Tm (mset rest)"
      unfolding rest_def by (rule mset_remove1_add[OF t(2)])
    show ?thesis
      using m1 m2 by simp
  qed
  have mA: "mset A = mset (concat (map ids (Tn # Tm # rest)))"
    unfolding A_def by (rule mset_concat_map) (simp add: mT)
  define A' where "A' = concat (map ids (Node nd Tn Tm # rest))"
  have mA': "mset A' = add_mset nd (mset A)"
    unfolding A'_def mA by simp
  have sA': "set A' = insert nd (set A)"
    using arg_cong[OF mA', of set_mset] by simp
  have ndA: "nd \<notin> set A"
    using f(2) by auto
  have dA': "distinct A'"
  proof -
    have e: "mset A' = mset (nd # A)"
      unfolding mA' by simp
    have "distinct (nd # A)"
      using f(1) ndA by simp
    then show ?thesis
      using mset_eq_imp_distinct_iff[OF e] by simp
  qed
  have mrs: "mset rs = add_mset (rid Tn) (add_mset (rid Tm) (mset (map rid rest)))"
    unfolding rs_def using arg_cong[OF mT, of "image_mset rid"] by simp
  have rsA: "set rs \<subseteq> set A"
    unfolding rs_def A_def using rid_in_ids by fastforce
  have drs: "distinct rs"
    unfolding rs_def by (rule distinct_map_sel[OF f(1)[unfolded A_def]]) (simp add: rid_in_ids)
  have rnm: "rid Tn \<noteq> rid Tm" "rid Tn \<notin> set (map rid rest)" "rid Tm \<notin> set (map rid rest)"
  proof -
    have e: "mset rs = mset (rid Tn # rid Tm # map rid rest)"
      unfolding mrs by simp
    have "distinct (rid Tn # rid Tm # map rid rest)"
      using drs mset_eq_imp_distinct_iff[OF e] by simp
    then show "rid Tn \<noteq> rid Tm" "rid Tn \<notin> set (map rid rest)" "rid Tm \<notin> set (map rid rest)"
      by auto
  qed
  define rs' where "rs' = map rid (Node nd Tn Tm # rest)"
  have srs': "set rs' = insert nd (set rs - {rid Tn, rid Tm})"
  proof -
    have "set rs = insert (rid Tn) (insert (rid Tm) (set (map rid rest)))"
      using arg_cong[OF mrs, of set_mset] by simp
    then show ?thesis
      unfolding rs'_def using rnm by auto
  qed
  have edges': "set (concat (map edges (Node nd Tn Tm # rest))) =
      insert (rid Tn, nd) (insert (rid Tm, nd) (set (concat (map edges Ts))))"
  proof -
    have "mset (concat (map edges Ts)) = mset (concat (map edges (Tn # Tm # rest)))"
      by (rule mset_concat_map) (simp add: mT)
    then have "set (concat (map edges Ts)) = set (concat (map edges (Tn # Tm # rest)))"
      by (metis set_mset_mset)
    then show ?thesis
      by auto
  qed
  have child_nr: "c \<noteq> rid Tn \<and> c \<noteq> rid Tm \<and> c \<in> set A" if cp: "(c, p) \<in> set (concat (map edges Ts))" for c p
  proof -
    obtain T where T: "T \<in> set Ts" "(c, p) \<in> set (edges T)"
      using cp by auto
    have dT: "distinct (ids T)"
      using f(1) T(1) unfolding A_def by (simp add: distinct_concat_iff)
    have cT: "c \<in> set (ids T)" "c \<noteq> rid T"
      using edge_child[OF T(2) dT] by simp_all
    have cA: "c \<in> set A"
      using cT T(1) unfolding A_def by auto
    have "c \<notin> set rs"
    proof
      assume "c \<in> set rs"
      then obtain T' where T': "T' \<in> set Ts" "c = rid T'"
        unfolding rs_def by auto
      have "T' = T"
      proof (rule ccontr)
        assume "T' \<noteq> T"
        have "c \<in> set (ids T')"
          using T'(2) rid_in_ids by simp
        moreover have "distinct (concat (map ids Ts))"
          using f(1) unfolding A_def .
        ultimately show False
          using cT(1) distinct_concat_disj[of ids Ts T' T] T(1) T'(1) \<open>T' \<noteq> T\<close> by blast
      qed
      then show False
        using T'(2) cT(2) by simp
    qed
    moreover have "rid Tn \<in> set rs" "rid Tm \<in> set rs"
      using arg_cong[OF mrs, of set_mset] by simp_all
    ultimately show ?thesis
      using cA by auto
  qed
  have RlA: "x \<in> set Rl \<Longrightarrow> x \<noteq> rid Tn \<and> x \<noteq> rid Tm \<and> x < nd" for x
    using f(9) f(2) arg_cong[OF mrs, of set_mset] by auto
  show ?thesis
    unfolding aforest_def Let_def
  proof (intro conjI)
    show "distinct (concat (map ids (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts))))"
      using dA' unfolding A'_def rest_def .
    show "\<forall>x \<in> set (concat (map ids (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)))). x < Suc nd"
      using sA' f(2) unfolding A'_def rest_def by auto
    show "set (concat (map nids (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)))) = {elems..<Suc nd}"
    proof -
      have "mset (concat (map nids Ts)) = mset (concat (map nids (Tn # Tm # rest)))"
        by (rule mset_concat_map) (simp add: mT)
      then have "set (concat (map nids Ts)) = set (concat (map nids (Tn # Tm # rest)))"
        by (metis set_mset_mset)
      then show ?thesis
        using f(3,6) unfolding rest_def by auto
    qed
    show "set (concat (map lids (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)))) = S"
    proof -
      have "mset (concat (map lids Ts)) = mset (concat (map lids (Tn # Tm # rest)))"
        by (rule mset_concat_map) (simp add: mT)
      then have "set (concat (map lids Ts)) = set (concat (map lids (Tn # Tm # rest)))"
        by (metis set_mset_mset)
      then show ?thesis
        using f(4) unfolding rest_def by auto
    qed
    show "\<forall>x \<in> S. x < elems" "elems \<le> Suc nd"
      using f(5,6) by simp_all
    show "length (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)) + (Suc nd - elems) = card S"
    proof -
      have "length Ts = Suc (Suc (length rest))"
        using arg_cong[OF mT, of size] by simp
      then show ?thesis
        using f(6,7) unfolding rest_def by simp
    qed
    show "distinct (rid Tm # rid Tn # Rl)"
      using f(8) RlA rnm(1) by auto
    show "set (rid Tm # rid Tn # Rl) = set (concat (map ids (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)))) -
        set (map rid (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)))"
    proof -
      have "rid Tn \<in> set A" "rid Tm \<in> set A"
        using rsA arg_cong[OF mrs, of set_mset] by auto
      then show ?thesis
        using sA' srs' f(9) ndA rnm unfolding A'_def rs'_def rest_def by auto
    qed
    show "\<forall>(c, p) \<in> set (concat (map edges (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)))). D' c = p"
    proof
      fix e
      assume "e \<in> set (concat (map edges (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts))))"
      then consider "e = (rid Tn, nd)" | "e = (rid Tm, nd)" | "e \<in> set (concat (map edges Ts))"
        using edges' unfolding rest_def by auto
      then show "case e of (c, p) \<Rightarrow> D' c = p"
      proof cases
        case 3
        obtain c p where e: "e = (c, p)"
          by (cases e)
        have "c \<noteq> rid Tn" "c \<noteq> rid Tm" "c < nd" "D c = p"
          using child_nr[of c p] 3 f(2) f(10) unfolding e by auto
        then show ?thesis
          using D'(3) unfolding e by simp
      qed (use D' in simp_all)
    qed
    show "\<forall>i < length (rid Tm # rid Tn # Rl). D' ((rid Tm # rid Tn # Rl) ! i) \<in>
        set (map rid (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts))) \<or>
        (\<exists>i' < i. (rid Tm # rid Tn # Rl) ! i' = D' ((rid Tm # rid Tn # Rl) ! i))"
    proof (intro allI impI)
      fix i
      assume i: "i < length (rid Tm # rid Tn # Rl)"
      show "D' ((rid Tm # rid Tn # Rl) ! i) \<in> set (map rid (Node nd Tn Tm # remove1 Tm (remove1 Tn Ts))) \<or>
          (\<exists>i' < i. (rid Tm # rid Tn # Rl) ! i' = D' ((rid Tm # rid Tn # Rl) ! i))"
      proof (cases "i < 2")
        case True
        then show ?thesis
          using D'(1,2) by (cases i) (simp_all add: less_Suc_eq)
      next
        case False
        define k where "k = i - 2"
        have k: "i = Suc (Suc k)" "k < length Rl"
          using False i unfolding k_def by simp_all
        have x: "Rl ! k \<noteq> rid Tn" "Rl ! k \<noteq> rid Tm" "Rl ! k < nd"
          using RlA[of "Rl ! k"] k(2) by auto
        have dx: "D' (Rl ! k) = D (Rl ! k)"
          using D'(3) x by simp
        consider (r) "D (Rl ! k) \<in> set rs" | (p) "\<exists>i' < k. Rl ! i' = D (Rl ! k)"
          using f(11) k(2) by blast
        then show ?thesis
        proof cases
          case r
          show ?thesis
          proof (cases "D (Rl ! k) = rid Tm \<or> D (Rl ! k) = rid Tn")
            case True
            then consider "D (Rl ! k) = rid Tm" | "D (Rl ! k) = rid Tn"
              by blast
            then show ?thesis
            proof cases
              case 1
              then show ?thesis
                unfolding k(1) using dx by (intro disjI2 exI[of _ 0]) simp
            next
              case 2
              then show ?thesis
                unfolding k(1) using dx by (intro disjI2 exI[of _ 1]) simp
            qed
          next
            case False
            then have "D (Rl ! k) \<in> set rs'"
              using r srs' by auto
            then show ?thesis
              unfolding k(1) rs'_def rest_def using dx by simp
          qed
        next
          case p
          then obtain i' where i': "i' < k" "Rl ! i' = D (Rl ! k)"
            by blast
          show ?thesis
            unfolding k(1) using dx i' by (intro disjI2 exI[of _ "Suc (Suc i')"]) simp
        qed
      qed
    qed
  qed
qed

end
