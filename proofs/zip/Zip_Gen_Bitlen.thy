theory Zip_Gen_Bitlen
  imports Zip_Build_Tree
begin


section \<open>Depths, counts and the repair of clamped lengths\<close>

definition dep :: "htree \<Rightarrow> nat \<Rightarrow> nat" where
  "dep t x = the (map_of (dps 0 t) x)"

lemma dep_eq: "distinct (ids t) \<Longrightarrow> (x, e) \<in> set (dps 0 t) \<Longrightarrow> dep t x = e"
  unfolding dep_def ids_def by (simp add: map_of_is_SomeI)

lemma dep_root: "distinct (ids t) \<Longrightarrow> dep t (rid t) = 0"
  using root_dps[of t 0] dep_eq by (blast)

lemma dep_edge:
  assumes "distinct (ids t)" "(c, p) \<in> set (edges t)"
  shows "dep t c = Suc (dep t p)"
proof -
  have "p \<in> set (ids t)"
    using assms(2) by (rule edges_ids_snd)
  then obtain e where e: "(p, e) \<in> set (dps 0 t)"
    using ids_dps by (blast)
  have "(c, Suc e) \<in> set (dps 0 t)"
    by (rule edge_depth[OF assms(2) assms(1) e])
  then show ?thesis
    using dep_eq[OF assms(1) e] dep_eq[OF assms(1)] by (simp)
qed

lemma child_edge: "x \<in> set (ids t) \<Longrightarrow> x \<noteq> rid t \<Longrightarrow> \<exists>p. (x, p) \<in> set (edges t)"
proof (induction t)
  case (Leaf y)
  then show ?case
    by (simp)
next
  case (Node y l r)
  then have "x \<in> set (ids l) \<or> x \<in> set (ids r)"
    by (simp)
  then show ?case
  proof
    assume x: "x \<in> set (ids l)"
    show ?thesis
    proof (cases "x = rid l")
      case True
      then show ?thesis
        by (auto)
    next
      case False
      then show ?thesis
        using Node.IH(1)[OF x] by (auto)
    qed
  next
    assume x: "x \<in> set (ids r)"
    show ?thesis
    proof (cases "x = rid r")
      case True
      then show ?thesis
        by (auto)
    next
      case False
      then show ?thesis
        using Node.IH(2)[OF x] by (auto)
    qed
  qed
qed

lemma ids_split: "set (ids t) = set (nids t) \<union> set (lids t)"
  by (induction t) auto

lemma distinct_lids: "distinct (ids t) \<Longrightarrow> distinct (lids t)"
proof (induction t)
  case (Leaf x)
  then show ?case
    by (simp)
next
  case (Node x l r)
  have "set (lids l) \<subseteq> set (ids l)" "set (lids r) \<subseteq> set (ids r)"
    using ids_split by blast+
  moreover have "set (ids l) \<inter> set (ids r) = {}"
    using Node.prems by (simp)
  ultimately have "set (lids l) \<inter> set (lids r) = {}"
    by (blast)
  then show ?case
    using Node by (simp)
qed

lemma lids_lps: "lids t = map fst (lps 0 t)"
  by (simp add: lids_def)

lemma ids_dps: "ids t = map fst (dps 0 t)"
  by (simp add: ids_def)

lemma filter_dep_dps:
  assumes "distinct (ids t)"
  shows "length (filter (\<lambda>(x, e). Q e) (dps 0 t)) = length (filter (\<lambda>x. Q (dep t x)) (ids t))"
proof -
  have "filter (\<lambda>x. Q (dep t x)) (ids t) = map fst (filter ((\<lambda>x. Q (dep t x)) \<circ> fst) (dps 0 t))"
    unfolding ids_dps by (rule filter_map)
  moreover have "filter ((\<lambda>x. Q (dep t x)) \<circ> fst) (dps 0 t) = filter (\<lambda>(x, e). Q e) (dps 0 t)"
    by (rule filter_cong) (auto simp: dep_eq[OF assms])
  ultimately show ?thesis
    by (simp)
qed

lemma filter_dep_lps:
  assumes "distinct (ids t)"
  shows "length (filter (\<lambda>(x, e). Q e) (lps 0 t)) = length (filter (\<lambda>x. Q (dep t x)) (lids t))"
proof -
  have "filter (\<lambda>x. Q (dep t x)) (lids t) = map fst (filter ((\<lambda>x. Q (dep t x)) \<circ> fst) (lps 0 t))"
    unfolding lids_lps by (rule filter_map)
  moreover have "filter ((\<lambda>x. Q (dep t x)) \<circ> fst) (lps 0 t) = filter (\<lambda>(x, e). Q e) (lps 0 t)"
  proof (rule filter_cong)
    fix p
    assume p: "p \<in> set (lps 0 t)"
    obtain x e where xe: "p = (x, e)"
      by (cases p)
    have "dep t x = e"
      using dep_eq[OF assms lps_in_dps] p unfolding xe .
    then show "((\<lambda>x. Q (dep t x)) \<circ> fst) p = (\<lambda>(x, e). Q e) p"
      unfolding xe by (simp)
  qed simp
  ultimately show ?thesis
    by (simp)
qed

lemma length_filter_distinct: "distinct xs \<Longrightarrow> length (filter P xs) = card {x \<in> set xs. P x}"
  using distinct_card[of "filter P xs"] by (simp)

lemma sum_by_val:
  fixes f :: "nat \<Rightarrow> nat"
  assumes "\<forall>p \<in> set xs. g p \<le> m"
  shows "(\<Sum>p\<leftarrow>xs. f (g p)) = (\<Sum>b\<le>m. length (filter (\<lambda>p. g p = b) xs) * f b)"
  using assms
proof (induction xs)
  case Nil
  then show ?case
    by (simp)
next
  case (Cons p xs)
  have d: "(\<Sum>b\<le>m. (if g p = b then f b else 0)) = f (g p)"
    using Cons.prems by (simp add: sum.delta')
  have "(\<Sum>b\<le>m. length (filter (\<lambda>q. g q = b) (p # xs)) * f b) =
      (\<Sum>b\<le>m. (if g p = b then f b else 0) + length (filter (\<lambda>q. g q = b) xs) * f b)"
    by (rule sum.cong) (simp_all)
  also have "\<dots> = f (g p) + (\<Sum>b\<le>m. length (filter (\<lambda>q. g q = b) xs) * f b)"
    unfolding sum.distrib d ..
  finally show ?case
    using Cons by (simp)
qed

text \<open>The clamped Kraft sum, grouped by length.\<close>

lemma kraft_counts:
  "(\<Sum>b\<le>mx. length (filter (\<lambda>p. min (snd p) mx = b) (lps 0 t)) * 2 ^ (mx + 1 - b)) = 2 ^ (mx + 1) + ovf mx 0 t"
proof -
  have "(\<Sum>p\<leftarrow>lps 0 t. (\<lambda>b. 2 ^ (mx + 1 - b) :: nat) (min (snd p) mx)) =
      (\<Sum>b\<le>mx. length (filter (\<lambda>p. min (snd p) mx = b) (lps 0 t)) * 2 ^ (mx + 1 - b))"
    by (rule sum_by_val) (simp)
  moreover have "(\<Sum>p\<leftarrow>lps 0 t. (\<lambda>b. 2 ^ (mx + 1 - b) :: nat) (min (snd p) mx)) = 2 ^ (mx + 1) + ovf mx 0 t"
    using kraft_clamp[where d = 0 and t = t and mx = mx] by (simp add: split_def)
  ultimately show ?thesis
    by simp
qed

lemma dps_depth: "(x, e) \<in> set (dps d t) \<Longrightarrow> d \<le> e"
  by (induction d t rule: dps.induct) fastforce+

lemma leaf_dep:
  assumes "distinct (ids t)" "2 \<le> card (set (lids t))" "x \<in> set (lids t)"
  shows "1 \<le> dep t x"
proof (cases t)
  case (Leaf y)
  then show ?thesis
    using assms(2) by simp
next
  case (Node y l r)
  obtain e where e: "(x, e) \<in> set (lps 0 t)"
    using assms(3) unfolding lids_lps by auto
  then have "1 \<le> e"
    unfolding Node using lps_depth[of x e "Suc 0"] by auto
  moreover have "dep t x = e"
    by (rule dep_eq[OF assms(1) lps_in_dps[OF e]])
  ultimately show ?thesis
    by simp
qed

lemma root_not_leaf:
  assumes "distinct (ids t)" "2 \<le> card (set (lids t))"
  shows "rid t \<notin> set (lids t)"
  using leaf_dep[OF assms] dep_root[OF assms(1)] by fastforce

lemma length_filter_conj_card:
  "distinct xs \<Longrightarrow> {x \<in> set xs. P x} = S \<Longrightarrow> length (filter (\<lambda>x. P x \<and> Q x) xs) = card {x \<in> S. Q x}"
proof -
  assume d: "distinct xs" and s: "{x \<in> set xs. P x} = S"
  have "length (filter (\<lambda>x. P x \<and> Q x) xs) = card {x \<in> set xs. P x \<and> Q x}"
    by (rule length_filter_distinct[OF d])
  also have "{x \<in> set xs. P x \<and> Q x} = {x \<in> S. Q x}"
    using s by auto
  finally show ?thesis .
qed

subsection \<open>The repair loop on the length counts\<close>

definition ksum :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "ksum mx c = (\<Sum>b\<le>mx. c b * 2 ^ (mx + 1 - b))"

definition csum :: "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "csum mx c = (\<Sum>b\<le>mx. c b)"

definition rep_inv :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  "rep_inv mx n c ov \<longleftrightarrow> ksum mx c = 2 ^ (mx + 1) + ov \<and> even ov \<and> ov \<le> 2 * c mx \<and>
     csum mx c = n \<and> n \<le> 2 ^ mx \<and> c 0 = 0"

lemma rep_exists:
  assumes "rep_inv mx n c ov" "0 < ov" "1 \<le> mx"
  shows "\<exists>b. 1 \<le> b \<and> b < mx \<and> c b \<noteq> 0"
proof (rule ccontr)
  assume nb: "\<not> ?thesis"
  have z: "\<forall>b. b < mx \<longrightarrow> c b = 0"
  proof (intro allI impI)
    fix b
    assume b: "b < mx"
    show "c b = 0"
    proof (cases "b = 0")
      case True
      then show ?thesis
        using assms(1) unfolding rep_inv_def by simp
    next
      case False
      then show ?thesis
        using nb b by (auto)
    qed
  qed
  have k: "ksum mx c = c mx * 2"
  proof -
    have "ksum mx c = (\<Sum>b\<in>insert mx {..<mx}. c b * 2 ^ (mx + 1 - b))"
      unfolding ksum_def by (simp add: lessThan_Suc_atMost[symmetric] lessThan_Suc)
    also have "\<dots> = c mx * 2 + (\<Sum>b<mx. c b * 2 ^ (mx + 1 - b))"
      by (simp)
    also have "(\<Sum>b<mx. c b * 2 ^ (mx + 1 - b)) = 0"
      using z by (simp)
    finally show ?thesis
      by (simp)
  qed
  have s: "csum mx c = c mx"
  proof -
    have "csum mx c = (\<Sum>b\<in>insert mx {..<mx}. c b)"
      unfolding csum_def by (simp add: lessThan_Suc_atMost[symmetric] lessThan_Suc)
    also have "\<dots> = c mx"
      using z by (simp)
    finally show ?thesis .
  qed
  have "c mx * 2 = 2 ^ (mx + 1) + ov" "c mx \<le> 2 ^ mx"
    using assms(1) k s unfolding rep_inv_def by (simp_all)
  then show False
    using assms(2) by (simp)
qed

definition rep_step :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat" where
  "rep_step mx b c = (c(b := c b - 1, Suc b := c (Suc b) + 2)) (mx := (c(b := c b - 1, Suc b := c (Suc b) + 2)) mx - 1)"

lemma rep_step_inv:
  assumes "rep_inv mx n c ov" "0 < ov" "1 \<le> b" "b < mx" "c b \<noteq> 0"
  shows "rep_inv mx n (rep_step mx b c) (ov - 2)"
proof -
  define W where "W a = (2 :: nat) ^ (mx + 1 - a)" for a
  have ks: "ksum mx (f(a := v)) + f a * W a = ksum mx f + v * W a" if "a \<le> mx" for f a v
  proof -
    have "ksum mx f = f a * W a + (\<Sum>x\<in>{..mx} - {a}. f x * W x)"
      unfolding ksum_def W_def using that by (simp add: sum.remove)
    moreover have "ksum mx (f(a := v)) = v * W a + (\<Sum>x\<in>{..mx} - {a}. f x * W x)"
      unfolding ksum_def W_def using that by (simp add: sum.remove)
    ultimately show ?thesis
      by (simp)
  qed
  have cs: "csum mx (f(a := v)) + f a = csum mx f + v" if "a \<le> mx" for f a v
  proof -
    have "csum mx f = f a + (\<Sum>x\<in>{..mx} - {a}. f x)"
      unfolding csum_def using that by (simp add: sum.remove)
    moreover have "csum mx (f(a := v)) = v + (\<Sum>x\<in>{..mx} - {a}. f x)"
      unfolding csum_def using that by (simp add: sum.remove)
    ultimately show ?thesis
      by (simp)
  qed
  note r = assms(1)[unfolded rep_inv_def]
  have cmx: "1 \<le> c mx"
    using r assms(2) by (linarith)
  have ov2: "2 \<le> ov"
    using r assms(2) by (metis One_nat_def Suc_1 Suc_leI dvd_imp_le even_Suc linorder_neqE_nat not_less0 odd_one)
  have Wb: "W b = 2 * W (Suc b)"
  proof -
    have "mx + 1 - b = Suc (mx + 1 - Suc b)"
      using assms(4) by (simp)
    then show ?thesis
      unfolding W_def by (simp)
  qed
  have W2: "W mx = 2"
    unfolding W_def by (simp)
  define c1 where "c1 = c(b := c b - 1)"
  define c2 where "c2 = c1(Suc b := c1 (Suc b) + 2)"
  define c3 where "c3 = c2(mx := c2 mx - 1)"
  have e: "rep_step mx b c = c3"
    unfolding rep_step_def c1_def c2_def c3_def by (rule ext) simp
  have c1s: "c1 (Suc b) = c (Suc b)" "c1 b = c b - 1"
    unfolding c1_def by (simp_all)
  have c2mx: "c mx \<le> c2 mx"
    unfolding c2_def c1_def using assms(4) by (auto)
  have k1: "ksum mx c1 + W b = ksum mx c"
  proof -
    have "c b * W b = (c b - 1) * W b + W b"
      using assms(5) by (cases "c b") simp_all
    then show ?thesis
      using ks[of b c "c b - 1"] assms(4) unfolding c1_def[symmetric] by (simp)
  qed
  have k2: "ksum mx c2 = ksum mx c1 + 2 * W (Suc b)"
    using ks[of "Suc b" c1 "c1 (Suc b) + 2"] assms(4) unfolding c2_def[symmetric] by (simp add: algebra_simps)
  have k3: "ksum mx c3 + 2 = ksum mx c2"
    using ks[of mx c2 "c2 mx - 1"] cmx c2mx unfolding c3_def[symmetric] W2
    by (simp add: diff_mult_distrib)
  have s1: "csum mx c1 + 1 = csum mx c"
    using cs[of b c "c b - 1"] assms(4,5) unfolding c1_def[symmetric] by (simp)
  have s2: "csum mx c2 = csum mx c1 + 2"
    using cs[of "Suc b" c1 "c1 (Suc b) + 2"] assms(4) unfolding c2_def[symmetric] by (simp)
  have s3: "csum mx c3 + 1 = csum mx c2"
    using cs[of mx c2 "c2 mx - 1"] cmx c2mx unfolding c3_def[symmetric] by (simp)
  have z: "c3 0 = 0"
    unfolding c3_def c2_def c1_def using r assms(3,4) by (simp)
  have m3: "c3 mx + 1 = c2 mx"
    unfolding c3_def using cmx c2mx by (simp)
  show ?thesis
    unfolding e rep_inv_def
    using r k1 k2 k3 s1 s2 s3 z m3 Wb ov2 c2mx by (auto)
qed


context zip_pre
begin

definition gb_leaf :: "int \<Rightarrow> int \<Rightarrow> 32 signed word ptr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gb_leaf tree base extra stree n bits = (do { guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits]) < INT_MAX); modify (bl_count_''_update (fupdate (nat bits) (\<lambda>v::16 word. v + 1))); xbits::int \<leftarrow> condition (\<lambda>s::lifted_globals. base \<le> n) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base)))); guard (\<lambda>s::lifted_globals. n - base \<le> INT_MAX); gets (\<lambda>s::lifted_globals. sint (heap_w32 s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base))))) }) (return 0); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 \<le> bits + xbits); guard (\<lambda>s::lifted_globals. bits + xbits \<le> INT_MAX); f::16 word \<leftarrow> gets (\<lambda>s::lifted_globals. Freq (trees_'' s.[unat (word_of_int tree + word_of_int n :: 32 signed word)])); modify (opt_len_''_update (\<lambda>a::ulg. a + UCAST(16 \<rightarrow> addr_bitsize) f * ulg_scast (word_of_int bits + word_of_int xbits))); unless (stree = - 1) (do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 \<le> uint (Len (trees_'' s.[unat (word_of_int stree + word_of_int n :: 32 signed word)])) + xbits); guard (\<lambda>s::lifted_globals. uint (Len (trees_'' s.[unat (word_of_int stree + word_of_int n :: 32 signed word)])) + xbits \<le> INT_MAX); guard (\<lambda>s::lifted_globals. stree + n < (991::int)); guard (\<lambda>s::lifted_globals. 0 \<le> stree + n); modify (\<lambda>s::lifted_globals. static_len_''_update (\<lambda>a::ulg. a + UCAST(16 \<rightarrow> addr_bitsize) f * ulg_scast (ucast (Len (trees_'' s.[unat (word_of_int stree + word_of_int n :: 32 signed word)])) + word_of_int xbits)) s) }) })"

definition gb_find :: "int \<Rightarrow> (int, lifted_globals) res_monad" where
  "gb_find bits0 = whileLoop (\<lambda>(bits::int) s::lifted_globals. uint (bl_count_'' s.[nat bits]) = 0) (\<lambda>bits::int. do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < bits); guard (\<lambda>_. bits \<le> INT_MAX + 1); bits::int \<leftarrow> return (bits - 1); x::unit \<leftarrow> guard (\<lambda>_. bits < (16::int)); guard (\<lambda>_. 0 \<le> bits); return bits }) bits0"

definition gb_rep :: "int \<Rightarrow> int \<Rightarrow> (int, lifted_globals) res_monad" where
  "gb_rep max_length overflow0 = whileLoop (\<lambda>(overflow::int) s::lifted_globals. 0 < overflow) (\<lambda>overflow::int. do { bits::int \<leftarrow> return (max_length - 1); guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); bits::int \<leftarrow> gb_find bits; guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < uint (bl_count_'' s.[nat bits])); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits]) \<le> INT_MAX + 1); modify (bl_count_''_update (fupdate (nat bits) (\<lambda>v::16 word. v - 1))); guard (\<lambda>s::lifted_globals. bits < (15::int)); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[unat (word_of_int bits + 1 :: 32 signed word)]) \<le> (2147483645::int)); modify (bl_count_''_update (fupdate (unat (word_of_int bits + 1 :: 32 signed word)) (\<lambda>v::16 word. v + (2::16 word)))); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < uint (bl_count_'' s.[nat max_length])); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat max_length]) \<le> INT_MAX + 1); modify (bl_count_''_update (fupdate (nat max_length) (\<lambda>v::16 word. v - 1))); guard (\<lambda>_. overflow \<le> (2147483649::int)); return (overflow - (2::int)) }) overflow0"

definition gb_p3 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int, lifted_globals) res_monad" where
  "gb_p3 tree max_code max_length h = whileLoop (\<lambda>(bits::int, h::int) s::lifted_globals. bits \<noteq> 0) (\<lambda>(bits::int, h::int). do { guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); n::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits])); (h::int, n::int) \<leftarrow> whileLoop (\<lambda>(h::int, n::int) s::lifted_globals. n \<noteq> 0) (\<lambda>(h::int, n::int). do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < h); guard (\<lambda>s::lifted_globals. h \<le> INT_MAX + 1); h::int \<leftarrow> return (h - 1); guard (\<lambda>s::lifted_globals. h < (573::int)); guard (\<lambda>s::lifted_globals. 0 \<le> h); m::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (heap_'' s.[nat h])); n::int \<leftarrow> condition (\<lambda>s::lifted_globals. max_code < m) (return n) (do { guard (\<lambda>s::lifted_globals. tree + m < (991::int)); guard (\<lambda>s::lifted_globals. 0 \<le> tree + m); condition (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<noteq> word_of_int bits) (do { guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> (bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * uint (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))); guard (\<lambda>s::lifted_globals. (bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * uint (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<le> long_max); guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))); guard (\<lambda>s::lifted_globals. bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<le> long_max); modify (\<lambda>s::lifted_globals. opt_len_''_update (\<lambda>a::ulg. a + (ulg_scast (word_of_int bits) - UCAST(16 \<rightarrow> addr_bitsize) (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) s); modify (trees_''_update (fupdate (unat (word_of_int tree + word_of_int m :: 32 signed word)) (Len_update (\<lambda>a::16 word. SCAST(32 signed \<rightarrow> 16) (word_of_int bits))))) }) skip; guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < n); guard (\<lambda>_. n \<le> INT_MAX + 1); return (n - 1) }); return (h, n) }) (h, n); return (bits - 1, h) }) (max_length, h)"

definition gb_p3i :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (int \<times> int, lifted_globals) res_monad" where
  "gb_p3i tree max_code bits h0 n0 = whileLoop (\<lambda>(h::int, n::int) s::lifted_globals. n \<noteq> 0) (\<lambda>(h::int, n::int). do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < h); guard (\<lambda>s::lifted_globals. h \<le> INT_MAX + 1); h::int \<leftarrow> return (h - 1); guard (\<lambda>s::lifted_globals. h < (573::int)); guard (\<lambda>s::lifted_globals. 0 \<le> h); m::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (heap_'' s.[nat h])); n::int \<leftarrow> condition (\<lambda>s::lifted_globals. max_code < m) (return n) (do { guard (\<lambda>s::lifted_globals. tree + m < (991::int)); guard (\<lambda>s::lifted_globals. 0 \<le> tree + m); condition (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<noteq> word_of_int bits) (do { guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> (bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * uint (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))); guard (\<lambda>s::lifted_globals. (bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * uint (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<le> long_max); guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))); guard (\<lambda>s::lifted_globals. bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<le> long_max); modify (\<lambda>s::lifted_globals. opt_len_''_update (\<lambda>a::ulg. a + (ulg_scast (word_of_int bits) - UCAST(16 \<rightarrow> addr_bitsize) (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) s); modify (trees_''_update (fupdate (unat (word_of_int tree + word_of_int m :: 32 signed word)) (Len_update (\<lambda>a::16 word. SCAST(32 signed \<rightarrow> 16) (word_of_int bits))))) }) skip; guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < n); guard (\<lambda>_. n \<le> INT_MAX + 1); return (n - 1) }); return (h, n) }) (h0, n0)"

lemma gb_p3_split: "gb_p3 tree max_code mxl h = whileLoop (\<lambda>(bits::int, h::int) s::lifted_globals. bits \<noteq> 0) (\<lambda>(bits::int, h::int). do { guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); n::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits])); (h::int, n::int) \<leftarrow> gb_p3i tree max_code bits h n; return (bits - 1, h) }) (mxl, h)"
  unfolding gb_p3_def gb_p3i_def ..

definition gb_fix :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "gb_fix tree max_code max_length overflow h = (do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < max_length); guard (\<lambda>s::lifted_globals. max_length \<le> INT_MAX + 1); bits::int \<leftarrow> return (max_length - 1); guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); bits::int \<leftarrow> whileLoop (\<lambda>(bits::int) s::lifted_globals. uint (bl_count_'' s.[nat bits]) = 0) (\<lambda>bits::int. do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < bits); guard (\<lambda>_. bits \<le> INT_MAX + 1); bits::int \<leftarrow> return (bits - 1); x::unit \<leftarrow> guard (\<lambda>_. bits < (16::int)); guard (\<lambda>_. 0 \<le> bits); return bits }) bits; guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < uint (bl_count_'' s.[nat bits])); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits]) \<le> INT_MAX + 1); modify (bl_count_''_update (fupdate (nat bits) (\<lambda>v::16 word. v - 1))); guard (\<lambda>s::lifted_globals. bits < (15::int)); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[unat (word_of_int bits + 1 :: 32 signed word)]) \<le> (2147483645::int)); modify (bl_count_''_update (fupdate (unat (word_of_int bits + 1 :: 32 signed word)) (\<lambda>v::16 word. v + (2::16 word)))); guard (\<lambda>s::lifted_globals. max_length < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> max_length); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < uint (bl_count_'' s.[nat max_length])); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat max_length]) \<le> INT_MAX + 1); modify (bl_count_''_update (fupdate (nat max_length) (\<lambda>v::16 word. v - 1))); guard (\<lambda>s::lifted_globals. 0 \<le> INT_MAX - 1 + overflow); guard (\<lambda>s::lifted_globals. overflow \<le> (2147483649::int)); overflow::int \<leftarrow> whileLoop (\<lambda>(overflow::int) s::lifted_globals. 0 < overflow) (\<lambda>overflow::int. do { bits::int \<leftarrow> return (max_length - 1); guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); bits::int \<leftarrow> whileLoop (\<lambda>(bits::int) s::lifted_globals. uint (bl_count_'' s.[nat bits]) = 0) (\<lambda>bits::int. do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < bits); guard (\<lambda>_. bits \<le> INT_MAX + 1); bits::int \<leftarrow> return (bits - 1); x::unit \<leftarrow> guard (\<lambda>_. bits < (16::int)); guard (\<lambda>_. 0 \<le> bits); return bits }) bits; guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < uint (bl_count_'' s.[nat bits])); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits]) \<le> INT_MAX + 1); modify (bl_count_''_update (fupdate (nat bits) (\<lambda>v::16 word. v - 1))); guard (\<lambda>s::lifted_globals. bits < (15::int)); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[unat (word_of_int bits + 1 :: 32 signed word)]) \<le> (2147483645::int)); modify (bl_count_''_update (fupdate (unat (word_of_int bits + 1 :: 32 signed word)) (\<lambda>v::16 word. v + (2::16 word)))); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < uint (bl_count_'' s.[nat max_length])); guard (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat max_length]) \<le> INT_MAX + 1); modify (bl_count_''_update (fupdate (nat max_length) (\<lambda>v::16 word. v - 1))); guard (\<lambda>_. overflow \<le> (2147483649::int)); return (overflow - (2::int)) }) (overflow - (2::int)); whileLoop (\<lambda>(bits::int, h::int) s::lifted_globals. bits \<noteq> 0) (\<lambda>(bits::int, h::int). do { guard (\<lambda>s::lifted_globals. bits < (16::int)); guard (\<lambda>s::lifted_globals. 0 \<le> bits); n::int \<leftarrow> gets (\<lambda>s::lifted_globals. uint (bl_count_'' s.[nat bits])); (h::int, n::int) \<leftarrow> whileLoop (\<lambda>(h::int, n::int) s::lifted_globals. n \<noteq> 0) (\<lambda>(h::int, n::int). do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < h); guard (\<lambda>s::lifted_globals. h \<le> INT_MAX + 1); h::int \<leftarrow> return (h - 1); guard (\<lambda>s::lifted_globals. h < (573::int)); guard (\<lambda>s::lifted_globals. 0 \<le> h); m::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (heap_'' s.[nat h])); n::int \<leftarrow> condition (\<lambda>s::lifted_globals. max_code < m) (return n) (do { guard (\<lambda>s::lifted_globals. tree + m < (991::int)); guard (\<lambda>s::lifted_globals. 0 \<le> tree + m); condition (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<noteq> word_of_int bits) (do { guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> (bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * uint (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))); guard (\<lambda>s::lifted_globals. (bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * uint (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<le> long_max); guard (\<lambda>s::lifted_globals. - long_max - 1 \<le> bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))); guard (\<lambda>s::lifted_globals. bits - uint (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])) \<le> long_max); modify (\<lambda>s::lifted_globals. opt_len_''_update (\<lambda>a::ulg. a + (ulg_scast (word_of_int bits) - UCAST(16 \<rightarrow> addr_bitsize) (Len (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) * UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))) s); modify (trees_''_update (fupdate (unat (word_of_int tree + word_of_int m :: 32 signed word)) (Len_update (\<lambda>a::16 word. SCAST(32 signed \<rightarrow> 16) (word_of_int bits))))) }) skip; guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < n); guard (\<lambda>_. n \<le> INT_MAX + 1); return (n - 1) }); return (h, n) }) (h, n); return (bits - 1, h) }) (max_length, h); skip })"

lemma upt19': "[0..<19] = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] :: nat list)"
  by (simp add: upt_rec)

lemma etab_sint:
  assumes e: "etab s P xs" and i: "i < length xs" and b: "\<forall>x \<in> set xs. x \<le> 13"
  shows "IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (P +\<^sub>p int i))"
    "sint (heap_w32 s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (P +\<^sub>p int i))) = int (xs ! i)" "xs ! i \<le> 13"
proof -
  have a: "IS_VALID(32 word) s (xw P i)" "unat (heap_w32 s (xw P i)) = xs ! i"
    using e i unfolding etab_def by blast+
  show c: "xs ! i \<le> 13"
    using b i by simp
  show "IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (P +\<^sub>p int i))"
    using a(1) unfolding xw_def .
  show "sint (heap_w32 s (PTR_COERCE(32 signed word \<rightarrow> 32 word) (P +\<^sub>p int i))) = int (xs ! i)"
    using sint_small32[of "heap_w32 s (xw P i)"] a(2) c unfolding xw_def by simp
qed

lemma extra_tabs_le13: "\<forall>x \<in> set len_extra. x \<le> 13" "\<forall>x \<in> set dist_extra. x \<le> 13" "\<forall>x \<in> set bl_extra. x \<le> 13"
  by (simp_all add: len_extra_def dist_extra_def bl_extra_def)

definition g_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "g_erase y = y\<lparr>bl_count_'' := undefined, opt_len_'' := 0, static_len_'' := 0,
     trees_'' := ARRAY i. Len_update (\<lambda>_. 0) (trees_'' y.[i])\<rparr>"

lemma etabs_ok_gerase:
  assumes "g_erase t = g_erase s"
  shows "etabs_ok t \<longleftrightarrow> etabs_ok s"
proof (rule etabs_ok_cong)
  show "heap_w32 t = heap_w32 s"
    using arg_cong[OF assms, of heap_w32] by (simp add: g_erase_def)
  show "IS_VALID(32 word) t = IS_VALID(32 word) s"
    using arg_cong[OF assms, of "\<lambda>y. IS_VALID(32 word) y"] by (simp add: g_erase_def)
qed

lemma g_erase_upd [simp]:
  "g_erase (bl_count_''_update f1 y) = g_erase y" "g_erase (opt_len_''_update f2 y) = g_erase y"
  "g_erase (static_len_''_update f3 y) = g_erase y"
  by (simp_all add: g_erase_def)

lemma uw_small: "0 \<le> x \<Longrightarrow> x < 2147483648 \<Longrightarrow> unat (word_of_int x :: 32 signed word) = nat x"
  using unat_of_int_small[where 'a = "32 signed" and x = x] by simp

text \<open>
  Accounting for \<open>opt_len\<close> and \<open>static_len\<close>: the frequency, the extra bits and the static code length
  of a symbol \<open>x\<close>, as integers.
\<close>

definition fqf :: "lifted_globals \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "fqf t tr x = uint (Freq (trees_'' t.[nat tr + x]))"

definition xbf :: "lifted_globals \<Rightarrow> 32 signed word ptr \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "xbf t extra base x = (if base \<le> int x
     then sint (heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (int x - base)))) else 0)"

lemma xbf_bnd:
  assumes et: "etabs_ok t"
    and dd: "extra = ELP \<and> base = 257 \<and> x < 286 \<or> extra = EDP \<and> base = 0 \<and> x < 30 \<or> extra = EBP \<and> base = 0 \<and> x < 19"
  shows "0 \<le> xbf t extra base x" "xbf t extra base x \<le> 13"
proof -
  have "0 \<le> xbf t extra base x \<and> xbf t extra base x \<le> 13"
  proof (cases "base \<le> int x")
    case True
    define k where "k = nat (int x - base)"
    have i: "int x - base = int k"
      using True unfolding k_def by simp
    obtain xs where xx: "etab t extra xs" "k < length xs" "\<forall>y \<in> set xs. y \<le> 13"
      using dd et extra_tabs_le13 True unfolding etabs_ok_def k_def by auto
    show ?thesis
      unfolding xbf_def i using True etab_sint[OF xx] by simp
  next
    case False
    then show ?thesis
      unfolding xbf_def by simp
  qed
  then show "0 \<le> xbf t extra base x" "xbf t extra base x \<le> 13"
    by simp_all
qed

lemma xbf_lit5:
  assumes et: "etabs_ok t" and x: "x < 286"
  shows "xbf t ELP 257 x \<le> 5"
proof (cases "257 \<le> int x")
  case True
  define k where "k = nat (int x - 257)"
  have i: "int x - 257 = int k"
    using True unfolding k_def by simp
  have k29: "k < length len_extra"
    using x True unfolding k_def by (simp add: len_extra_def)
  have e: "etab t ELP len_extra"
    using et unfolding etabs_ok_def by simp
  have v: "sint (heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) (ELP +\<^sub>p int k))) = int (len_extra ! k)"
    by (rule etab_sint(2)[OF e k29 extra_tabs_le13(1)])
  have "\<forall>y \<in> set len_extra. y \<le> 5"
    by (simp add: len_extra_def)
  then have "len_extra ! k \<le> 5"
    using nth_mem[OF k29] by blast
  then show ?thesis
    unfolding xbf_def i using True v by simp
next
  case False
  then show ?thesis
    unfolding xbf_def by simp
qed

lemma static_len_le9:
  assumes so: "static_ok s" and x: "st = 634 \<and> x < 288 \<or> st = 922 \<and> x < 30"
  shows "uint (Len (trees_'' s.[nat st + x])) \<le> 9"
proof -
  have f9: "\<forall>y \<in> set fixed_lit_lens. y \<le> 9"
    by (simp add: fixed_lit_lens_def del: replicate_numeral)
  have "unat (Len (trees_'' s.[nat st + x])) \<le> 9"
    using x
  proof
    assume a: "st = 634 \<and> x < 288"
    then have "unat (Len (trees_'' s.[nat st + x])) = fixed_lit_lens ! x"
      using so unfolding static_ok_def by simp
    moreover have "fixed_lit_lens ! x \<in> set fixed_lit_lens"
      using a length_fixed(1) by simp
    ultimately show ?thesis
      using f9 by simp
  next
    assume a: "st = 922 \<and> x < 30"
    then show ?thesis
      using so unfolding static_ok_def by simp
  qed
  then show ?thesis
    unfolding uint_nat by linarith
qed

definition slf :: "lifted_globals \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> int" where
  "slf t st x = uint (Len (trees_'' t.[nat st + x]))"

lemma gb_leaf_correct:
  fixes t :: lifted_globals and tr base stree n bits :: int
  assumes b: "0 \<le> bits" "bits < 16" and nb: "0 \<le> n" "0 \<le> tr" "tr + n < 991"
    and dd: "extra = ELP \<and> base = 257 \<and> n < 286 \<or> extra = EDP \<and> base = 0 \<and> n < 30 \<or> extra = EBP \<and> base = 0 \<and> n < 19"
    and st: "stree = - 1 \<or> (0 \<le> stree \<and> stree + n < 991)"
    and et: "etabs_ok t"
  shows "gb_leaf tr base extra stree n bits \<bullet> t \<lbrace>\<lambda>r t'. r = Result () \<and>
    bl_count_'' t' = fupdate (nat bits) (\<lambda>v. v + 1) (bl_count_'' t) \<and> trees_'' t' = trees_'' t \<and> g_erase t' = g_erase t\<rbrace>"
proof -
  have ix1: "unat (word_of_int n - word_of_int base :: 32 signed word) = nat (n - base)" if "base \<le> n"
  proof -
    have "(word_of_int n - word_of_int base :: 32 signed word) = word_of_int (n - base)"
      by simp
    then show ?thesis
      using uw_small[of "n - base"] that dd by auto
  qed
  have ix2: "unat (word_of_int stree + word_of_int n :: 32 signed word) = nat (stree + n)" if "stree \<noteq> - 1"
  proof -
    have "(word_of_int stree + word_of_int n :: 32 signed word) = word_of_int (stree + n)"
      by simp
    then show ?thesis
      using uw_small[of "stree + n"] that st nb by auto
  qed
  have wn: "unat (word_of_int n :: 32 signed word) = nat n"
    using uw_small[of n] nb dd by auto
  have w257: "unat (word_of_int n - 0x101 :: 32 signed word) = nat (n - 257)" if "257 \<le> n"
  proof -
    have "(word_of_int n - 0x101 :: 32 signed word) = word_of_int (n - 257)"
      by simp
    then show ?thesis
      using uw_small[of "n - 257"] that dd by auto
  qed
  have XV: "IS_VALID(32 word) t (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base))) \<and> 0 \<le> sint (heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base)))) \<and>
      sint (heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base)))) \<le> 13" if "base \<le> n"
  proof -
    define k where "k = nat (n - base)"
    have i: "n - base = int k"
      using that unfolding k_def by simp
    obtain xs where x: "etab t extra xs" "k < length xs" "\<forall>x \<in> set xs. x \<le> 13"
      using dd et extra_tabs_le13 that unfolding etabs_ok_def k_def by auto
    show ?thesis
      unfolding i using etab_sint[OF x] by simp
  qed
  have u1: "0 \<le> uint (bl_count_'' t.[nat bits])" "uint (bl_count_'' t.[nat bits]) < 65536"
    using uint_lt2p[of "bl_count_'' t.[nat bits]"] by simp_all
  have u2: "0 \<le> uint (Len (trees_'' t.[nat (stree + n)]))" "uint (Len (trees_'' t.[nat (stree + n)])) < 65536"
    using uint_lt2p[of "Len (trees_'' t.[nat (stree + n)])"] by simp_all
  have u3: "- 2147483648 \<le> uint (Len (trees_'' t.[nat (stree + n)]))"
    using u2(1) by linarith
  have nn: "n < 286" "0 \<le> base" "base \<le> 257"
    using dd by auto
  show ?thesis
  proof (cases "base \<le> n")
    case True
    define P where "P = PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base))"
    have X: "IS_VALID(32 word) t P" "0 \<le> sint (heap_w32 t P)" "sint (heap_w32 t P) \<le> 13"
      using XV[OF True] unfolding P_def by simp_all
    show ?thesis
      unfolding gb_leaf_def P_def[symmetric]
      apply runs_to_vcg
      using b nb nn st u1 u2 u3 X True by (auto simp: ix2 wn INT_MAX_def LONG_MAX_def g_erase_def)
  next
    case False
    show ?thesis
      unfolding gb_leaf_def
      apply runs_to_vcg
      using b nb nn st u1 u2 u3 False by (auto simp: ix2 wn INT_MAX_def LONG_MAX_def g_erase_def)
  qed
qed

lemma ulg_mul_scast:
  fixes f :: "16 word" and a b :: int
  assumes "- 2147483648 \<le> a + b" "a + b \<le> 2147483647"
  shows "UCAST(16 \<rightarrow> addr_bitsize) f * ulg_scast (word_of_int a + word_of_int b) = word_of_int (uint f * (a + b))"
proof -
  have "ulg_scast (word_of_int a + word_of_int b) = (word_of_int a + word_of_int b :: ulg)"
    by (rule ulg_scast_wi2) (use assms in simp_all)
  moreover have "UCAST(16 \<rightarrow> addr_bitsize) f = word_of_int (uint f)"
    by (rule ucast_eq)
  ultimately show ?thesis
    by (simp only: of_int_mult of_int_add)
qed

lemma ulg_mul_scast2:
  fixes f l :: "16 word" and b :: int
  assumes "- 2147483648 \<le> uint l + b" "uint l + b \<le> 2147483647"
  shows "UCAST(16 \<rightarrow> addr_bitsize) f * ulg_scast (ucast l + word_of_int b) = word_of_int (uint f * (uint l + b))"
proof -
  have e: "ucast l = word_of_int (uint l)"
    by (rule ucast_eq)
  have "ulg_scast (word_of_int (uint l) + word_of_int b) = (word_of_int (uint l) + word_of_int b :: ulg)"
    by (rule ulg_scast_wi2) (use assms in simp_all)
  moreover have "UCAST(16 \<rightarrow> addr_bitsize) f = word_of_int (uint f)"
    by (rule ucast_eq)
  ultimately show ?thesis
    unfolding e by (simp only: of_int_mult of_int_add)
qed

lemma gb_leaf_acc:
  fixes t :: lifted_globals and tr base stree n bits :: int
  assumes nb: "0 \<le> n" "0 \<le> tr" "tr + n < 991"
    and st: "stree = - 1 \<or> (0 \<le> stree \<and> stree + n < 991)"
  shows "gb_leaf tr base extra stree n bits \<bullet> t ?\<lbrace>\<lambda>r t'.
    opt_len_'' t' = opt_len_'' t + UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' t.[nat (tr + n)])) *
      ulg_scast (word_of_int bits + word_of_int (xbf t extra base (nat n))) \<and>
    static_len_'' t' = static_len_'' t + (if stree = - 1 then 0 else UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' t.[nat (tr + n)])) *
      ulg_scast (ucast (Len (trees_'' t.[nat (stree + n)])) + word_of_int (xbf t extra base (nat n))))\<rbrace>"
proof -
  have ixt: "unat (word_of_int tr + word_of_int n :: 32 signed word) = nat (tr + n)"
  proof -
    have "(word_of_int tr + word_of_int n :: 32 signed word) = word_of_int (tr + n)"
      by simp
    then show ?thesis
      using uw_small[of "tr + n"] nb by auto
  qed
  have ix2: "unat (word_of_int stree + word_of_int n :: 32 signed word) = nat (stree + n)" if "stree \<noteq> - 1"
  proof -
    have "(word_of_int stree + word_of_int n :: 32 signed word) = word_of_int (stree + n)"
      by simp
    then show ?thesis
      using uw_small[of "stree + n"] that st nb by auto
  qed
  have xb1: "xbf t extra base (nat n) = (if base \<le> n then sint (heap_w32 t (PTR_COERCE(32 signed word \<rightarrow> 32 word) (extra +\<^sub>p (n - base)))) else 0)"
    unfolding xbf_def using nb by simp
  show ?thesis
    unfolding gb_leaf_def xb1
    apply runs_to_vcg
    apply (simp_all add: ixt ix2)
    done
qed

lemma gb_leaf_full:
  fixes t :: lifted_globals and tr base stree n bits :: int
  assumes b: "0 \<le> bits" "bits < 16" and nb: "0 \<le> n" "0 \<le> tr" "tr + n < 991"
    and dd: "extra = ELP \<and> base = 257 \<and> n < 286 \<or> extra = EDP \<and> base = 0 \<and> n < 30 \<or> extra = EBP \<and> base = 0 \<and> n < 19"
    and st: "stree = - 1 \<or> (0 \<le> stree \<and> stree + n < 991)"
    and et: "etabs_ok t"
  shows "gb_leaf tr base extra stree n bits \<bullet> t \<lbrace>\<lambda>r t'. (r = Result () \<and>
    bl_count_'' t' = fupdate (nat bits) (\<lambda>v. v + 1) (bl_count_'' t) \<and> trees_'' t' = trees_'' t \<and> g_erase t' = g_erase t) \<and>
    (opt_len_'' t' = opt_len_'' t + UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' t.[nat (tr + n)])) *
      ulg_scast (word_of_int bits + word_of_int (xbf t extra base (nat n))) \<and>
    static_len_'' t' = static_len_'' t + (if stree = - 1 then 0 else UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' t.[nat (tr + n)])) *
      ulg_scast (ucast (Len (trees_'' t.[nat (stree + n)])) + word_of_int (xbf t extra base (nat n)))))\<rbrace>"
  by (rule runs_to_of_runs_to_partial_runs_to'[OF gb_leaf_correct[OF assms]
    runs_to_partial_conj[OF runs_to_partial_of_runs_to[OF gb_leaf_correct[OF assms]] gb_leaf_acc[OF nb st]]])


lemma aforest_dad_cong:
  assumes "aforest E S nd Ts Rl D" "\<forall>x < nd. D' x = D x"
  shows "aforest E S nd Ts Rl D'"
proof -
  note f = aforest_facts[OF assms(1)]
  have A: "\<forall>x \<in> set Rl. x < nd"
    using f(2,9) by auto
  have B: "\<forall>(c, p) \<in> set (concat (map edges Ts)). c < nd"
  proof
    fix e
    assume e: "e \<in> set (concat (map edges Ts))"
    obtain c p where cp: "e = (c, p)"
      by (cases e)
    obtain t where "t \<in> set Ts" "(c, p) \<in> set (edges t)"
      using e unfolding cp by auto
    then have "c \<in> set (concat (map ids Ts))"
      using edges_ids_fst by fastforce
    then show "case e of (c, p) \<Rightarrow> c < nd"
      using f(2) unfolding cp by blast
  qed
  have DE: "\<forall>(c, p) \<in> set (concat (map edges Ts)). D c = p"
    using assms(1) unfolding aforest_def Let_def by (elim conjE) assumption
  have DR: "\<forall>i < length Rl. D (Rl ! i) \<in> set (map rid Ts) \<or> (\<exists>i' < i. Rl ! i' = D (Rl ! i))"
    using assms(1) unfolding aforest_def Let_def by (elim conjE) assumption
  have E': "\<forall>(c, p) \<in> set (concat (map edges Ts)). D' c = p"
  proof
    fix e
    assume e: "e \<in> set (concat (map edges Ts))"
    obtain c p where cp: "e = (c, p)"
      by (cases e)
    have "c < nd" "D c = p"
      using B DE e unfolding cp by auto
    then show "case e of (c, p) \<Rightarrow> D' c = p"
      using assms(2) unfolding cp by simp
  qed
  have R': "\<forall>i < length Rl. D' (Rl ! i) \<in> set (map rid Ts) \<or> (\<exists>i' < i. Rl ! i' = D' (Rl ! i))"
  proof (intro allI impI)
    fix i
    assume i: "i < length Rl"
    then have "Rl ! i < nd"
      using A nth_mem by blast
    then have "D' (Rl ! i) = D (Rl ! i)"
      using assms(2) by simp
    then show "D' (Rl ! i) \<in> set (map rid Ts) \<or> (\<exists>i' < i. Rl ! i' = D' (Rl ! i))"
      using DR i by simp
  qed
  show ?thesis
    unfolding aforest_def Let_def by (intro conjI f(1) f(2) f(3) f(4) f(5) f(6) f(7) f(8) f(9) E' R')
qed

lemma edge_child_not_root:
  assumes "distinct (ids t)" "(c, p) \<in> set (edges t)"
  shows "c \<noteq> rid t"
proof (cases t)
  case (Leaf x)
  then show ?thesis
    using assms(2) by simp
next
  case (Node x l r)
  have "c \<in> set (ids l) \<union> set (ids r)"
    using assms(2) rid_in_ids[of l] rid_in_ids[of r] edges_ids_fst[of c p l] edges_ids_fst[of c p r]
    unfolding Node by auto
  moreover have "x \<notin> set (ids l) \<union> set (ids r)"
    using assms(1) unfolding Node by simp
  ultimately show ?thesis
    unfolding Node by auto
qed

text \<open>The parent of the root of a single tree does not matter: \<open>gen_bitlen\<close> overwrites it.\<close>

lemma aforest_dad_cong1:
  assumes af: "aforest E S nd [T] Rl D" and DD: "\<forall>x < nd. x \<noteq> rid T \<longrightarrow> D' x = D x"
  shows "aforest E S nd [T] Rl D'"
proof -
  note f = aforest_facts[OF af]
  have dI: "distinct (ids T)"
    using f(1) by simp
  have A: "\<forall>x \<in> set Rl. x < nd \<and> x \<noteq> rid T"
    using f(2,9) by auto
  have B: "\<forall>(c, p) \<in> set (edges T). c < nd \<and> c \<noteq> rid T"
  proof
    fix e
    assume e: "e \<in> set (edges T)"
    obtain c p where cp: "e = (c, p)"
      by (cases e)
    have "c \<in> set (ids T)"
      using e edges_ids_fst unfolding cp by fastforce
    then show "case e of (c, p) \<Rightarrow> c < nd \<and> c \<noteq> rid T"
      using f(2) edge_child_not_root[OF dI e[unfolded cp]] unfolding cp by simp
  qed
  have DE: "\<forall>(c, p) \<in> set (edges T). D c = p"
    using af unfolding aforest_def Let_def by (elim conjE) simp
  have DR: "\<forall>i < length Rl. D (Rl ! i) \<in> set (map rid [T]) \<or> (\<exists>i' < i. Rl ! i' = D (Rl ! i))"
    using af unfolding aforest_def Let_def by (elim conjE) assumption
  have E': "\<forall>(c, p) \<in> set (concat (map edges [T])). D' c = p"
    using B DE DD by auto
  have R': "\<forall>i < length Rl. D' (Rl ! i) \<in> set (map rid [T]) \<or> (\<exists>i' < i. Rl ! i' = D' (Rl ! i))"
  proof (intro allI impI)
    fix i
    assume i: "i < length Rl"
    then have "Rl ! i < nd" "Rl ! i \<noteq> rid T"
      using A nth_mem by blast+
    then have "D' (Rl ! i) = D (Rl ! i)"
      using DD by simp
    then show "D' (Rl ! i) \<in> set (map rid [T]) \<or> (\<exists>i' < i. Rl ! i' = D' (Rl ! i))"
      using DR i by simp
  qed
  show ?thesis
    unfolding aforest_def Let_def by (intro conjI f(1) f(2) f(3) f(4) f(5) f(6) f(7) f(8) f(9) E' R')
qed

lemma gb_find_correct:
  fixes s :: lifted_globals and b0 :: int
  assumes b0: "0 \<le> b0" "b0 < 16" and ex: "\<exists>b. 1 \<le> b \<and> b \<le> b0 \<and> bl_count_'' s.[nat b] \<noteq> 0"
  shows "gb_find b0 \<bullet> s \<lbrace>\<lambda>r t. \<exists>b. r = Result b \<and> t = s \<and> 1 \<le> b \<and> b \<le> b0 \<and> bl_count_'' s.[nat b] \<noteq> 0\<rbrace>"
proof -
  define I where "I = (\<lambda>(b :: int) (t :: lifted_globals). t = s \<and> 0 \<le> b \<and> b \<le> b0 \<and>
    (\<exists>b'. 1 \<le> b' \<and> b' \<le> b \<and> bl_count_'' s.[nat b'] \<noteq> 0))"
  show ?thesis
    unfolding gb_find_def
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(b :: int, t :: lifted_globals). nat b)"])
    subgoal by simp
    subgoal using b0 ex unfolding I_def by simp
    subgoal premises p for b t
    proof -
      have q: "t = s" "0 \<le> b" "b \<le> b0" "\<exists>b'. 1 \<le> b' \<and> b' \<le> b \<and> bl_count_'' s.[nat b'] \<noteq> 0"
        using p(2) unfolding I_def by simp_all
      then obtain b' where b': "1 \<le> b'" "b' \<le> b" "bl_count_'' s.[nat b'] \<noteq> 0"
        by blast
      have "bl_count_'' s.[nat b] \<noteq> 0"
        using p(1) q(1) by (simp add: uint_0_iff)
      then show ?thesis
        using q b' by auto
    qed
    subgoal premises p for b t
    proof -
      have q: "t = s" "0 \<le> b" "b \<le> b0" "\<exists>b'. 1 \<le> b' \<and> b' \<le> b \<and> bl_count_'' s.[nat b'] \<noteq> 0"
        using p(2) unfolding I_def by simp_all
      then obtain b' where b': "1 \<le> b'" "b' \<le> b" "bl_count_'' s.[nat b'] \<noteq> 0"
        by blast
      have z: "bl_count_'' s.[nat b] = 0"
        using p(1) q(1) by (simp add: uint_0_iff)
      then have "b' \<noteq> b"
        using b' by auto
      then have "b' \<le> b - 1"
        using b' by simp
      then show ?thesis
        apply runs_to_vcg
        using q b' b0 unfolding I_def by (auto simp: INT_MAX_def LONG_MAX_def)
    qed
    done
qed

definition cA :: "16 word[16] \<Rightarrow> nat \<Rightarrow> nat" where
  "cA A b = unat (A.[b])"

lemma rep_arr:
  fixes A :: "16 word[16]"
  assumes b: "1 \<le> b" "b < mx" "mx \<le> 15" and cb: "cA A b \<noteq> 0" and small: "\<forall>b' < 16. cA A b' \<le> 300"
    and cm: "1 \<le> cA A mx \<or> Suc b = mx"
  defines "A' \<equiv> fupdate mx (\<lambda>v. v - 1) (fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A))"
  shows "\<forall>b' < 16. cA A' b' = rep_step mx b (cA A) b'"
proof (intro allI impI)
  fix b' :: nat
  assume b': "b' < 16"
  have m1: "unat (w - 1) = unat w - 1" if "w \<noteq> 0" for w :: "16 word"
    using that by (simp add: unat_minus_one)
  have p2: "unat (w + 2) = unat w + 2" if "unat w \<le> 300" for w :: "16 word"
    using unat_add_lem[of w 2] that by simp
  have bS: "Suc b < 16"
    using b by simp
  have A1: "cA (fupdate b (\<lambda>v. v - 1) A) j = (if j = b then cA A b - 1 else cA A j)" if "j < 16" for j
  proof -
    have nz: "A.[b] \<noteq> 0"
      using cb unfolding cA_def by auto
    show ?thesis
      unfolding cA_def using that b m1[OF nz] by (simp add: fupdate_index)
  qed
  have A2: "cA (fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A)) j =
      (if j = Suc b then cA A (Suc b) + 2 else if j = b then cA A b - 1 else cA A j)" if "j < 16" for j
  proof -
    have "unat ((fupdate b (\<lambda>v. v - 1) A).[Suc b]) \<le> 300"
      using A1[OF bS] small bS by (simp add: cA_def)
    then show ?thesis
      using that A1[OF that] A1[OF bS] bS p2 unfolding cA_def by (simp add: fupdate_index)
  qed
  have A2m: "cA (fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A)) mx \<noteq> 0"
    using A2[of mx] b cm by auto
  define X where "X = fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A)"
  have nzX: "X.[mx] \<noteq> 0"
    using A2m unfolding cA_def X_def by auto
  have ax: "A'.[b'] = (if b' = mx then X.[mx] - 1 else X.[b'])"
    unfolding A'_def X_def[symmetric] using b' b by (simp add: fupdate_index)
  have "cA A' b' = (if b' = mx then cA X mx - 1 else cA X b')"
    unfolding cA_def ax using m1[OF nzX] by simp
  then have "cA A' b' = (if b' = mx then cA (fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A)) mx - 1
      else cA (fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A)) b')"
    unfolding X_def .
  then show "cA A' b' = rep_step mx b (cA A) b'"
    unfolding rep_step_def using A2[OF b'] A2[of mx] b by auto
qed

lemma rep_inv_cong:
  assumes "rep_inv mx n c ov" "\<forall>b \<le> mx. c' b = c b"
  shows "rep_inv mx n c' ov"
proof -
  have "ksum mx c' = ksum mx c" "csum mx c' = csum mx c"
    unfolding ksum_def csum_def using assms(2) by (auto intro: sum.cong)
  then show ?thesis
    using assms unfolding rep_inv_def by simp
qed

lemma gb_rep_correct:
  fixes s :: lifted_globals and mxl ov0 :: int
  assumes ml: "1 \<le> mxl" "mxl \<le> 15" and R: "rep_inv (nat mxl) n (cA (bl_count_'' s)) (nat ov0)" "0 \<le> ov0"
    and hz: "\<forall>b. nat mxl < b \<and> b < 16 \<longrightarrow> cA (bl_count_'' s) b = 0" and nb: "n \<le> 286"
  shows "gb_rep mxl ov0 \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>A. t = bl_count_''_update (\<lambda>_. A) s \<and>
    rep_inv (nat mxl) n (cA A) 0 \<and> (\<forall>b. nat mxl < b \<and> b < 16 \<longrightarrow> cA A b = 0))\<rbrace>"
proof -
  define mx where "mx = nat mxl"
  have mx: "1 \<le> mx" "mx \<le> 15" "mxl = int mx"
    unfolding mx_def using ml by (simp_all)
  define I where "I = (\<lambda>(ov :: int) (t :: lifted_globals). 0 \<le> ov \<and> (\<exists>A. t = bl_count_''_update (\<lambda>_. A) s \<and>
    rep_inv mx n (cA A) (nat ov) \<and> (\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0)))"
  have I_intro: "I ov (bl_count_''_update (\<lambda>_. A) s)"
    if "0 \<le> ov" "rep_inv mx n (cA A) (nat ov)" "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0" for ov A
    unfolding I_def using that by (blast)
  have i0: "I ov0 s"
    using I_intro[OF R(2) R(1)[folded mx_def] hz[folded mx_def]] by (simp)
  show ?thesis
    unfolding gb_rep_def mx_def[symmetric]
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(ov :: int, t :: lifted_globals). nat ov)"])
    subgoal by (simp)
    subgoal by (rule i0)
    subgoal premises p for ov t
    proof -
      obtain A where A: "t = bl_count_''_update (\<lambda>_. A) s" "rep_inv mx n (cA A) (nat ov)"
          "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0" "0 \<le> ov"
        using p(2) unfolding I_def by (blast)
      have ov: "ov = 0"
        using p(1) A(4) by (simp)
      have r0: "rep_inv mx n (cA A) 0"
        using A(2) ov by simp
      show ?thesis
        unfolding ov by (intro conjI exI[of _ A]) (simp_all add: A(1) A(3) r0)
    qed
    subgoal premises p for ov t
    proof -
      obtain A where A: "t = bl_count_''_update (\<lambda>_. A) s" "rep_inv mx n (cA A) (nat ov)"
          "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0" "0 \<le> ov"
        using p(2) unfolding I_def by (blast)
      have ov0: "0 < nat ov"
        using p(1) by (simp)
      obtain b where b: "1 \<le> b" "b < mx" "cA A b \<noteq> 0"
        using rep_exists[OF A(2) ov0 mx(1)] by (blast)
      have ex: "\<exists>b. 1 \<le> b \<and> b \<le> mxl - 1 \<and> bl_count_'' t.[nat b] \<noteq> 0"
        using b mx A(1) unfolding cA_def by (intro exI[of _ "int b"]) auto
      have small: "\<forall>b' < 16. cA A b' \<le> 300"
      proof (intro allI impI)
        fix b' :: nat
        assume b': "b' < 16"
        show "cA A b' \<le> 300"
        proof (cases "b' \<le> mx")
          case True
          have "cA A b' \<le> csum mx (cA A)"
            unfolding csum_def using True by (intro member_le_sum) simp_all
          then show ?thesis
            using A(2) nb unfolding rep_inv_def by (simp)
        next
          case False
          then show ?thesis
            using A(3) b' by (simp)
        qed
      qed
      have "nat ov \<le> 2 * cA A mx"
        using A(2) unfolding rep_inv_def by (elim conjE) assumption
      then have cm: "1 \<le> cA A mx"
        using ov0 by linarith
      show ?thesis
        apply runs_to_vcg
          using mx apply (simp)
         using mx apply (simp)
        apply (rule runs_to_weaken[OF gb_find_correct[OF _ _ ex]])
          using mx apply (simp)
         using mx apply (simp)
        apply (clarsimp)
        subgoal premises g for v
        proof -
          define bn where "bn = nat v"
          have bn: "v = int bn" "1 \<le> bn" "bn < mx"
            using g(1,2) mx unfolding bn_def by (simp_all)
          have cb: "cA A bn \<noteq> 0"
            using g(3) A(1) unfolding cA_def bn_def by (simp add: unat_gt_0)
          have ix: "unat (word_of_int v + 1 :: 32 signed word) = Suc bn"
          proof -
            have "(word_of_int v + 1 :: 32 signed word) = word_of_int (v + 1)"
              by (simp)
            then show ?thesis
              using uw_small[of "v + 1"] bn mx by (simp add: nat_add_distrib)
          qed
          define A' where "A' = fupdate mx (\<lambda>v. v - 1) (fupdate (Suc bn) (\<lambda>v. v + 2) (fupdate bn (\<lambda>v. v - 1) A))"
          have ra: "\<forall>b' < 16. cA A' b' = rep_step mx bn (cA A) b'"
            unfolding A'_def by (rule rep_arr[OF bn(2,3) mx(2) cb small]) (use cm in simp)
          have ri: "rep_inv mx n (rep_step mx bn (cA A)) (nat ov - 2)"
            by (rule rep_step_inv[OF A(2) ov0 bn(2,3) cb])
          have ri': "rep_inv mx n (cA A') (nat (ov - 2))"
          proof -
            have "nat (ov - 2) = nat ov - 2"
              by (simp)
            then show ?thesis
              using rep_inv_cong[OF ri] ra mx(2) by (simp)
          qed
          have hz': "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A' b = 0"
            using ra A(3) bn unfolding rep_step_def by (simp)
          have ev: "2 \<le> ov"
          proof -
            have "even (nat ov)"
              using A(2) unfolding rep_inv_def by (elim conjE) assumption
            then have "nat ov \<noteq> 1"
              by (auto)
            then have "2 \<le> nat ov"
              using ov0 by (linarith)
            then show ?thesis
              using A(4) by (simp add: le_nat_iff)
          qed
          have ix': "unat (word_of_nat bn + 1 :: 32 signed word) = Suc bn"
            using ix unfolding bn(1) by simp
          have u0: "0 \<le> uint w" "uint w < 65536" for w :: "16 word"
            using uint_lt2p[of w] by simp_all
          have ub: "uint w \<le> 2147483645" "uint w \<le> 2147483648" "- 2147483648 < uint w" for w :: "16 word"
            using u0[of w] by linarith+
          have "nat ov \<le> 2 * cA A mx"
            using A(2) unfolding rep_inv_def by (elim conjE) assumption
          moreover have "cA A mx \<le> 300"
            using small mx(2) by simp
          ultimately have "nat ov \<le> 600"
            by linarith
          then have ovb: "ov \<le> 600"
            by simp
          have st: "bl_count_''_update (fupdate mx (\<lambda>v. v - 1) \<circ> (fupdate (Suc bn) (\<lambda>v. v + 2) \<circ> fupdate bn (\<lambda>v. v - 1))) t =
              bl_count_''_update (\<lambda>_. A') s"
            unfolding A(1) A'_def by (simp)
          have i: "I (ov - 2) (bl_count_''_update (\<lambda>_. A') s)"
            by (rule I_intro) (use ev ri' hz' in simp_all)
          show ?thesis
            unfolding bn(1) ix
            apply runs_to_vcg
                     using bn mx apply (simp_all add: INT_MAX_def LONG_MAX_def)
            unfolding ix' st using ub ovb i p(1) by simp_all
        qed
        done
    qed
    done
qed

definition lenf :: "int \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> nat" where
  "lenf tr t x = unat (Len (trees_'' t.[nat tr + x]))"

text \<open>After phase 1 of \<open>gen_bitlen\<close> has visited the nodes \<open>L\<close>, starting from \<open>t0\<close>.\<close>

definition oacc :: "lifted_globals \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 32 signed word ptr \<Rightarrow> int \<Rightarrow> nat list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "oacc t0 tr mxc base extra stree L t \<longleftrightarrow>
     opt_len_'' t = opt_len_'' t0 +
       word_of_int (\<Sum>x\<leftarrow>filter (\<lambda>x. x \<le> nat mxc) L. fqf t0 tr x * (int (lenf tr t x) + xbf t0 extra base x)) \<and>
     static_len_'' t = static_len_'' t0 + word_of_int (if stree = - 1 then 0 else
       \<Sum>x\<leftarrow>filter (\<lambda>x. x \<le> nat mxc) L. fqf t0 tr x * (slf t0 stree x + xbf t0 extra base x))"

lemma oacc_nil: "oacc t0 tr mxc base extra stree [] t0"
  by (simp add: oacc_def)

lemma oacc_step:
  assumes a: "oacc t0 tr mxc base extra stree L t" and fr: "\<forall>y \<in> set L. lenf tr t' y = lenf tr t y"
    and lf: "x \<le> nat mxc \<Longrightarrow> opt_len_'' t' = opt_len_'' t + word_of_int (fqf t0 tr x * (int (lenf tr t' x) + xbf t0 extra base x)) \<and>
      static_len_'' t' = static_len_'' t + word_of_int (if stree = - 1 then 0 else fqf t0 tr x * (slf t0 stree x + xbf t0 extra base x))"
    and nl: "\<not> x \<le> nat mxc \<Longrightarrow> opt_len_'' t' = opt_len_'' t \<and> static_len_'' t' = static_len_'' t"
  shows "oacc t0 tr mxc base extra stree (L @ [x]) t'"
proof -
  have e: "(\<Sum>y\<leftarrow>filter (\<lambda>x. x \<le> nat mxc) L. fqf t0 tr y * (int (lenf tr t' y) + xbf t0 extra base y)) =
      (\<Sum>y\<leftarrow>filter (\<lambda>x. x \<le> nat mxc) L. fqf t0 tr y * (int (lenf tr t y) + xbf t0 extra base y))"
    using fr by (intro arg_cong[where f = sum_list] map_cong) auto
  show ?thesis
  proof (cases "x \<le> nat mxc")
    case True
    then show ?thesis
      using a lf[OF True] e unfolding oacc_def by (simp add: of_int_add)
  next
    case False
    then show ?thesis
      using a nl[OF False] e unfolding oacc_def by simp
  qed
qed

definition inv3 :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "inv3 tr mxc mx Rl hm c t3 bits n h t \<longleftrightarrow> int (Suc hm) \<le> h \<and> h \<le> 573 \<and> n \<le> c bits \<and>
     (\<forall>x \<in> set (filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl)). bits \<le> lenf tr t x \<and> lenf tr t x \<le> mx) \<and>
     (\<forall>b. bits \<le> b \<and> b \<le> mx \<longrightarrow> length (filter (\<lambda>x. lenf tr t x = b) (filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl))) =
        (if b = bits then c bits - n else c b)) \<and>
     length (filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl)) = (\<Sum>b \<in> {bits<..mx}. c b) + (c bits - n) \<and>
     (\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl)) \<longrightarrow>
        Len (trees_'' t.[i]) = Len (trees_'' t3.[i])) \<and>
     g_erase t = g_erase t3 \<and> bl_count_'' t = bl_count_'' t3 \<and>
     opt_len_'' t = opt_len_'' t3 +
       word_of_int (\<Sum>x\<leftarrow>filter (\<lambda>x. x \<le> nat mxc) Rl. fqf t3 tr x * (int (lenf tr t x) - int (lenf tr t3 x))) \<and>
     static_len_'' t = static_len_'' t3"

lemma inv3_more:
  assumes inv: "inv3 tr mxc mx Rl hm c t3 bits n h t" and n: "1 \<le> n" and b: "bits \<le> mx"
    and cnt: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = (\<Sum>b \<in> {0<..mx}. c b)" and b1: "1 \<le> bits"
    and lR: "length Rl = 572 - hm"
  shows "int (Suc hm) < h"
proof -
  define j where "j = nat h - Suc hm"
  define lf where "lf = (\<lambda>x :: nat. x \<le> nat mxc)"
  have I: "int (Suc hm) \<le> h" "h \<le> 573" "n \<le> c bits"
      "length (filter lf (drop j Rl)) = (\<Sum>b \<in> {bits<..mx}. c b) + (c bits - n)"
    using inv unfolding inv3_def j_def[symmetric] lf_def[symmetric] by simp_all
  have s1: "(\<Sum>b \<in> {bits..mx}. c b) = c bits + (\<Sum>b \<in> {bits<..mx}. c b)"
  proof -
    have "{bits..mx} = insert bits {bits<..mx}"
      using b by auto
    then show ?thesis
      by simp
  qed
  have s2: "(\<Sum>b \<in> {bits..mx}. c b) \<le> (\<Sum>b \<in> {0<..mx}. c b)"
    by (rule sum_mono2) (use b1 in auto)
  have "length (filter lf (drop j Rl)) < length (filter lf Rl)"
    using I(3,4) s1 s2 cnt n unfolding lf_def by linarith
  moreover have "filter lf Rl = filter lf (take j Rl) @ filter lf (drop j Rl)"
    by (metis append_take_drop_id filter_append)
  ultimately have "filter lf (take j Rl) \<noteq> []"
    by auto
  then have "0 < j"
    by (cases j) auto
  then show ?thesis
    using I(1) unfolding j_def by linarith
qed

lemma sum_list_upd1:
  fixes g g' :: "nat \<Rightarrow> int"
  assumes "distinct L" "m \<in> set L" "\<forall>y \<in> set L. y \<noteq> m \<longrightarrow> g' y = g y"
  shows "(\<Sum>y\<leftarrow>L. g' y) = (\<Sum>y\<leftarrow>L. g y) + (g' m - g m)"
proof -
  have a: "(\<Sum>y\<leftarrow>L. g' y) = (\<Sum>y\<in>set L. g' y)" "(\<Sum>y\<leftarrow>L. g y) = (\<Sum>y\<in>set L. g y)"
    using assms(1) by (simp_all add: sum_list_distinct_conv_sum_set)
  have b: "(\<Sum>y\<in>set L. g' y) = g' m + (\<Sum>y\<in>set L - {m}. g' y)" "(\<Sum>y\<in>set L. g y) = g m + (\<Sum>y\<in>set L - {m}. g y)"
    using assms(2) by (simp_all add: sum.remove)
  have c: "(\<Sum>y\<in>set L - {m}. g' y) = (\<Sum>y\<in>set L - {m}. g y)"
    using assms(3) by (intro sum.cong) auto
  show ?thesis
    unfolding a b c by simp
qed

lemma inv3_step:
  assumes inv: "inv3 tr mxc mx Rl hm c t3 bits n h t" and hgt: "int (Suc hm) < h"
    and dRl: "distinct Rl" and lR: "length Rl = 572 - hm" and bnd: "\<forall>y \<in> set Rl. nat tr + y < 991"
    and m: "m = Rl ! (nat h - Suc hm - 1)"
    and t': "g_erase t' = g_erase t" "bl_count_'' t' = bl_count_'' t"
      "\<forall>i < 991. i \<noteq> nat tr + m \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t.[i])"
    and lm: "m \<le> nat mxc \<Longrightarrow> lenf tr t' m = bits \<and> 1 \<le> n" and nm: "\<not> m \<le> nat mxc \<Longrightarrow> t' = t"
    and n': "n' = (if m \<le> nat mxc then n - 1 else n)" and bm: "bits \<le> mx"
    and ac: "m \<le> nat mxc \<Longrightarrow> opt_len_'' t' = opt_len_'' t + word_of_int (fqf t3 tr m * (int (lenf tr t' m) - int (lenf tr t m))) \<and>
      static_len_'' t' = static_len_'' t"
  shows "inv3 tr mxc mx Rl hm c t3 bits n' (h - 1) t'"
proof -
  define j where "j = nat h - Suc hm"
  define lf where "lf = (\<lambda>x :: nat. x \<le> nat mxc)"
  have h573: "h \<le> 573"
    using inv unfolding inv3_def by (elim conjE) assumption
  have a: "Suc hm < nat h"
    using hgt by (simp add: zless_nat_eq_int_zless)
  have b: "nat h \<le> 573"
    using h573 by simp
  have j0: "0 < j" "j \<le> length Rl"
    using a b unfolding j_def lR by arith+
  have hj: "nat (h - 1) - Suc hm = j - 1"
    using hgt unfolding j_def by simp
  have dj: "drop (j - 1) Rl = m # drop j Rl"
    using j0 m unfolding j_def[symmetric] by (metis Cons_nth_drop_Suc Suc_diff_1 diff_less less_le_trans zero_less_one)
  have mn: "m \<notin> set (drop j Rl)"
    using dj dRl by (metis distinct.simps(2) distinct_drop)
  note I = inv[unfolded inv3_def, folded j_def lf_def]
  have Ilen: "\<forall>x \<in> set (filter lf (drop j Rl)). bits \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
    using I by (elim conjE) assumption
  have Icnt: "\<forall>b. bits \<le> b \<and> b \<le> mx \<longrightarrow> length (filter (\<lambda>x. lenf tr t x = b) (filter lf (drop j Rl))) =
        (if b = bits then c bits - n else c b)"
    using I by (elim conjE) assumption
  have Ilq: "length (filter lf (drop j Rl)) = (\<Sum>b \<in> {bits<..mx}. c b) + (c bits - n)"
    using I by (elim conjE) assumption
  have Ifr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (filter lf (drop j Rl)) \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t3.[i])"
    using I by (elim conjE) assumption
  have Ig: "g_erase t = g_erase t3" "bl_count_'' t = bl_count_'' t3" "n \<le> c bits" "int (Suc hm) \<le> h" "h \<le> 573"
    using I by simp_all
  have same: "lenf tr t' x = lenf tr t x" if "x \<in> set (drop j Rl)" for x
  proof -
    have "x \<noteq> m"
      using that mn by auto
    moreover have "nat tr + x < 991"
      using bnd that by (meson in_set_dropD)
    ultimately show ?thesis
      unfolding lenf_def using t'(3) by simp
  qed
  have fl: "filter (\<lambda>x. lenf tr t' x = b) (filter lf (drop j Rl)) = filter (\<lambda>x. lenf tr t x = b) (filter lf (drop j Rl))" for b
    by (rule filter_cong) (auto simp: same)
  show ?thesis
  proof (cases "m \<le> nat mxc")
    case True
    note L = lm[OF True]
    have lq: "filter lf (drop (j - 1) Rl) = m # filter lf (drop j Rl)"
      unfolding dj using True unfolding lf_def by simp
    have A1: "\<forall>x \<in> set (filter lf (drop (j - 1) Rl)). bits \<le> lenf tr t' x \<and> lenf tr t' x \<le> mx"
      unfolding lq using L Ilen same bm by auto
    have A2: "\<forall>b. bits \<le> b \<and> b \<le> mx \<longrightarrow> length (filter (\<lambda>x. lenf tr t' x = b) (filter lf (drop (j - 1) Rl))) =
        (if b = bits then c bits - n' else c b)"
      unfolding lq n' using True L Icnt fl Ig(3) by auto
    have A3: "length (filter lf (drop (j - 1) Rl)) = (\<Sum>b \<in> {bits<..mx}. c b) + (c bits - n')"
      unfolding lq n' using True L Ilq Ig(3) by simp
    have A4: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (filter lf (drop (j - 1) Rl)) \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t3.[i])"
      unfolding lq using t'(3) Ifr by auto
    have A5: "opt_len_'' t' = opt_len_'' t3 + word_of_int (\<Sum>x\<leftarrow>filter lf Rl. fqf t3 tr x * (int (lenf tr t' x) - int (lenf tr t3 x))) \<and>
        static_len_'' t' = static_len_'' t3"
    proof -
      have Io: "opt_len_'' t = opt_len_'' t3 + word_of_int (\<Sum>x\<leftarrow>filter lf Rl. fqf t3 tr x * (int (lenf tr t x) - int (lenf tr t3 x)))"
          "static_len_'' t = static_len_'' t3"
        using inv unfolding inv3_def lf_def by simp_all
      have mR: "m \<in> set (filter lf Rl)"
      proof -
        have "m \<in> set (drop (j - 1) Rl)"
          unfolding dj by simp
        then have "m \<in> set Rl"
          by (meson in_set_dropD)
        then show ?thesis
          using True unfolding lf_def by simp
      qed
      have oth: "\<forall>y \<in> set (filter lf Rl). y \<noteq> m \<longrightarrow> fqf t3 tr y * (int (lenf tr t' y) - int (lenf tr t3 y)) =
          fqf t3 tr y * (int (lenf tr t y) - int (lenf tr t3 y))"
      proof (intro ballI impI)
        fix y
        assume y: "y \<in> set (filter lf Rl)" "y \<noteq> m"
        then have "nat tr + y < 991"
          using bnd by simp
        then have "lenf tr t' y = lenf tr t y"
          unfolding lenf_def using t'(3) y(2) by simp
        then show "fqf t3 tr y * (int (lenf tr t' y) - int (lenf tr t3 y)) = fqf t3 tr y * (int (lenf tr t y) - int (lenf tr t3 y))"
          by simp
      qed
      have sm: "(\<Sum>x\<leftarrow>filter lf Rl. fqf t3 tr x * (int (lenf tr t' x) - int (lenf tr t3 x))) =
          (\<Sum>x\<leftarrow>filter lf Rl. fqf t3 tr x * (int (lenf tr t x) - int (lenf tr t3 x))) +
          (fqf t3 tr m * (int (lenf tr t' m) - int (lenf tr t3 m)) - fqf t3 tr m * (int (lenf tr t m) - int (lenf tr t3 m)))"
        by (rule sum_list_upd1[OF distinct_filter[OF dRl] mR oth])
      have dd: "fqf t3 tr m * (int (lenf tr t' m) - int (lenf tr t3 m)) - fqf t3 tr m * (int (lenf tr t m) - int (lenf tr t3 m)) =
          fqf t3 tr m * (int (lenf tr t' m) - int (lenf tr t m))"
        by (simp add: algebra_simps)
      show ?thesis
        using Io ac[OF True] unfolding sm dd by (simp add: add.assoc)
    qed
    show ?thesis
      unfolding inv3_def hj lf_def[symmetric]
      using A1 A2 A3 A4 A5 t'(1,2) Ig hgt n' True L by simp
  next
    case False
    have tt: "t' = t"
      by (rule nm[OF False])
    have lq: "filter lf (drop (j - 1) Rl) = filter lf (drop j Rl)"
      unfolding dj using False unfolding lf_def by simp
    show ?thesis
      unfolding inv3_def hj lf_def[symmetric] lq tt n' using I False hgt by simp
  qed
qed

definition ph1_post :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> htree \<Rightarrow> nat list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> int \<Rightarrow> bool" where
  "ph1_post tr mxc mxn T Rl t0 t ov \<longleftrightarrow>
     ov = int (length (filter (\<lambda>x. mxn < dep T x) Rl)) \<and>
     (\<forall>b < 16. unat (bl_count_'' t.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) Rl)) \<and>
     (\<forall>x \<in> set (ids T). lenf tr t x = min (dep T x) mxn) \<and>
     (\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t0.[i])) \<and>
     g_erase t = g_erase t0"

definition ph1_inv :: "int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> htree \<Rightarrow> nat list \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ph1_inv tr mxc mxn T Rl t0 k ov t \<longleftrightarrow>
     ov = int (length (filter (\<lambda>x. mxn < dep T x) (take k Rl))) \<and>
     (\<forall>b < 16. unat (bl_count_'' t.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take k Rl))) \<and>
     (\<forall>x \<in> set (rid T # take k Rl). lenf tr t x = min (dep T x) mxn) \<and>
     (\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl) \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t0.[i])) \<and>
     g_erase t = g_erase t0"

lemma ph1_inv_step:
  assumes inv: "ph1_inv tr mxc mxn T Rl t0 k ov t" and k: "k < length Rl" and x: "x = Rl ! k"
    and dist: "distinct (rid T # Rl)" and bnd: "\<forall>y \<in> set (rid T # Rl). nat tr + y < 991"
    and bv: "bv = min (dep T x) mxn"
    and g: "g_erase t' = g_erase t0" and fr: "\<forall>i < 991. i \<noteq> nat tr + x \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t.[i])"
    and lx: "lenf tr t' x = bv"
    and bc: "\<forall>b < 16. unat (bl_count_'' t'.[b]) = unat (bl_count_'' t.[b]) + (if x \<le> nat mxc \<and> b = bv then 1 else 0)"
    and ov: "ov' = ov + (if mxn < dep T x then 1 else 0)"
  shows "ph1_inv tr mxc mxn T Rl t0 (Suc k) ov' t'"
proof -
  note I = inv[unfolded ph1_inv_def]
  have Iov: "ov = int (length (filter (\<lambda>x. mxn < dep T x) (take k Rl)))"
    using I by (elim conjE) assumption
  have Ibc: "\<forall>b < 16. unat (bl_count_'' t.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take k Rl))"
    using I by (elim conjE) assumption
  have Ilen: "\<forall>x \<in> set (rid T # take k Rl). lenf tr t x = min (dep T x) mxn"
    using I by (elim conjE) assumption
  have Ifr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl) \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t0.[i])"
    using I by (elim conjE) assumption
  have tk: "take (Suc k) Rl = take k Rl @ [x]"
    using k x by (simp add: take_Suc_conv_app_nth)
  have xn: "x \<notin> set (rid T # take k Rl)"
  proof -
    have "x \<in> set Rl"
      using x k by simp
    then have "x \<noteq> rid T"
      using dist by auto
    moreover have "x \<notin> set (take k Rl)"
    proof -
      have "distinct (take (Suc k) Rl)"
        using dist by (simp add: distinct_take)
      then show ?thesis
        unfolding tk by simp
    qed
    ultimately show ?thesis
      by simp
  qed
  have xb: "nat tr + x < 991"
    using bnd x k by simp
  have L1: "\<forall>y \<in> set (rid T # take (Suc k) Rl). lenf tr t' y = min (dep T y) mxn"
  proof
    fix y
    assume y: "y \<in> set (rid T # take (Suc k) Rl)"
    show "lenf tr t' y = min (dep T y) mxn"
    proof (cases "y = x")
      case True
      then show ?thesis
        using lx bv by simp
    next
      case False
      then have y': "y \<in> set (rid T # take k Rl)"
        using y unfolding tk by auto
      then have "nat tr + y < 991"
        using bnd set_take_subset[of k Rl] by auto
      then have "lenf tr t' y = lenf tr t y"
        unfolding lenf_def using fr False by simp
      then show ?thesis
        using bspec[OF Ilen y'] by simp
    qed
  qed
  have L2: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take (Suc k) Rl) \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t0.[i])"
  proof (intro allI impI)
    fix i
    assume i: "i < 991" "i \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take (Suc k) Rl)"
    then have "i \<noteq> nat tr + x" "i \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl)"
      unfolding tk by auto
    then show "Len (trees_'' t'.[i]) = Len (trees_'' t0.[i])"
      using fr Ifr i(1) by simp
  qed
  have L3: "\<forall>b < 16. unat (bl_count_'' t'.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take (Suc k) Rl))"
  proof (intro allI impI)
    fix b :: nat
    assume b: "b < 16"
    have "unat (bl_count_'' t'.[b]) = unat (bl_count_'' t.[b]) + (if x \<le> nat mxc \<and> b = bv then 1 else 0)"
      using bc b by blast
    moreover have "unat (bl_count_'' t.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take k Rl))"
      using Ibc b by blast
    ultimately show "unat (bl_count_'' t'.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take (Suc k) Rl))"
      unfolding tk using bv by auto
  qed
  have L4: "ov' = int (length (filter (\<lambda>x. mxn < dep T x) (take (Suc k) Rl)))"
    using ov Iov unfolding tk by simp
  show ?thesis
    unfolding ph1_inv_def by (intro conjI L1 L2 L3 L4 g)
qed

lemma g_erase_trees:
  assumes "g_erase t = g_erase t0" "i < 991"
  shows "Len_update (\<lambda>_. 0) (trees_'' t.[i]) = Len_update (\<lambda>_. 0) (trees_'' t0.[i])"
proof -
  have "(ARRAY i. Len_update (\<lambda>_. 0) (trees_'' t.[i]) :: ct_data_C[991]) = (ARRAY i. Len_update (\<lambda>_. 0) (trees_'' t0.[i]))"
    using arg_cong[OF assms(1), of trees_''] by (simp add: g_erase_def)
  then show ?thesis
    using assms(2) by (simp add: cart_eq)
qed

lemma g_erase_heap:
  assumes "g_erase t = g_erase t0"
  shows "heap_'' t = heap_'' t0"
  using arg_cong[OF assms, of heap_''] by (simp add: g_erase_def)

lemma len_upd_facts:
  fixes y :: lifted_globals
  assumes i: "i < 991" and v: "v \<le> 15"
  defines "y' \<equiv> trees_''_update (fupdate i (Len_update (\<lambda>a. SCAST(32 signed \<rightarrow> 16) (word_of_int (int v))))) y"
  shows "g_erase y' = g_erase y"
    "\<forall>j < 991. j \<noteq> i \<longrightarrow> Len (trees_'' y'.[j]) = Len (trees_'' y.[j])"
    "unat (Len (trees_'' y'.[i])) = v"
proof -
  have a: "(ARRAY j. Len_update (\<lambda>_. 0) (trees_'' y'.[j]) :: ct_data_C[991]) = (ARRAY j. Len_update (\<lambda>_. 0) (trees_'' y.[j]))"
  proof -
    have "Len_update (\<lambda>_. 0) (trees_'' y'.[j]) = Len_update (\<lambda>_. 0) (trees_'' y.[j])" if "j < 991" for j
      unfolding y'_def using i that by (simp add: fupdate_index)
    then show ?thesis
      by (simp add: cart_eq)
  qed
  show "g_erase y' = g_erase y"
    unfolding g_erase_def using a by (simp add: y'_def)
  show "\<forall>j < 991. j \<noteq> i \<longrightarrow> Len (trees_'' y'.[j]) = Len (trees_'' y.[j])"
    unfolding y'_def using i by (simp add: fupdate_index)
  have "unat (SCAST(32 signed \<rightarrow> 16) (word_of_nat v)) = v"
    by (rule unat_scast_nd) (use v in simp)
  then show "unat (Len (trees_'' y'.[i])) = v"
    unfolding y'_def using i by (simp add: fupdate_index)
qed

lemma ph1_loop:
  fixes t0 :: lifted_globals and tr mxl mxc base stree h0 :: int and trw :: "32 signed word" and T :: htree and hm En :: nat
  assumes trw: "sint trw = tr" and tb: "0 \<le> tr" "tr + 2 * int En \<le> 992" and ml: "1 \<le> mxl" "mxl \<le> 15"
    and mxc: "0 \<le> mxc" "mxc < int En"
    and dd: "extra = ELP \<and> base = 257 \<and> En = 286 \<or> extra = EDP \<and> base = 0 \<and> En = 30 \<or> extra = EBP \<and> base = 0 \<and> En = 19"
    and st: "stree = - 1 \<or> (0 \<le> stree \<and> stree + int En \<le> 991)"
    and sd: "stree = - 1 \<or> tr + 2 * int En \<le> stree"
    and hm: "1 \<le> hm" "hm < 573" and h0: "h0 = int (Suc hm)"
    and hp: "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t0.[i])"
    and Rl: "Rl = map (hv t0) [Suc hm..<573]"
    and af: "aforest En S nd [T] Rl (dad tr t0)" and Sm: "\<forall>x \<in> S. x \<le> nat mxc"
    and r0: "lenf tr t0 (rid T) = 0" and bz: "\<forall>b < 16. bl_count_'' t0.[b] = 0"
    and et: "etabs_ok t0"
  shows "whileLoop (\<lambda>(h, overflow) s. h < 573)
     (\<lambda>(h, overflow). do {
        guard (\<lambda>s. 0 \<le> h);
        n \<leftarrow> gets (\<lambda>s. sint (heap_'' s.[nat h]));
        guard (\<lambda>s. uint (Len (trees_'' s.[unat (trw + UCAST(16 \<rightarrow> 32 signed) (Dad (trees_'' s.[unat (trw + word_of_int n)])))])) < INT_MAX);
        guard (\<lambda>s. tr + uint (Dad (trees_'' s.[unat (trw + word_of_int n)])) < 991);
        guard (\<lambda>s. 0 \<le> tr + uint (Dad (trees_'' s.[unat (trw + word_of_int n)])));
        guard (\<lambda>s. tr + n < 991);
        guard (\<lambda>s. 0 \<le> tr + n);
        bits \<leftarrow> gets (\<lambda>s. uint (Len (trees_'' s.[unat (trw + UCAST(16 \<rightarrow> 32 signed) (Dad (trees_'' s.[unat (trw + word_of_int n)])))])) + 1);
        (bits, overflow) \<leftarrow> condition (\<lambda>s. mxl < bits)
           (do { guard (\<lambda>s. 0 \<le> 2147483649 + overflow); guard (\<lambda>s. overflow < INT_MAX); return (mxl, overflow + 1) })
           (return (bits, overflow));
        modify (trees_''_update (fupdate (unat (trw + word_of_int n)) (Len_update (\<lambda>a. SCAST(32 signed \<rightarrow> 16) (word_of_int bits)))));
        unless (mxc < n) (gb_leaf tr base extra stree n bits);
        return (h + 1, overflow)
      }) (h0, 0) \<bullet> t0
    \<lbrace>\<lambda>r t. \<exists>ov. r = Result (573, ov) \<and> ph1_post tr mxc (nat mxl) T Rl t0 t ov \<and> oacc t0 tr mxc base extra stree Rl t\<rbrace>"
proof -
  define mxn where "mxn = nat mxl"
  note f = aforest_facts[OF af]
  have dI: "distinct (ids T)"
    using f(1) by simp
  have sRl: "set Rl = set (ids T) - {rid T}"
    using f(9) by simp
  have dRl: "distinct Rl"
    by (rule f(8))
  have dist: "distinct (rid T # Rl)"
    using dRl sRl by simp
  have lRl: "length Rl = 572 - hm"
    using Rl by simp
  have cS: "card S \<le> En"
  proof -
    have "S \<subseteq> {..<En}"
      using f(5) by auto
    then show ?thesis
      using card_mono[of "{..<En}" S] by simp
  qed
  have ndb: "nd + 1 \<le> 2 * En"
  proof -
    have "1 + (nd - En) = card S"
      using f(7) by simp
    then show ?thesis
      using f(6) cS by arith
  qed
  have idb: "nat tr + y < 991" if "y \<in> set (ids T)" for y
  proof -
    have "y < nd"
      using f(2) that by simp
    then show ?thesis
      using ndb tb by linarith
  qed
  have bnd: "\<forall>y \<in> set (rid T # Rl). nat tr + y < 991"
    using idb sRl rid_in_ids[of T] by auto
  have DE: "\<forall>(c, p) \<in> set (edges T). dad tr t0 c = p"
    using af unfolding aforest_def Let_def by (elim conjE) simp
  have DR: "\<forall>i < length Rl. dad tr t0 (Rl ! i) = rid T \<or> (\<exists>i' < i. Rl ! i' = dad tr t0 (Rl ! i))"
    using af unfolding aforest_def Let_def by (elim conjE) simp
  define I where "I = (\<lambda>(h :: int, ov :: int) (t :: lifted_globals). int (Suc hm) \<le> h \<and> h \<le> 573 \<and>
    ph1_inv tr mxc mxn T Rl t0 (nat h - Suc hm) ov t \<and> oacc t0 tr mxc base extra stree (take (nat h - Suc hm) Rl) t)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((h :: int, ov :: int), t :: lifted_globals). nat (573 - h))"])
    subgoal by simp
    subgoal
      unfolding I_def h0 ph1_inv_def using r0 bz dep_root[OF dI] hm by (simp add: oacc_def)
    subgoal premises p for v t
    proof -
      obtain h ov where v: "v = (h, ov)"
        by (cases v)
      have q1: "h = 573"
        using p unfolding v I_def prod.case by simp
      have q2: "ph1_inv tr mxc mxn T Rl t0 (nat h - Suc hm) ov t"
        using p(2) unfolding v I_def prod.case by (elim conjE) assumption
      have q: "h = 573" "ph1_inv tr mxc mxn T Rl t0 (572 - hm) ov t"
        using q1 q2 by simp_all
      have tk: "take (572 - hm) Rl = Rl"
        using lRl by simp
      have si: "set (rid T # Rl) = set (ids T)"
        using sRl rid_in_ids[of T] by auto
      have q4: "oacc t0 tr mxc base extra stree (take (nat h - Suc hm) Rl) t"
        using p(2) unfolding v I_def prod.case by (elim conjE) assumption
      have q5: "oacc t0 tr mxc base extra stree Rl t"
        using q4 tk unfolding q(1) by simp
      show ?thesis
        using q(2) q5 unfolding v q(1) ph1_post_def ph1_inv_def tk si mxn_def by simp
    qed
    subgoal premises p for v t
    proof -
      obtain h ov where v: "v = (h, ov)"
        by (cases v)
      have q: "h < 573" "int (Suc hm) \<le> h"
        using p unfolding v I_def prod.case by simp_all
      have q3: "ph1_inv tr mxc mxn T Rl t0 (nat h - Suc hm) ov t"
        using p(2) unfolding v I_def prod.case by (elim conjE) assumption
      define k where "k = nat h - Suc hm"
      have hk: "nat h = Suc hm + k" "k < length Rl"
        using q(1,2) lRl unfolding k_def by simp_all
      have ph: "ph1_inv tr mxc mxn T Rl t0 k ov t"
        using q3 unfolding k_def .
      have g: "g_erase t = g_erase t0"
        using ph unfolding ph1_inv_def by (elim conjE) assumption
      have Ilen: "\<forall>x \<in> set (rid T # take k Rl). lenf tr t x = min (dep T x) mxn"
        using ph unfolding ph1_inv_def by (elim conjE) assumption
      have ac: "oacc t0 tr mxc base extra stree (take k Rl) t"
        using p(2) unfolding v I_def prod.case k_def[symmetric] by (elim conjE) assumption
      have Ifr0: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl) \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t0.[i])"
        using ph unfolding ph1_inv_def by (elim conjE) assumption
      define x where "x = Rl ! k"
      have xR: "x \<in> set Rl"
        unfolding x_def using hk(2) by simp
      have tkS: "take (Suc k) Rl = take k Rl @ [x]"
        unfolding x_def using hk(2) by (simp add: take_Suc_conv_app_nth)
      have xnt: "x \<notin> set (take k Rl)"
      proof -
        have "distinct (take (Suc k) Rl)"
          using dist by (simp add: distinct_take)
        then show ?thesis
          unfolding tkS by simp
      qed
      have frk: "\<forall>y \<in> set (take k Rl). lenf tr t' y = lenf tr t y"
        if "\<forall>i < 991. i \<noteq> nat tr + x \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t.[i])" for t'
      proof (intro ballI)
        fix y
        assume y: "y \<in> set (take k Rl)"
        then have "y \<noteq> x"
          using xnt by auto
        moreover have "nat tr + y < 991"
          using bnd y set_take_subset[of k Rl] by auto
        ultimately show "lenf tr t' y = lenf tr t y"
          unfolding lenf_def using that by simp
      qed
      have xi: "x \<in> set (ids T)" "x \<noteq> rid T"
        using xR sRl by auto
      have xv: "sint (heap_'' t.[nat h]) = int x"
      proof -
        have "x = hv t0 (Suc hm + k)"
          unfolding x_def Rl using hk(2) lRl by (simp add: Rl)
        moreover have "0 \<le> sint (heap_'' t0.[Suc hm + k])"
          using hp hk(2) lRl by simp
        ultimately show ?thesis
          unfolding hk(1) g_erase_heap[OF g] hv_def by simp
      qed
      obtain pa where pa: "(x, pa) \<in> set (edges T)"
        using child_edge[OF xi] by blast
      have dx: "dad tr t0 x = pa"
        using bspec[OF DE pa] by simp
      have dep: "dep T x = Suc (dep T pa)"
        by (rule dep_edge[OF dI pa])
      have pin: "pa \<in> set (rid T # take k Rl)"
      proof -
        have "dad tr t0 (Rl ! k) = rid T \<or> (\<exists>i' < k. Rl ! i' = dad tr t0 (Rl ! k))"
          using DR hk(2) by blast
        then show ?thesis
          using dx hk(2) unfolding x_def[symmetric] by (auto simp: in_set_conv_nth)
      qed
      have pi: "pa \<in> set (ids T)"
        by (rule edges_ids_snd[OF pa])
      have xb: "nat tr + x < 991" and pb: "nat tr + pa < 991"
        using idb xi(1) pi by simp_all
      have lp: "lenf tr t pa = min (dep T pa) mxn"
        using Ilen pin by blast
      have dd': "Dad (trees_'' t.[nat tr + x]) = Dad (trees_'' t0.[nat tr + x])"
      proof -
        have "nat tr + x \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl)"
          using xi(2) xnt by auto
        then show ?thesis
          using Ifr0 xb by blast
      qed
      have ud: "unat (Dad (trees_'' t.[nat tr + x])) = pa"
        using dx unfolding dad_def dd' .
      have trw': "trw = word_of_int tr"
        using trw by (metis word_sint.Rep_inverse)
      have ix: "unat (trw + word_of_int (int x)) = nat tr + x"
        unfolding trw' using uw_small[of "tr + int x"] xb tb by (simp add: nat_add_distrib)
      have ip: "unat (trw + UCAST(16 \<rightarrow> 32 signed) (Dad (trees_'' t.[nat tr + x]))) = nat tr + pa"
      proof -
        have "UCAST(16 \<rightarrow> 32 signed) (Dad (trees_'' t.[nat tr + x])) = word_of_int (int pa)"
        proof -
          have "UCAST(16 \<rightarrow> 32 signed) (Dad (trees_'' t.[nat tr + x])) = of_nat (unat (Dad (trees_'' t.[nat tr + x])))"
            by (simp add: ucast_nat_def)
          then show ?thesis
            using ud by simp
        qed
        then show ?thesis
          unfolding trw' using uw_small[of "tr + int pa"] pb tb by (simp add: nat_add_distrib)
      qed
      have uda: "uint (Dad (trees_'' t.[nat tr + x])) = int pa"
        using ud by (simp add: uint_nat)
      have ul: "uint (Len (trees_'' t.[nat tr + pa])) = int (min (dep T pa) mxn)"
        using lp unfolding lenf_def by (simp add: uint_nat)
      have hw: "heap_'' t.[nat h] = word_of_int (int x)"
        using xv by (metis word_sint.Rep_inverse)
      have ix': "unat (trw + heap_'' t.[nat h]) = nat tr + x"
        unfolding hw by (rule ix)
      have Iov: "ov = int (length (filter (\<lambda>x. mxn < dep T x) (take k Rl)))"
        using ph unfolding ph1_inv_def by (elim conjE) assumption
      have ovb: "0 \<le> ov" "ov \<le> 572"
      proof -
        have "length (filter (\<lambda>x. mxn < dep T x) (take k Rl)) \<le> k"
          using length_filter_le[of _ "take k Rl"] hk(2) by simp
        then show "0 \<le> ov" "ov \<le> 572"
          using Iov hk lRl by simp_all
      qed
      have mxn': "mxl = int mxn"
        unfolding mxn_def using ml by simp
      define bv where "bv = min (dep T x) mxn"
      have bv15: "bv \<le> 15"
        unfolding bv_def mxn_def using ml by simp
      have cA: "mxn \<le> min (dep T pa) mxn \<Longrightarrow> bv = mxn \<and> mxn < dep T x"
        unfolding bv_def using dep by simp
      have cB: "\<not> mxn \<le> min (dep T pa) mxn \<Longrightarrow> min (dep T pa) mxn + 1 = bv \<and> \<not> mxn < dep T x"
        unfolding bv_def using dep by simp
      have mxn15: "mxn \<le> 15"
        unfolding mxn_def using ml by simp
      have Ibc: "\<forall>b < 16. unat (bl_count_'' t.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take k Rl))"
        using ph unfolding ph1_inv_def by (elim conjE) assumption
      have blb: "unat (bl_count_'' t.[b]) < 65535" if "b < 16" for b
      proof -
        have "length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) (take k Rl)) \<le> k"
          using length_filter_le[of _ "take k Rl"] hk(2) by simp
        then show ?thesis
          using Ibc that hk(2) lRl by simp
      qed
      define ts where "ts = trees_''_update (fupdate (nat tr + x) (Len_update (\<lambda>a. SCAST(32 signed \<rightarrow> 16) (word_of_int (int bv))))) t"
      note LF = len_upd_facts[OF xb bv15, of t, folded ts_def]
      have hk1: "nat (h + 1) - Suc hm = Suc k"
        using q(2) unfolding k_def by simp
      have stepI: "I (h + 1, ov') t'" if "ph1_inv tr mxc mxn T Rl t0 (Suc k) ov' t'" "oacc t0 tr mxc base extra stree (take (Suc k) Rl) t'" for ov' t'
        unfolding I_def prod.case hk1 using that q by simp
      have stepT: "ph1_inv tr mxc mxn T Rl t0 (Suc k) ov' t'"
        if "g_erase t' = g_erase t0" "\<forall>i < 991. i \<noteq> nat tr + x \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t.[i])"
          "lenf tr t' x = bv" "\<forall>b < 16. unat (bl_count_'' t'.[b]) = unat (bl_count_'' t.[b]) + (if x \<le> nat mxc \<and> b = bv then 1 else 0)"
          "ov' = ov + (if mxn < dep T x then 1 else 0)" for ov' t'
        by (rule ph1_inv_step[OF ph hk(2) x_def dist bnd bv_def that])
      have tsg: "g_erase ts = g_erase t0"
        using LF(1) g by simp
      have tsl: "lenf tr ts x = bv"
        unfolding lenf_def by (rule LF(3))
      have tsb: "bl_count_'' ts = bl_count_'' t"
        unfolding ts_def by simp
      have nonleaf: "I (h + 1, ov') ts" if "mxc < int x" "ov' = ov + (if mxn < dep T x then 1 else 0)" for ov'
      proof -
        have nx: "\<not> x \<le> nat mxc"
          using that(1) mxc(1) by (auto simp: le_nat_iff)
        show ?thesis
        proof (rule stepI)
          show "ph1_inv tr mxc mxn T Rl t0 (Suc k) ov' ts"
            by (rule stepT[OF tsg LF(2) tsl _ that(2)]) (use nx tsb in simp)
          show "oacc t0 tr mxc base extra stree (take (Suc k) Rl) ts"
            unfolding tkS by (rule oacc_step[OF ac frk[OF LF(2)]]) (use nx in \<open>simp_all add: ts_def\<close>)
        qed
      qed
      have leaf: "gb_leaf tr base extra stree (int x) (int bv) \<bullet> ts \<lbrace>\<lambda>Res v t. I (h + 1, ov') t\<rbrace>"
        if "\<not> mxc < int x" "ov' = ov + (if mxn < dep T x then 1 else 0)" for ov'
      proof -
        have xE: "int x < int En"
          using that(1) mxc by simp
        show ?thesis
          apply (rule runs_to_weaken[OF gb_leaf_full])
          subgoal by simp
          subgoal using bv15 by simp
          subgoal by simp
          subgoal by (rule tb(1))
          subgoal using xb tb by linarith
          subgoal using dd xE by auto
          subgoal using st xE by auto
          subgoal using et etabs_ok_gerase[OF tsg] by simp
          subgoal premises r for r t''
          proof -
            have r1: "r = Result ()" "bl_count_'' t'' = fupdate bv (\<lambda>v. v + 1) (bl_count_'' t)"
                "trees_'' t'' = trees_'' ts" "g_erase t'' = g_erase ts"
              using r tsb by simp_all
            have bc: "\<forall>b < 16. unat (bl_count_'' t''.[b]) = unat (bl_count_'' t.[b]) + (if x \<le> nat mxc \<and> b = bv then 1 else 0)"
            proof (intro allI impI)
              fix b :: nat
              assume b: "b < 16"
              have xm: "x \<le> nat mxc"
                using that(1) by simp
              show "unat (bl_count_'' t''.[b]) = unat (bl_count_'' t.[b]) + (if x \<le> nat mxc \<and> b = bv then 1 else 0)"
              proof (cases "b = bv")
                case True
                have "unat (bl_count_'' t.[b] + 1) = unat (bl_count_'' t.[b]) + unat (1 :: 16 word)"
                  by (rule unat_add_lem[THEN iffD1]) (use blb[OF b] in simp)
                then show ?thesis
                  using True b xm unfolding r1(2) by (simp add: fupdate_index)
              next
                case False
                then show ?thesis
                  using b bv15 unfolding r1(2) by (simp add: fupdate_index)
              qed
            qed
            have fr: "\<forall>i < 991. i \<noteq> nat tr + x \<longrightarrow> Len (trees_'' t''.[i]) = Len (trees_'' t.[i])"
              using LF(2) r1(3) by simp
            have lx: "lenf tr t'' x = bv"
              using tsl r1(3) unfolding lenf_def by simp
            have ra0: "opt_len_'' t'' = opt_len_'' ts + UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' ts.[nat (tr + int x)])) *
                  ulg_scast (word_of_int (int bv) + word_of_int (xbf ts extra base (nat (int x))))"
                "static_len_'' t'' = static_len_'' ts + (if stree = - 1 then 0 else UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' ts.[nat (tr + int x)])) *
                  ulg_scast (ucast (Len (trees_'' ts.[nat (stree + int x)])) + word_of_int (xbf ts extra base (nat (int x)))))"
              using r by blast+
            have xbr: "0 \<le> xbf ts extra base (nat (int x))" "xbf ts extra base (nat (int x)) \<le> 13"
              using xbf_bnd[OF etabs_ok_gerase[OF tsg, THEN iffD2, OF et], of extra base x] dd xE by auto
            have ulb: "0 \<le> uint (Len (trees_'' ts.[nat (stree + int x)]))" "uint (Len (trees_'' ts.[nat (stree + int x)])) \<le> 65535"
              using uint_lt2p[of "Len (trees_'' ts.[nat (stree + int x)])"] by simp_all
            have m1: "UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' ts.[nat (tr + int x)])) *
                  ulg_scast (word_of_int (int bv) + word_of_int (xbf ts extra base (nat (int x)))) =
                word_of_int (uint (Freq (trees_'' ts.[nat (tr + int x)])) * (int bv + xbf ts extra base (nat (int x))))"
              by (rule ulg_mul_scast) (use xbr bv15 in simp_all)
            have m2: "UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' ts.[nat (tr + int x)])) *
                  ulg_scast (ucast (Len (trees_'' ts.[nat (stree + int x)])) + word_of_int (xbf ts extra base (nat (int x)))) =
                word_of_int (uint (Freq (trees_'' ts.[nat (tr + int x)])) * (uint (Len (trees_'' ts.[nat (stree + int x)])) + xbf ts extra base (nat (int x))))"
              by (rule ulg_mul_scast2) (use xbr ulb in linarith)+
            have ra: "opt_len_'' t'' = opt_len_'' ts + word_of_int (uint (Freq (trees_'' ts.[nat (tr + int x)])) *
                  (int bv + xbf ts extra base (nat (int x))))"
                "static_len_'' t'' = static_len_'' ts + word_of_int (if stree = - 1 then 0 else
                  uint (Freq (trees_'' ts.[nat (tr + int x)])) * (uint (Len (trees_'' ts.[nat (stree + int x)])) + xbf ts extra base (nat (int x))))"
              using ra0 unfolding m1 m2 by (simp_all only: if_distrib of_int_0)
            have fq: "uint (Freq (trees_'' ts.[nat (tr + int x)])) = fqf t0 tr x"
            proof -
              have "Freq (trees_'' ts.[nat tr + x]) = Freq (trees_'' t0.[nat tr + x])"
                using arg_cong[OF g_erase_trees[OF tsg xb], of Freq] by simp
              moreover have "nat (tr + int x) = nat tr + x"
                using tb(1) by simp
              ultimately show ?thesis
                unfolding fqf_def by simp
            qed
            have xbq: "xbf ts extra base (nat (int x)) = xbf t0 extra base x"
            proof -
              have "heap_w32 ts = heap_w32 t0"
                using arg_cong[OF tsg, of heap_w32] by (simp add: g_erase_def)
              then show ?thesis
                unfolding xbf_def by simp
            qed
            have slq: "uint (Len (trees_'' ts.[nat (stree + int x)])) = slf t0 stree x" if "stree \<noteq> - 1"
            proof -
              have s0: "0 \<le> stree" "tr + 2 * int En \<le> stree" "stree + int En \<le> 991"
                using st sd that by auto
              have xn: "x < nd"
                using f(2) xi(1) by simp
              have i: "nat (stree + int x) = nat stree + x" "nat stree + x < 991"
                using s0 xE by simp_all
              have ni: "nat stree + x \<noteq> nat tr + x"
                using s0 tb(1) xE by linarith
              have nq: "nat stree + x \<notin> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl)"
              proof
                assume "nat stree + x \<in> (\<lambda>x. nat tr + x) ` set (rid T # take k Rl)"
                then obtain y where y: "y \<in> set (rid T # take k Rl)" "nat stree + x = nat tr + y"
                  by blast
                have "y \<in> set (ids T)"
                  using y(1) sRl rid_in_ids[of T] set_take_subset[of k Rl] by auto
                then have "y < nd"
                  using f(2) by simp
                then show False
                  using y(2) ndb s0 tb(1) by linarith
              qed
              have "Len (trees_'' ts.[nat stree + x]) = Len (trees_'' t.[nat stree + x])"
                using LF(2) i(2) ni by simp
              also have "\<dots> = Len (trees_'' t0.[nat stree + x])"
                using Ifr0 i(2) nq by simp
              finally show ?thesis
                unfolding slf_def i(1) by simp
            qed
            have tso: "opt_len_'' ts = opt_len_'' t" "static_len_'' ts = static_len_'' t"
              unfolding ts_def by simp_all
            have acl: "oacc t0 tr mxc base extra stree (take (Suc k) Rl) t''"
              unfolding tkS
            proof (rule oacc_step[OF ac frk[OF fr]])
              show "opt_len_'' t'' = opt_len_'' t + word_of_int (fqf t0 tr x * (int (lenf tr t'' x) + xbf t0 extra base x)) \<and>
                static_len_'' t'' = static_len_'' t + word_of_int (if stree = - 1 then 0 else fqf t0 tr x * (slf t0 stree x + xbf t0 extra base x))"
                using ra fq xbq slq lx tso by (cases "stree = - 1") simp_all
              show "opt_len_'' t'' = opt_len_'' t \<and> static_len_'' t'' = static_len_'' t" if "\<not> x \<le> nat mxc"
                using that \<open>\<not> mxc < int x\<close> by simp
            qed
            show ?thesis
              unfolding r1(1) using stepI[OF stepT[OF _ fr lx bc that(2)] acl] r1(4) tsg by simp
          qed
          done
      qed
      have eA: "(word_of_int mxl :: 32 signed word) = word_of_int (int bv)" if "mxl \<le> int (min (dep T pa) mxn)"
        using that cA mxn' by simp
      have eB: "UCAST(16 \<rightarrow> 32 signed) (Len (trees_'' t.[nat tr + pa])) + 1 = word_of_int (int bv)"
        if "\<not> mxl \<le> int (min (dep T pa) mxn)"
      proof -
        have "UCAST(16 \<rightarrow> 32 signed) (Len (trees_'' t.[nat tr + pa])) = of_nat (unat (Len (trees_'' t.[nat tr + pa])))"
          by (simp add: ucast_nat_def)
        moreover have "bv = Suc (dep T pa)" "unat (Len (trees_'' t.[nat tr + pa])) = dep T pa"
          using lp cB that mxn' unfolding lenf_def by simp_all
        ultimately show ?thesis
          by simp
      qed
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        unfolding ix' xv ip uda ul
                     using q(1,2) pb xb tb ovb ml mxn15 apply (simp_all add: INT_MAX_def LONG_MAX_def)
        subgoal premises g
        proof -
          have e: "mxl = int bv"
            using cA g(1) mxn' by simp
          show ?thesis
            unfolding e by (rule leaf[OF g(2), of "ov + 1", unfolded ts_def]) (use cA g(1) mxn' in simp)
        qed
        subgoal premises g
        proof -
          have e: "mxl = int bv"
            using cA g(1) mxn' by simp
          show ?thesis
            unfolding e by (rule nonleaf[OF g(2), of "ov + 1", unfolded ts_def]) (use cA g(1) mxn' in simp)
        qed
        subgoal premises g
        proof -
          have e: "int (min (dep T pa) mxn) + 1 = int bv"
            using cB g(1) mxn' by simp
          show ?thesis
            unfolding e eB[OF g(1)] by (rule leaf[OF g(2), of ov, unfolded ts_def]) (use cB g(1) mxn' in simp)
        qed
        subgoal premises g
        proof -
          show ?thesis
            unfolding eB[OF g(1)] by (rule nonleaf[OF g(2), of ov, unfolded ts_def]) (use cB g(1) mxn' in simp)
        qed
        done
    qed
    done
qed

lemma mul_small:
  fixes a f :: int
  assumes "\<bar>a\<bar> \<le> 15" "0 \<le> f" "f < 65536"
  shows "- 2147483648 \<le> a * f" "a * f \<le> 2147483647"
proof -
  have "\<bar>a * f\<bar> \<le> 15 * 65536"
    unfolding abs_mult using assms by (intro mult_mono) simp_all
  then show "- 2147483648 \<le> a * f" "a * f \<le> 2147483647"
    by linarith+
qed

lemma p3i_loop:
  fixes t3 t :: lifted_globals and tr mxc h0 :: int
  assumes tb: "0 \<le> tr" and bnd: "\<forall>y \<in> set Rl. nat tr + y < 991"
    and Rl: "Rl = map (hv t3) [Suc hm..<573]" and hm: "hm < 573"
    and hp: "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t3.[i])"
    and dRl: "distinct Rl" and mxc: "0 \<le> mxc"
    and cnt: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = (\<Sum>b \<in> {0<..mx}. c b)"
    and bits: "1 \<le> bits" "bits \<le> mx" "mx \<le> 15"
    and inv: "inv3 tr mxc mx Rl hm c t3 bits (c bits) h0 t" and l15: "\<forall>x \<in> set Rl. lenf tr t3 x \<le> 15"
    and cb: "c bits < 65536"
  shows "gb_p3i tr mxc (int bits) h0 (int (c bits)) \<bullet> t
    \<lbrace>\<lambda>r t'. \<exists>h'. r = Result (h', 0) \<and> inv3 tr mxc mx Rl hm c t3 bits 0 h' t'\<rbrace>"
proof -
  have lR: "length Rl = 572 - hm"
    using Rl by (simp)
  define I where "I = (\<lambda>(h :: int, n :: int) (t :: lifted_globals). 0 \<le> n \<and> inv3 tr mxc mx Rl hm c t3 bits (nat n) h t)"
  show ?thesis
    unfolding gb_p3i_def
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((h :: int, n :: int), t :: lifted_globals). nat h)"])
    subgoal by (simp)
    subgoal unfolding I_def using inv by (simp)
    subgoal premises p for v t
    proof -
      obtain h n where v: "v = (h, n)"
        by (cases v)
      have "n = 0"
        using p(1) unfolding v by (simp)
      then show ?thesis
        using p(2) unfolding v I_def by (simp)
    qed
    subgoal premises p for v t
    proof -
      obtain h n where v: "v = (h, n)"
        by (cases v)
      have n1: "1 \<le> nat n" "0 \<le> n"
        using p unfolding v I_def by (simp_all add: Suc_le_eq)
      have iv: "inv3 tr mxc mx Rl hm c t3 bits (nat n) h t"
        using p(2) unfolding v I_def by (simp)
      have hgt: "int (Suc hm) < h"
        by (rule inv3_more[OF iv n1(1) bits(2) cnt bits(1) lR])
      have g: "g_erase t = g_erase t3"
        using iv unfolding inv3_def by (elim conjE) assumption
      have b3: "bl_count_'' t = bl_count_'' t3"
        using iv unfolding inv3_def by (elim conjE) assumption
      have h573: "h \<le> 573"
        using iv unfolding inv3_def by (elim conjE) assumption
      define j where "j = nat h - Suc hm"
      have j0: "0 < j" "j \<le> length Rl"
      proof -
        have "Suc hm < nat h" "nat h \<le> 573"
          using hgt h573 by (simp_all add: zless_nat_eq_int_zless)
        then show "0 < j" "j \<le> length Rl"
          unfolding j_def lR by (arith+)
      qed
      define m where "m = Rl ! (j - 1)"
      have mR: "m \<in> set Rl"
        unfolding m_def using j0 by (simp)
      have mb: "nat tr + m < 991"
        using bnd mR by (simp)
      have hv: "sint (heap_'' t.[nat (h - 1)]) = int m"
      proof -
        have e: "nat (h - 1) = Suc hm + (j - 1)"
          using hgt j0 unfolding j_def by (simp)
        have "m = hv t3 (Suc hm + (j - 1))"
          unfolding m_def Rl using j0 lR by (simp add: Rl)
        moreover have "0 \<le> sint (heap_'' t3.[Suc hm + (j - 1)])"
          using hp j0 lR by (simp)
        ultimately show ?thesis
          unfolding e g_erase_heap[OF g] hv_def by (simp)
      qed
      have ixm: "unat (word_of_int tr + word_of_int (int m) :: 32 signed word) = nat tr + m"
      proof -
        have "(word_of_int tr + word_of_int (int m) :: 32 signed word) = word_of_int (tr + int m)"
          by (simp)
        then show ?thesis
          using uw_small[of "tr + int m"] mb tb by (simp add: nat_add_distrib)
      qed
      have mj: "m = Rl ! (nat h - Suc hm - 1)"
        unfolding m_def j_def ..
      have step: "I (h - 1, n') t'" if "g_erase t' = g_erase t" "bl_count_'' t' = bl_count_'' t"
          "\<forall>i < 991. i \<noteq> nat tr + m \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' t.[i])"
          "m \<le> nat mxc \<Longrightarrow> lenf tr t' m = bits" "\<not> m \<le> nat mxc \<Longrightarrow> t' = t"
          "n' = (if m \<le> nat mxc then n - 1 else n)"
          "m \<le> nat mxc \<Longrightarrow> opt_len_'' t' = opt_len_'' t + word_of_int (fqf t3 tr m * (int (lenf tr t' m) - int (lenf tr t m))) \<and>
            static_len_'' t' = static_len_'' t" for t' n'
      proof -
        have "inv3 tr mxc mx Rl hm c t3 bits (if m \<le> nat mxc then nat n - 1 else nat n) (h - 1) t'"
          by (rule inv3_step[OF iv hgt dRl lR bnd mj that(1,2,3) _ that(5) refl bits(2) that(7)]) (use that(4) n1 in simp)
        then show ?thesis
          unfolding I_def that(6) using n1 by (cases "m \<le> nat mxc") (simp_all add: nat_diff_distrib)
      qed
      have hw: "heap_'' t.[nat (h - 1)] = word_of_int (int m)"
        using hv by (metis word_sint.Rep_inverse)
      have ixh: "unat (word_of_int tr + heap_'' t.[nat (h - 1)]) = nat tr + m"
        unfolding hw by (rule ixm)
      have mnq: "nat tr + m \<notin> (\<lambda>x. nat tr + x) ` set (filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl))"
      proof -
        have "drop (j - 1) Rl = m # drop j Rl"
          using j0 unfolding m_def by (metis Cons_nth_drop_Suc Suc_diff_1 diff_less less_le_trans zero_less_one)
        then have "m \<notin> set (drop j Rl)"
          using dRl by (metis distinct.simps(2) distinct_drop)
        then show ?thesis
          unfolding j_def[symmetric] by (auto)
      qed
      have Ifr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl)) \<longrightarrow>
          Len (trees_'' t.[i]) = Len (trees_'' t3.[i])"
        using iv unfolding inv3_def by (elim conjE) assumption
      have lm3: "Len (trees_'' t.[nat tr + m]) = Len (trees_'' t3.[nat tr + m])"
        using Ifr mb mnq by (simp)
      have l15m: "unat (Len (trees_'' t.[nat tr + m])) \<le> 15"
        using l15 mR lm3 unfolding lenf_def by (simp)
      have cnd: "(UCAST(16 \<rightarrow> 32) (Len (trees_'' t.[nat tr + m])) \<noteq> word_of_nat bits) =
          (unat (Len (trees_'' t.[nat tr + m])) \<noteq> bits)"
      proof -
        have e: "UCAST(16 \<rightarrow> 32) (Len (trees_'' t.[nat tr + m])) = word_of_nat (unat (Len (trees_'' t.[nat tr + m])))"
          by (simp add: ucast_nat_def)
        have inj: "(word_of_nat a :: 32 word) = word_of_nat b \<longleftrightarrow> a = b" if "a \<le> 15" "b \<le> 15" for a b
        proof
          assume "(word_of_nat a :: 32 word) = word_of_nat b"
          then have "unat (word_of_nat a :: 32 word) = unat (word_of_nat b :: 32 word)"
            by (simp)
          moreover have "a < 4294967296" "b < 4294967296"
            using that by (simp_all)
          ultimately show "a = b"
            by (simp add: unat_of_nat)
        qed simp
        have w: "(word_of_nat (unat (Len (trees_'' t.[nat tr + m]))) :: 32 word) = word_of_nat bits \<longleftrightarrow>
            unat (Len (trees_'' t.[nat tr + m])) = bits"
          by (rule inj) (use l15m bits in simp_all)
        show ?thesis
          unfolding e by (simp only: w)
      qed
      have ul: "0 \<le> uint (Len (trees_'' t.[nat tr + m]))" "uint (Len (trees_'' t.[nat tr + m])) \<le> 15"
      proof -
        have "uint (Len (trees_'' t.[nat tr + m])) = int (unat (Len (trees_'' t.[nat tr + m])))"
          by (rule uint_nat)
        then show "0 \<le> uint (Len (trees_'' t.[nat tr + m]))" "uint (Len (trees_'' t.[nat tr + m])) \<le> 15"
          using l15m by linarith+
      qed
      have uf: "0 \<le> uint (Freq (trees_'' t.[nat tr + m]))" "uint (Freq (trees_'' t.[nat tr + m])) < 65536"
        using uint_lt2p[of "Freq (trees_'' t.[nat tr + m])"] by (simp_all)
      have ab: "\<bar>int bits - uint (Len (trees_'' t.[nat tr + m]))\<bar> \<le> 15"
        using ul bits by (linarith)
      note ms = mul_small[OF ab uf]
      have nb: "n \<le> 65536" "int bits - uint (Len (trees_'' t.[nat tr + m])) \<le> 15"
      proof -
        have "nat n \<le> c bits"
          using iv unfolding inv3_def by (elim conjE) assumption
        then show "n \<le> 65536"
          using cb by linarith
        show "int bits - uint (Len (trees_'' t.[nat tr + m])) \<le> 15"
          using ul(1) bits by linarith
      qed
      have nl: "\<not> m \<le> nat mxc" if "mxc < int m"
        using that mxc by (auto simp: le_nat_iff)
      have yl: "m \<le> nat mxc" if "\<not> mxc < int m"
        using that mxc by (auto simp: le_nat_iff)
      note LF = len_upd_facts[OF mb bits(3)[THEN le_trans[OF bits(2)]], unfolded of_int_of_nat_eq]
      have opd: "(ulg_scast (word_of_int (int bits)) - UCAST(16 \<rightarrow> addr_bitsize) (Len (trees_'' t.[nat tr + m]))) *
          UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' t.[nat tr + m])) = word_of_int (fqf t3 tr m * (int bits - int (lenf tr t m)))"
      proof -
        have wb: "ulg_scast (word_of_int (int bits)) = (word_of_int (int bits) :: ulg)"
          by (rule ulg_scast_wi) (use bits in simp_all)
        have fqm: "uint (Freq (trees_'' t.[nat tr + m])) = fqf t3 tr m"
          using arg_cong[OF g_erase_trees[OF g mb], of Freq] unfolding fqf_def by simp
        have ulm: "uint (Len (trees_'' t.[nat tr + m])) = int (lenf tr t m)"
          unfolding lenf_def by (rule uint_nat)
        show ?thesis
          apply (subst wb)
          unfolding ucast_eq fqm[symmetric] ulm[symmetric] by (simp add: algebra_simps)
      qed
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
        unfolding hv ixh cnd
                           using hgt h573 n1 mb tb ms ul bits nb apply (simp_all add: INT_MAX_def LONG_MAX_def)
        subgoal premises g
          by (rule step[of t n]) (use nl[OF g(1)] in simp_all)
        subgoal premises g
          by (rule step) (use LF yl[OF g(1)] opd in \<open>simp_all add: lenf_def\<close>)
        subgoal premises g
        proof -
          have lb: "lenf tr t m = bits"
            using g(2) cnd unfolding lenf_def by blast
          show ?thesis
            by (rule step[of t "n - 1"]) (use lb yl[OF g(1)] in simp_all)
        qed
        done
    qed
    done
qed

lemma inv3_down:
  assumes inv: "inv3 tr mxc mx Rl hm c t3 b 0 h t" and b: "1 \<le> b" "b \<le> mx"
  shows "inv3 tr mxc mx Rl hm c t3 (b - 1) (c (b - 1)) h t"
proof -
  define LQ where "LQ = filter (\<lambda>x. x \<le> nat mxc) (drop (nat h - Suc hm) Rl)"
  note I = inv[unfolded inv3_def, folded LQ_def]
  have Ilen: "\<forall>x \<in> set LQ. b \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
    using I by (elim conjE) assumption
  have Icnt: "\<forall>b'. b \<le> b' \<and> b' \<le> mx \<longrightarrow> length (filter (\<lambda>x. lenf tr t x = b') LQ) = (if b' = b then c b - 0 else c b')"
    using I by (elim conjE) assumption
  have Ilq: "length LQ = (\<Sum>b' \<in> {b<..mx}. c b') + (c b - 0)"
    using I by (elim conjE) assumption
  have A1: "\<forall>x \<in> set LQ. b - 1 \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
    using Ilen by auto
  have A2: "\<forall>b'. b - 1 \<le> b' \<and> b' \<le> mx \<longrightarrow> length (filter (\<lambda>x. lenf tr t x = b') LQ) =
      (if b' = b - 1 then c (b - 1) - c (b - 1) else c b')"
  proof (intro allI impI)
    fix b'
    assume b': "b - 1 \<le> b' \<and> b' \<le> mx"
    show "length (filter (\<lambda>x. lenf tr t x = b') LQ) = (if b' = b - 1 then c (b - 1) - c (b - 1) else c b')"
    proof (cases "b' = b - 1")
      case True
      have "filter (\<lambda>x. lenf tr t x = b') LQ = []"
        using Ilen True b by (auto simp: filter_empty_conv)
      then show ?thesis
        using True by simp
    next
      case False
      then have "b \<le> b'"
        using b' b(1) by linarith
      then show ?thesis
        using Icnt b' False by auto
    qed
  qed
  have A3: "length LQ = (\<Sum>b' \<in> {b - 1<..mx}. c b') + (c (b - 1) - c (b - 1))"
  proof -
    have "{b - 1<..mx} = insert b {b<..mx}"
      using b by auto
    then show ?thesis
      using Ilq by simp
  qed
  show ?thesis
    unfolding inv3_def LQ_def[symmetric] using A1 A2 A3 I by simp
qed

lemma p3_loop:
  fixes t3 :: lifted_globals and tr mxc :: int
  assumes tb: "0 \<le> tr" and bnd: "\<forall>y \<in> set Rl. nat tr + y < 991"
    and Rl: "Rl = map (hv t3) [Suc hm..<573]" and hm: "hm < 573"
    and hp: "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t3.[i])"
    and dRl: "distinct Rl" and mxc: "0 \<le> mxc"
    and c: "c = cA (bl_count_'' t3)"
    and cnt: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = (\<Sum>b \<in> {0<..mx}. c b)"
    and mx: "1 \<le> mx" "mx \<le> 15" and l15: "\<forall>x \<in> set Rl. lenf tr t3 x \<le> 15" and c0: "c 0 = 0"
  shows "gb_p3 tr mxc (int mx) 573 \<bullet> t3 \<lbrace>\<lambda>r t'. \<exists>h'. r = Result (0, h') \<and> inv3 tr mxc mx Rl hm c t3 0 0 h' t'\<rbrace>"
proof -
  have lR: "length Rl = 572 - hm"
    using Rl by simp
  have cb: "c b < 65536" for b
    unfolding c cA_def using unat_lt2p[of "bl_count_'' t3.[b]"] by simp
  define J where "J = (\<lambda>(bits :: int, h :: int) (t :: lifted_globals). 0 \<le> bits \<and> bits \<le> int mx \<and>
    inv3 tr mxc mx Rl hm c t3 (nat bits) (c (nat bits)) h t)"
  have j0: "J (int mx, 573) t3"
  proof -
    have d: "drop (572 - hm) Rl = []"
      using lR by simp
    show ?thesis
      unfolding J_def inv3_def using hm d by simp
  qed
  show ?thesis
    unfolding gb_p3_split
    apply (rule runs_to_whileLoop_res'[where I = J and R = "measure (\<lambda>((bits :: int, h :: int), t :: lifted_globals). nat bits)"])
    subgoal by simp
    subgoal by (rule j0)
    subgoal premises p for v t
    proof -
      obtain bits h where v: "v = (bits, h)"
        by (cases v)
      have "bits = 0"
        using p(1) unfolding v by simp
      then show ?thesis
        using p(2) c0 unfolding v J_def by simp
    qed
    subgoal premises p for v t
    proof -
      obtain bits h where v: "v = (bits, h)"
        by (cases v)
      have q: "1 \<le> bits" "bits \<le> int mx"
        using p unfolding v J_def by auto
      have iv: "inv3 tr mxc mx Rl hm c t3 (nat bits) (c (nat bits)) h t"
        using p(2) unfolding v J_def by simp
      have b3: "bl_count_'' t = bl_count_'' t3"
        using iv unfolding inv3_def by (elim conjE) assumption
      have nb: "uint (bl_count_'' t.[nat bits]) = int (c (nat bits))"
        unfolding b3 c cA_def by (rule uint_nat)
      have bi: "bits = int (nat bits)"
        using q by simp
      have nb1: "1 \<le> nat bits" "nat bits \<le> mx"
        using q by simp_all
      show ?thesis
        unfolding v prod.case
        apply runs_to_vcg
          using q mx apply simp
         using q apply simp
        unfolding nb
        apply (subst bi)
        apply (rule runs_to_weaken[OF p3i_loop[OF tb bnd Rl hm hp dRl mxc cnt nb1 mx(2) iv l15 cb]])
        apply clarsimp
        subgoal premises r for t' h'
        proof -
          have "nat (bits - 1) = nat bits - 1"
            using q by simp
          then show ?thesis
            using inv3_down[OF r nb1] q unfolding J_def by simp
        qed
        done
    qed
    done
qed

lemma rep_state_step:
  fixes A :: "16 word[16]"
  assumes R: "rep_inv mx n (cA A) ov" and ov: "0 < ov" and hz: "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0"
    and nb: "n \<le> 286" and mx: "1 \<le> mx" "mx \<le> 15" and b: "1 \<le> b" "b < mx" "cA A b \<noteq> 0"
  defines "A' \<equiv> fupdate mx (\<lambda>v. v - 1) (fupdate (Suc b) (\<lambda>v. v + 2) (fupdate b (\<lambda>v. v - 1) A))"
  shows "rep_inv mx n (cA A') (ov - 2)" "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A' b = 0" "2 \<le> ov"
    "\<forall>b' < 16. cA A b' \<le> 300"
proof -
  show small: "\<forall>b' < 16. cA A b' \<le> 300"
  proof (intro allI impI)
    fix b' :: nat
    assume b': "b' < 16"
    show "cA A b' \<le> 300"
    proof (cases "b' \<le> mx")
      case True
      have "cA A b' \<le> csum mx (cA A)"
        unfolding csum_def using True by (intro member_le_sum) simp_all
      then show ?thesis
        using R nb unfolding rep_inv_def by simp
    next
      case False
      then show ?thesis
        using hz b' by simp
    qed
  qed
  have "ov \<le> 2 * cA A mx"
    using R unfolding rep_inv_def by (elim conjE) assumption
  then have cm: "1 \<le> cA A mx"
    using ov by linarith
  have ra: "\<forall>b' < 16. cA A' b' = rep_step mx b (cA A) b'"
    unfolding A'_def by (rule rep_arr[OF b(1,2) mx(2) b(3) small]) (use cm in simp)
  have ri: "rep_inv mx n (rep_step mx b (cA A)) (ov - 2)"
    by (rule rep_step_inv[OF R ov b])
  show "rep_inv mx n (cA A') (ov - 2)"
    using rep_inv_cong[OF ri] ra mx(2) by simp
  show "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A' b = 0"
    using ra hz b unfolding rep_step_def by simp
  have "even ov"
    using R unfolding rep_inv_def by (elim conjE) assumption
  then have "ov \<noteq> 1"
    by auto
  then show "2 \<le> ov"
    using ov by linarith
qed

lemma gb_fix_correct:
  fixes t2 :: lifted_globals and tr mxc mxl ov :: int
  assumes tb: "0 \<le> tr" and bnd: "\<forall>y \<in> set Rl. nat tr + y < 991"
    and Rl: "Rl = map (hv t2) [Suc hm..<573]" and hm: "hm < 573"
    and hp: "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t2.[i])"
    and dRl: "distinct Rl" and mxc: "0 \<le> mxc" and ml: "1 \<le> mxl" "mxl \<le> 15"
    and R: "rep_inv (nat mxl) n (cA (bl_count_'' t2)) (nat ov)" and ov: "0 < ov"
    and hz: "\<forall>b. nat mxl < b \<and> b < 16 \<longrightarrow> cA (bl_count_'' t2) b = 0" and nb: "n \<le> 286"
    and cnt: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = n" and l15: "\<forall>x \<in> set Rl. lenf tr t2 x \<le> 15"
  shows "gb_fix tr mxc mxl ov 573 \<bullet> t2 \<lbrace>\<lambda>r t'. r = Result () \<and> (\<exists>A h'. rep_inv (nat mxl) n (cA A) 0 \<and>
    (\<forall>b. nat mxl < b \<and> b < 16 \<longrightarrow> cA A b = 0) \<and>
    inv3 tr mxc (nat mxl) Rl hm (cA A) (bl_count_''_update (\<lambda>_. A) t2) 0 0 h' t')\<rbrace>"
proof -
  define mx where "mx = nat mxl"
  have mx: "1 \<le> mx" "mx \<le> 15" "mxl = int mx"
    unfolding mx_def using ml by simp_all
  define A where "A = bl_count_'' t2"
  have R': "rep_inv mx n (cA A) (nat ov)" and hz': "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0"
    using R hz unfolding mx_def A_def by simp_all
  have ov0: "0 < nat ov"
    using ov by simp
  obtain b where b: "1 \<le> b" "b < mx" "cA A b \<noteq> 0"
    using rep_exists[OF R' ov0 mx(1)] by blast
  have ex: "\<exists>b. 1 \<le> b \<and> b \<le> mxl - 1 \<and> bl_count_'' t2.[nat b] \<noteq> 0"
    using b mx unfolding A_def cA_def by (intro exI[of _ "int b"]) auto
  show ?thesis
    unfolding gb_fix_def gb_find_def[symmetric] gb_rep_def[symmetric] gb_p3_def[symmetric]
    apply runs_to_vcg
    subgoal using mx by (simp add: INT_MAX_def LONG_MAX_def)
    subgoal using mx by (simp add: INT_MAX_def LONG_MAX_def)
    subgoal using mx by (simp add: INT_MAX_def LONG_MAX_def)
    subgoal using mx by (simp add: INT_MAX_def LONG_MAX_def)
    apply (rule runs_to_weaken[OF gb_find_correct[OF _ _ ex]])
      using mx apply simp
     using mx apply simp
    apply clarsimp
    subgoal premises g for v
    proof -
      define bn where "bn = nat v"
      have bn: "v = int bn" "1 \<le> bn" "bn < mx"
        using g(1,2) mx unfolding bn_def by simp_all
      have cb: "cA A bn \<noteq> 0"
        using g(3) unfolding A_def cA_def bn_def by (simp add: unat_gt_0)
      have ix': "unat (word_of_nat bn + 1 :: 32 signed word) = Suc bn"
      proof -
        have "(word_of_nat bn + 1 :: 32 signed word) = word_of_int (int bn + 1)"
          by simp
        then show ?thesis
          using uw_small[of "int bn + 1"] bn mx by (simp add: nat_add_distrib)
      qed
      define A' where "A' = fupdate mx (\<lambda>v. v - 1) (fupdate (Suc bn) (\<lambda>v. v + 2) (fupdate bn (\<lambda>v. v - 1) A))"
      note RS = rep_state_step[OF R' ov0 hz' nb mx(1,2) bn(2,3) cb, folded A'_def]
      have st: "bl_count_''_update (fupdate mx (\<lambda>v. v - 1) \<circ> (fupdate (Suc bn) (\<lambda>v. v + 2) \<circ> fupdate bn (\<lambda>v. v - 1))) t2 =
          bl_count_''_update (\<lambda>_. A') t2"
        unfolding A'_def A_def by simp
      define t2' where "t2' = bl_count_''_update (\<lambda>_. A') t2"
      have u0: "0 \<le> uint w" "uint w < 65536" for w :: "16 word"
        using uint_lt2p[of w] by simp_all
      have ub: "uint w \<le> 2147483645" "uint w \<le> 2147483648" "- 2147483648 < uint w" for w :: "16 word"
        using u0[of w] by linarith+
      have ovb: "ov \<le> 600"
      proof -
        have "nat ov \<le> 2 * cA A mx"
          using R' unfolding rep_inv_def by (elim conjE) assumption
        moreover have "cA A mx \<le> 300"
          using RS(4) mx(2) by simp
        ultimately have "nat ov \<le> 600"
          by linarith
        then show ?thesis
          by simp
      qed
      have R2: "rep_inv (nat mxl) n (cA (bl_count_'' t2')) (nat (ov - 2))"
      proof -
        have "nat (ov - 2) = nat ov - 2"
          by simp
        then show ?thesis
          using RS(1) unfolding t2'_def mx_def[symmetric] by simp
      qed
      have hz2: "\<forall>b. nat mxl < b \<and> b < 16 \<longrightarrow> cA (bl_count_'' t2') b = 0"
        using RS(2) unfolding t2'_def mx_def[symmetric] by simp
      have ov2: "0 \<le> ov - 2"
        using RS(3) by simp
      show ?thesis
        unfolding bn(1)
        apply runs_to_vcg
                  using bn mx apply (simp_all add: INT_MAX_def LONG_MAX_def ix' ub)
        unfolding ix' st t2'_def[symmetric]
          using ovb ov apply simp_all
        apply (rule runs_to_weaken[OF gb_rep_correct[OF ml R2 ov2 hz2 nb, unfolded mx(3) nat_int]])
        subgoal premises q for r t3
        proof -
          obtain A2 where A2: "r = Result 0" "t3 = bl_count_''_update (\<lambda>_. A2) t2'" "rep_inv mx n (cA A2) 0"
              "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A2 b = 0"
            using q by blast
          define t3' where "t3' = bl_count_''_update (\<lambda>_. A2) t2"
          have t3e: "t3 = t3'"
            unfolding A2(2) t2'_def t3'_def by simp
          have hvt: "hv t3' = hv t2"
            by (rule ext) (simp add: hv_def t3'_def)
          have Rl3: "Rl = map (hv t3') [Suc hm..<573]"
            unfolding hvt by (rule Rl)
          have hp3: "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t3'.[i])"
            using hp unfolding t3'_def by simp
          have c3: "cA A2 = cA (bl_count_'' t3')"
            unfolding t3'_def by simp
          have c0: "cA A2 0 = 0"
            using A2(3) unfolding rep_inv_def by (elim conjE) assumption
          have cnt3: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = (\<Sum>b \<in> {0<..mx}. cA A2 b)"
          proof -
            have "csum mx (cA A2) = n"
              using A2(3) unfolding rep_inv_def by (elim conjE) assumption
            moreover have "{..mx} = insert 0 {0<..mx}"
              by auto
            ultimately show ?thesis
              using cnt c0 unfolding csum_def by simp
          qed
          have l153: "\<forall>x \<in> set Rl. lenf tr t3' x \<le> 15"
            using l15 unfolding t3'_def lenf_def by simp
          show ?thesis
            unfolding A2(1) t3e
            apply simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF p3_loop[OF tb bnd Rl3 hm hp3 dRl mxc c3 cnt3 mx(1,2) l153 c0]])
            using A2(3,4) unfolding t3'_def by auto
        qed
        done
    qed
    done
qed

lemma g_erase_len:
  fixes y :: lifted_globals
  assumes i: "i < 991"
  shows "g_erase (trees_''_update (fupdate i (Len_update f)) y) = g_erase y"
proof -
  have "Len_update (\<lambda>_. 0) ((fupdate i (Len_update f) (trees_'' y)).[j]) = Len_update (\<lambda>_. 0) (trees_'' y.[j])" if "j < 991" for j
    using i that by (simp add: fupdate_index)
  then have "(ARRAY j. Len_update (\<lambda>_. 0) ((fupdate i (Len_update f) (trees_'' y)).[j]) :: ct_data_C[991]) =
      (ARRAY j. Len_update (\<lambda>_. 0) (trees_'' y.[j]))"
    by (simp add: cart_eq)
  then show ?thesis
    unfolding g_erase_def by simp
qed

definition gb_post :: "int \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> htree \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "gb_post tr mx S T u t \<longleftrightarrow> g_erase t = g_erase u \<and>
     (\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' u.[i])) \<and>
     (\<forall>x \<in> S. 1 \<le> lenf tr t x \<and> lenf tr t x \<le> mx) \<and>
     (\<forall>b < 16. unat (bl_count_'' t.[b]) = card {x \<in> S. lenf tr t x = b}) \<and>
     ksum mx (\<lambda>b. card {x \<in> S. lenf tr t x = b}) = 2 ^ (mx + 1)"

lemma inv3_final:
  assumes inv: "inv3 tr mxc mx Rl hm (cA A) t3 0 0 h t" and R: "rep_inv mx n (cA A) 0"
    and hz: "\<forall>b. mx < b \<and> b < 16 \<longrightarrow> cA A b = 0"
    and dRl: "distinct Rl" and SRl: "{x \<in> set Rl. x \<le> nat mxc} = S"
    and cnt: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = n" and fin: "finite S"
  shows "\<forall>x \<in> S. 1 \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
    "\<forall>b < 16. cA A b = card {x \<in> S. lenf tr t x = b}"
    "ksum mx (\<lambda>b. card {x \<in> S. lenf tr t x = b}) = 2 ^ (mx + 1)"
    "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` S \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t3.[i])"
proof -
  define j where "j = nat h - Suc hm"
  define lf where "lf = (\<lambda>x :: nat. x \<le> nat mxc)"
  define LQ where "LQ = filter lf (drop j Rl)"
  note I = inv[unfolded inv3_def, folded j_def lf_def, folded LQ_def]
  have Ilen: "\<forall>x \<in> set LQ. 0 \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
    using I by (elim conjE) assumption
  have Icnt: "\<forall>b. 0 \<le> b \<and> b \<le> mx \<longrightarrow> length (filter (\<lambda>x. lenf tr t x = b) LQ) = (if b = 0 then cA A 0 - 0 else cA A b)"
    using I by (elim conjE) assumption
  have Ilq: "length LQ = (\<Sum>b \<in> {0<..mx}. cA A b) + (cA A 0 - 0)"
    using I by (elim conjE) assumption
  have Ifr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set LQ \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t3.[i])"
    using I by (elim conjE) assumption
  have c0: "cA A 0 = 0" and cs: "csum mx (cA A) = n" and ks: "ksum mx (cA A) = 2 ^ (mx + 1)"
    using R unfolding rep_inv_def by simp_all
  have s0: "(\<Sum>b \<in> {0<..mx}. cA A b) = n"
  proof -
    have "{..mx} = insert 0 {0<..mx}"
      by auto
    then show ?thesis
      using cs c0 unfolding csum_def by simp
  qed
  have lq: "length LQ = n"
    using Ilq s0 c0 by simp
  have sp: "filter lf Rl = filter lf (take j Rl) @ LQ"
    unfolding LQ_def by (metis append_take_drop_id filter_append)
  have LQe: "LQ = filter lf Rl"
  proof -
    have "length (filter lf Rl) = n"
      using cnt unfolding lf_def .
    then have "filter lf (take j Rl) = []"
      using sp lq by simp
    then show ?thesis
      using sp by simp
  qed
  have dL: "distinct LQ"
    unfolding LQe using dRl by simp
  have sL: "set LQ = S"
    unfolding LQe using SRl unfolding lf_def by auto
  have cntb: "card {x \<in> S. lenf tr t x = b} = length (filter (\<lambda>x. lenf tr t x = b) LQ)" for b
    using length_filter_distinct[OF dL] sL by simp
  have cb: "card {x \<in> S. lenf tr t x = b} = cA A b" if "b \<le> mx" for b
    using cntb Icnt that c0 by (cases "b = 0") simp_all
  have l0: "card {x \<in> S. lenf tr t x = 0} = 0"
    using cb[of 0] c0 by simp
  show "\<forall>x \<in> S. 1 \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
  proof
    fix x
    assume x: "x \<in> S"
    have "lenf tr t x \<noteq> 0"
    proof
      assume "lenf tr t x = 0"
      then have "x \<in> {x \<in> S. lenf tr t x = 0}"
        using x by simp
      then show False
        using l0 fin by (auto simp: card_eq_0_iff)
    qed
    then show "1 \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
      using Ilen x sL by auto
  qed
  show "\<forall>b < 16. cA A b = card {x \<in> S. lenf tr t x = b}"
  proof (intro allI impI)
    fix b :: nat
    assume b: "b < 16"
    show "cA A b = card {x \<in> S. lenf tr t x = b}"
    proof (cases "b \<le> mx")
      case True
      then show ?thesis
        using cb by simp
    next
      case False
      have e: "{x \<in> S. lenf tr t x = b} = {}"
        using Ilen sL False by auto
      show ?thesis
        unfolding e using hz b False by simp
    qed
  qed
  have "ksum mx (\<lambda>b. card {x \<in> S. lenf tr t x = b}) = ksum mx (cA A)"
    unfolding ksum_def by (rule sum.cong) (simp_all add: cb)
  then show "ksum mx (\<lambda>b. card {x \<in> S. lenf tr t x = b}) = 2 ^ (mx + 1)"
    using ks by simp
  show "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` S \<longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' t3.[i])"
    using Ifr sL by simp
qed

definition gbl_post :: "lifted_globals \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "gbl_post s d mxc u t \<longleftrightarrow> (let tr = sint (dyn_tree_C (descs_'' s.[nat d])); E = sint (elems_C (descs_'' s.[nat d]));
     mx = nat (sint (max_length_C (descs_'' s.[nat d]))) in
     \<exists>S nd T. aforest (nat E) S nd [T] (map (hv u) [Suc (nat (sint (heap_max_'' u)))..<573]) (dad tr u) \<and>
       nat mxc \<in> S \<and> (\<forall>x \<in> S. x \<le> nat mxc) \<and>
       (\<forall>k < nat E. Freq (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<in> S) \<and>
       (\<forall>k < nat E. k \<notin> S \<longrightarrow> Len (trees_'' u.[nat tr + k]) = 0) \<and>
       gb_post tr mx S T u t)"

text \<open>The effect of \<open>gen_bitlen\<close> on \<open>opt_len\<close> and \<open>static_len\<close>.\<close>

definition gbl_acc :: "lifted_globals \<Rightarrow> int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "gbl_acc s d mxc u t \<longleftrightarrow> (let D = descs_'' s.[nat d]; tr = sint (dyn_tree_C D); st = sint (static_tree_C D);
     base = sint (extra_base_C D); ext = extra_bits_C D;
     L = filter (\<lambda>x. x \<le> nat mxc) (map (hv u) [Suc (nat (sint (heap_max_'' u)))..<573]) in
     opt_len_'' t = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>L. fqf u tr x * (int (lenf tr t x) + xbf u ext base x)) \<and>
     static_len_'' t = static_len_'' u + word_of_int (if st = - 1 then 0 else
       \<Sum>x\<leftarrow>L. fqf u tr x * (slf u st x + xbf u ext base x)))"

text \<open>
  Bounds on the change of \<open>opt_len\<close> and \<open>static_len\<close> by \<open>build_tree\<close>, from its start \<open>s\<close> to the
  end \<open>t\<close> of \<open>gen_bitlen\<close>.
\<close>

definition gbl_bnd :: "lifted_globals \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "gbl_bnd s d t \<longleftrightarrow> (let D = descs_'' s.[nat d]; E = sint (elems_C D); st = sint (static_tree_C D);
       tr = sint (dyn_tree_C D) in
     \<exists>V W. opt_len_'' t = opt_len_'' s + word_of_int V \<and> static_len_'' t = static_len_'' s + word_of_int W \<and>
       0 \<le> V \<and> V \<le> 1835000 * E \<and> 0 \<le> W \<and> W \<le> 1442000 * E \<and> (st = - 1 \<longrightarrow> W = 0) \<and>
       (st \<noteq> - 1 \<longrightarrow> W \<le> (if st = 634 then 14 else 18) * (\<Sum>k<nat E. uint (Freq (trees_'' s.[nat tr + k]))) + 26))"

lemma acc_bounds:
  fixes g h :: "nat \<Rightarrow> int"
  assumes "finite S" "F \<subseteq> S" "\<forall>x \<in> S. 0 \<le> g x \<and> g x \<le> B" "\<forall>x \<in> F. h x \<le> g x"
  shows "(\<Sum>x\<in>F. h x) \<le> (\<Sum>x\<in>S. g x)" "(\<Sum>x\<in>S. g x) \<le> int (card S) * B"
proof -
  have "(\<Sum>x\<in>F. h x) \<le> (\<Sum>x\<in>F. g x)"
    using assms(4) by (intro sum_mono) auto
  also have "\<dots> \<le> (\<Sum>x\<in>S. g x)"
    using assms(1,2,3) by (intro sum_mono2) auto
  finally show "(\<Sum>x\<in>F. h x) \<le> (\<Sum>x\<in>S. g x)" .
  show "(\<Sum>x\<in>S. g x) \<le> int (card S) * B"
    using assms(3) sum_bounded_above[of S g B] by simp
qed

lemma acc_combine:
  fixes a b c e :: "nat \<Rightarrow> int"
  shows "(\<Sum>x\<leftarrow>L. a x * (b x + c x)) + (\<Sum>x\<leftarrow>L. a x * (e x - b x)) = (\<Sum>x\<leftarrow>L. a x * (e x + c x))"
  by (induction L) (simp_all add: algebra_simps)

theorem gen_bitlen'_correct:
  fixes s u :: lifted_globals
  assumes ok: "descs_ok s" "0 \<le> d" "d < 3" and bp: "bt_post s d mxc u" and et: "etabs_ok s" and so: "static_ok s"
  shows "gen_bitlen' d \<bullet> u \<lbrace>\<lambda>r t. r = Result () \<and> gbl_post s d mxc u t \<and> gbl_acc s d mxc u t \<and> gbl_bnd s d t\<rbrace>"
proof -
  define D where "D = descs_'' s.[nat d]"
  define tr where "tr = sint (dyn_tree_C D)"
  define E where "E = sint (elems_C D)"
  note df = desc_facts[OF ok, folded D_def, folded tr_def E_def]
  define hm where "hm = nat (sint (heap_max_'' u))"
  define F :: "tree_desc_C[3] \<Rightarrow> tree_desc_C[3]" where "F = fupdate (nat d) (max_code_C_update (\<lambda>_. word_of_int mxc :: 32 signed word))"
  obtain S nd T where B: "bt_erase u = bt_erase (descs_''_update F s)"
      "\<forall>i < 991. (i < nat tr \<or> nat tr + 2 * nat E \<le> i) \<longrightarrow> trees_'' u.[i] = trees_'' s.[i]"
      "0 \<le> mxc" "mxc < E" "1 \<le> hm" "hm < 573" "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' u.[i])"
      "aforest (nat E) S nd [T] (map (hv u) [Suc hm..<573]) (dad tr u)" "hv u hm = rid T"
      "nat mxc \<in> S" "\<forall>x \<in> S. x \<le> nat mxc" "2 \<le> card S"
      "\<forall>k < nat E. Freq (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<in> S"
      "\<forall>k < nat E. k \<notin> S \<longrightarrow> Len (trees_'' u.[nat tr + k]) = 0"
      "\<forall>k \<in> S. Freq (trees_'' s.[nat tr + k]) = 0 \<longrightarrow> Freq (trees_'' u.[nat tr + k]) = 1"
      "card {k \<in> S. Freq (trees_'' s.[nat tr + k]) = 0} \<le> 2"
      "opt_len_'' u = opt_len_'' s - word_of_nat (card {k \<in> S. Freq (trees_'' s.[nat tr + k]) = 0})"
      "static_len_'' u = static_len_'' s - word_of_int (if sint (static_tree_C D) = - 1 then 0 else
         \<Sum>k \<in> {k \<in> S. Freq (trees_'' s.[nat tr + k]) = 0}. uint (Len (trees_'' s.[nat (sint (static_tree_C D)) + k])))"
      "\<forall>k < nat E. Freq (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> Freq (trees_'' u.[nat tr + k]) = Freq (trees_'' s.[nat tr + k])"
    using bp unfolding bt_post_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] hm_def[symmetric] F_def[symmetric]
    by blast
  have du: "descs_'' u = F (descs_'' s)"
    using arg_cong[OF B(1), of descs_''] by (simp add: bt_erase_def)
  have etu: "etabs_ok u"
  proof (rule etabs_ok_cong[THEN iffD2, OF _ _ et])
    show "heap_w32 u = heap_w32 s"
      using arg_cong[OF B(1), of heap_w32] by (simp add: bt_erase_def)
    show "IS_VALID(32 word) u = IS_VALID(32 word) s"
      using arg_cong[OF B(1), of "\<lambda>y. IS_VALID(32 word) y"] by (simp add: bt_erase_def)
  qed
  have dx: "d = 0 \<longrightarrow> extra_bits_C D = ELP" "d = 1 \<longrightarrow> extra_bits_C D = EDP" "d = 2 \<longrightarrow> extra_bits_C D = EBP"
    using ok(1) unfolding D_def descs_ok_def by auto
  have D': "descs_'' u.[nat d] = max_code_C_update (\<lambda>_. word_of_int mxc) D"
    unfolding du F_def D_def using ok(2,3) by (simp add: fupdate_index)
  have f1: "dyn_tree_C (descs_'' u.[nat d]) = dyn_tree_C D" and f2: "max_length_C (descs_'' u.[nat d]) = max_length_C D"
    and f3: "extra_base_C (descs_'' u.[nat d]) = extra_base_C D" and f4: "static_tree_C (descs_'' u.[nat d]) = static_tree_C D"
    and f5: "elems_C (descs_'' u.[nat d]) = elems_C D"
    unfolding D' by simp_all
  have f7: "extra_bits_C (descs_'' u.[nat d]) = extra_bits_C D"
    unfolding D' by simp
  have f6: "sint (max_code_C (descs_'' u.[nat d])) = mxc"
    unfolding D' using sint_of_int_small[of mxc] B(3,4) df(4) by simp
  note af = aforest_facts[OF B(8)]
  define Rl where "Rl = map (hv u) [Suc hm..<573]"
  define mxl where "mxl = sint (max_length_C D)"
  define mxn where "mxn = nat mxl"
  have mxn: "1 \<le> mxn" "mxn \<le> 15" "mxl = int mxn"
    unfolding mxn_def mxl_def using df(5,6) by (simp_all)
  have dI: "distinct (ids T)"
    using af(1) by (simp)
  have sRl: "set Rl = set (ids T) - {rid T}"
    using af(9) unfolding Rl_def by (simp)
  have dRl: "distinct Rl"
    using af(8) unfolding Rl_def .
  have Sl: "set (lids T) = S"
    using af(4) by (simp)
  have nl: "set (nids T) = {nat E..<nd}"
    using af(3) by (simp)
  have cS2: "2 \<le> card (set (lids T))"
    using B(12) Sl by (simp)
  have dep1: "\<forall>x \<in> S. 1 \<le> dep T x"
    using leaf_dep[OF dI cS2] Sl by (blast)
  have rnl: "rid T \<notin> S"
    using root_not_leaf[OF dI cS2] Sl by (simp)
  have SRl: "{x \<in> set Rl. x \<le> nat mxc} = S"
  proof
    show "{x \<in> set Rl. x \<le> nat mxc} \<subseteq> S"
    proof
      fix x
      assume x: "x \<in> {x \<in> set Rl. x \<le> nat mxc}"
      then have "x \<in> set (nids T) \<or> x \<in> set (lids T)"
        using sRl ids_split[of T] by (auto)
      moreover have "x \<notin> set (nids T)"
      proof -
        have "nat mxc < nat E"
          using B(3,4) by (simp)
        then show ?thesis
          using x nl by (auto)
      qed
      ultimately show "x \<in> S"
        using Sl by (auto)
    qed
    show "S \<subseteq> {x \<in> set Rl. x \<le> nat mxc}"
      using Sl sRl ids_split[of T] rnl B(11) by (auto)
  qed
  have cntS: "length (filter (\<lambda>x. x \<le> nat mxc) Rl) = card S"
    using length_filter_distinct[OF dRl] SRl by (simp)
  have fin: "finite S"
    using Sl by (auto)
  have cSE: "card S \<le> nat E"
  proof -
    have "S \<subseteq> {..<nat E}"
      using af(5) by (auto)
    then show ?thesis
      using card_mono[of "{..<nat E}" S] by (simp)
  qed
  define c1 where "c1 b = card {x \<in> S. min (dep T x) mxn = b}" for b
  have lc: "length (filter (\<lambda>p. min (snd p) mxn = b) (lps 0 T)) = c1 b" for b
  proof -
    have "filter (\<lambda>p. min (snd p) mxn = b) (lps 0 T) = filter (\<lambda>(x, e). min e mxn = b) (lps 0 T)"
      by (simp add: split_def)
    then have "length (filter (\<lambda>p. min (snd p) mxn = b) (lps 0 T)) = length (filter (\<lambda>x. min (dep T x) mxn = b) (lids T))"
      using filter_dep_lps[OF dI, of "\<lambda>e. min e mxn = b"] by (simp)
    also have "\<dots> = c1 b"
      unfolding c1_def using length_filter_distinct[OF distinct_lids[OF dI]] Sl by (simp)
    finally show ?thesis .
  qed
  have kc: "ksum mxn c1 = 2 ^ (mxn + 1) + ovf mxn 0 T"
    using kraft_counts[of mxn T] unfolding ksum_def lc .
  have cs: "csum mxn c1 = card S"
  proof -
    have "(\<Sum>p\<leftarrow>lids T. (\<lambda>_. 1 :: nat) ((\<lambda>x. min (dep T x) mxn) p)) =
        (\<Sum>b\<le>mxn. length (filter (\<lambda>p. min (dep T p) mxn = b) (lids T)) * 1)"
      by (rule sum_by_val) simp
    moreover have "length (filter (\<lambda>p. min (dep T p) mxn = b) (lids T)) = c1 b" for b
      unfolding c1_def using length_filter_distinct[OF distinct_lids[OF dI]] Sl by (simp)
    moreover have "(\<Sum>p\<leftarrow>lids T. (\<lambda>_. 1 :: nat) ((\<lambda>x. min (dep T x) mxn) p)) = card S"
      using distinct_card[OF distinct_lids[OF dI]] Sl by (simp add: sum_list_triv)
    ultimately show ?thesis
      unfolding csum_def by (simp)
  qed
  have c10: "c1 0 = 0"
    unfolding c1_def using dep1 mxn(1) fin by (auto simp: card_eq_0_iff)
  have hzc: "c1 b = 0" if "mxn < b" for b
    unfolding c1_def using that fin by (auto simp: card_eq_0_iff)
  have ovle: "ovf mxn 0 T \<le> 2 * c1 mxn"
  proof -
    have "length (filter (\<lambda>(x, e). mxn \<le> e) (lps 0 T)) = c1 mxn"
    proof -
      have "length (filter (\<lambda>(x, e). mxn \<le> e) (lps 0 T)) = length (filter (\<lambda>p. min (snd p) mxn = mxn) (lps 0 T))"
        by (rule arg_cong[where f = length], rule filter_cong) auto
      then show ?thesis
        unfolding lc .
    qed
    then show ?thesis
      using ovf_le[of mxn 0 T] by (simp)
  qed
  have ovev: "even (ovf mxn 0 T)"
    by (rule ovf_even[OF mxn(1)])
  have ovR: "ovf mxn 0 T = length (filter (\<lambda>x. mxn < dep T x) Rl)"
  proof -
    have "ovf mxn 0 T = length (filter (\<lambda>x. mxn < dep T x) (ids T))"
      unfolding ovf_def by (rule filter_dep_dps[OF dI])
    also have "\<dots> = card {x \<in> set (ids T). mxn < dep T x}"
      by (rule length_filter_distinct[OF dI])
    also have "{x \<in> set (ids T). mxn < dep T x} = {x \<in> set Rl. mxn < dep T x}"
    proof (rule set_eqI)
      fix x
      have m: "x \<in> set Rl \<longleftrightarrow> x \<in> set (ids T) \<and> x \<noteq> rid T"
        using sRl by blast
      show "x \<in> {x \<in> set (ids T). mxn < dep T x} \<longleftrightarrow> x \<in> {x \<in> set Rl. mxn < dep T x}"
        using dep_root[OF dI] by (cases "x = rid T") (simp_all add: m)
    qed
    also have "card \<dots> = length (filter (\<lambda>x. mxn < dep T x) Rl)"
      by (rule length_filter_distinct[OF dRl, symmetric])
    finally show ?thesis .
  qed
  have cSm: "card S \<le> 2 ^ mxn"
  proof -
    have a: "int (card S) \<le> E"
      using cSE df(3) by (simp add: le_nat_iff)
    have "int (card S) \<le> 2 ^ mxn"
      using a df(7) unfolding mxn_def mxl_def by linarith
    then show ?thesis
      by simp
  qed
  have rep1: "rep_inv mxn (card S) c1 (ovf mxn 0 T)"
    unfolding rep_inv_def using kc ovev ovle cs cSm c10 by (simp)
  have idb: "nat tr + y < 991" if "y \<in> set (ids T)" for y
  proof -
    have "card S \<le> nat E"
      by (rule cSE)
    moreover have "1 + (nd - nat E) = card S"
      using af(7) by (simp)
    moreover have "y < nd"
      using af(2) that by (simp)
    ultimately have "y + 2 \<le> 2 * nat E"
      using af(6) by arith
    moreover have "int (nat E) = E" "int (nat tr) = tr"
      using df(1,3) by simp_all
    ultimately show ?thesis
      using df(2) by linarith
  qed
  show ?thesis
    unfolding gen_bitlen'_def ct_norm gb_leaf_def[symmetric] gb_fix_def[symmetric] D'
    apply runs_to_vcg
      using ok apply simp
     using ok apply simp
    apply (rule runs_to_weaken[OF blz_loop])
    subgoal premises p for r t1
    proof -
      obtain C where r: "r = Result 16" and t1: "t1 = bl_count_''_update (\<lambda>_. C) u" and C: "\<forall>b < 16. C.[b] = 0"
        using p by (blast)
      have hu: "heap_'' t1 = heap_'' u" "heap_max_'' t1 = heap_max_'' u" "trees_'' t1 = trees_'' u"
        unfolding t1 by (simp_all)
      have hmv: "sint (heap_max_'' u) = int hm"
        using B(5) unfolding hm_def by (cases "sint (heap_max_'' u) \<le> 0") simp_all
      have uhm: "unat (heap_max_'' u) = hm"
        using unat_sint[of "heap_max_'' u"] hmv by (simp)
      have rT0: "sint (heap_'' u.[hm]) = int (rid T)"
      proof -
        have "0 \<le> sint (heap_'' u.[hm])"
          using B(7) B(5,6) by (simp)
        then show ?thesis
          using B(9) unfolding hv_def by (linarith)
      qed
      have rTi: "rid T \<in> set (ids T)"
        by (rule rid_in_ids)
      have rTn: "rid T < nd"
        using af(2) rTi by (simp)
      have cS: "card S \<le> nat E"
      proof -
        have "S \<subseteq> {..<nat E}"
          using af(5) by (auto)
        then show ?thesis
          using card_mono[of "{..<nat E}" S] by (simp)
      qed
      have ndb: "nd + 1 \<le> 2 * nat E"
        using af(6,7) cS B(12) by (simp)
      have trT: "tr + int (rid T) < 991"
        using rTn ndb df(2) by (linarith)
      have rix: "unat (dyn_tree_C D + heap_'' u.[hm]) = nat tr + rid T"
      proof -
        have "(dyn_tree_C D + heap_'' u.[hm]) = word_of_int (tr + int (rid T))"
          using rT0 unfolding tr_def by (metis word_sint.Rep_inverse wi_hom_add)
        then show ?thesis
          using uw_small[of "tr + int (rid T)"] trT df(1) by (simp add: nat_add_distrib)
      qed
      show ?thesis
        unfolding r
        apply simp
        apply runs_to_vcg
        unfolding f1 f2 f3 f4 f5 f6 tr_def[symmetric] hu uhm hmv rix
             using trT rT0 df(1) apply simp
            using trT rT0 df(1) apply simp
           using hmv B(6) apply (simp add: word_sless_alt)
          using hmv apply (simp add: word_sle_eq)
         using hmv B(6) apply (simp add: INT_MAX_def LONG_MAX_def)
        apply (rule runs_to_weaken[OF ph1_loop[where T = T and S = S and nd = nd and En = "nat E" and hm = hm
              and Rl = "map (hv u) [Suc hm..<573]"]])
        subgoal by (simp add: tr_def)
        subgoal by (rule df(1))
        subgoal using df(2,3) by (simp)
        subgoal by (rule df(5))
        subgoal by (rule df(6))
        subgoal by (rule B(3))
        subgoal using B(4) df(3) by (simp)
        subgoal using ok(2,3) df(3,10,11,12) dx f7 by (cases "d = 0"; cases "d = 1") simp_all
        subgoal using df(3,8) by (simp)
        subgoal using df(3,13) by (simp)
        subgoal by (rule B(5))
        subgoal by (rule B(6))
        subgoal using sint_inc[of "heap_max_'' u"] hmv B(6) by (simp)
        subgoal using B(7) by (simp add: t1)
        subgoal by (simp add: hv_def t1)
        subgoal
        proof (rule aforest_dad_cong1[OF B(8)], intro allI impI)
          fix x
          assume x: "x < nd" "x \<noteq> rid T"
          then have "nat tr + x < 991" "nat tr + rid T < 991"
            using ndb trT df(1,2) by linarith+
          then show "dad tr (trees_''_update (fupdate (nat tr + rid T) (Len_update (\<lambda>a. 0))) t1) x = dad tr u x"
            unfolding dad_def using hu(3) x(2) by (simp add: fupdate_index)
        qed
        subgoal by (rule B(11))
        subgoal
        proof -
          have "nat tr + rid T < 991"
            using trT df(1) by (linarith)
          then show ?thesis
            unfolding lenf_def by (simp add: fupdate_index)
        qed
        subgoal using C by (simp add: t1)
        subgoal by (rule etabs_ok_cong[THEN iffD2, OF _ _ etu]) (simp_all add: t1)
        subgoal premises w for r t2
        proof -
          define t0 where "t0 = trees_''_update (fupdate (nat tr + rid T) (Len_update (\<lambda>a. 0))) t1"
          obtain ov where W: "r = Result (573, ov)" "ph1_post tr mxc mxn T Rl t0 t2 ov"
              "oacc t0 tr mxc (sint (extra_base_C D)) (extra_bits_C D) (sint (static_tree_C D)) Rl t2"
            using w unfolding t0_def[symmetric] Rl_def[symmetric] mxn_def[symmetric] mxl_def[symmetric] f7 by (blast)
          define st where "st = sint (static_tree_C D)"
          define bs where "bs = sint (extra_base_C D)"
          define ex where "ex = extra_bits_C D"
          have xb0: "nat tr + x < 991" if "x \<le> nat mxc" for x
            using that B(4) df(1,2,3) by linarith
          have rb0: "nat tr + rid T < 991"
            using idb rid_in_ids[of T] by simp
          have t0f: "fqf t0 tr x = fqf u tr x" if "x \<le> nat mxc" for x
          proof -
            have "Freq (trees_'' t0.[nat tr + x]) = Freq (trees_'' u.[nat tr + x])"
              unfolding t0_def t1 using xb0[OF that] rb0 by (simp add: fupdate_index split: if_split)
            then show ?thesis
              unfolding fqf_def by simp
          qed
          have t0x: "xbf t0 ex bs x = xbf u ex bs x" for x
            unfolding t0_def t1 xbf_def by simp
          have t0o: "opt_len_'' t0 = opt_len_'' u" "static_len_'' t0 = static_len_'' u"
            unfolding t0_def t1 by simp_all
          have t0s: "slf t0 st x = slf u st x" if "st \<noteq> - 1" "x \<le> nat mxc" for x
          proof -
            have s0: "tr + 2 * E \<le> st" "0 \<le> st"
              using df(8,13) that(1) unfolding st_def tr_def E_def D_def by auto
            have rr: "rid T < nd"
              using af(2) rid_in_ids[of T] by simp
            have "nd + 1 \<le> 2 * nat E"
            proof -
              have "1 + (nd - nat E) = card S"
                using af(7) by simp
              then show ?thesis
                using af(6) cSE by arith
            qed
            then have ne: "nat st + x \<noteq> nat tr + rid T"
              using s0 rr df(1) by linarith
            have i0: "nat st + x < 991"
            proof -
              have a: "int x \<le> mxc"
                using that(2) B(3) by (simp add: le_nat_iff)
              have b: "st + E \<le> 991"
                using df(8) that(1) unfolding st_def E_def D_def by auto
              have "st + int x < 991"
                using a b B(4) by linarith
              then have "nat (st + int x) < 991"
                by simp
              then show ?thesis
                using s0(2) by (simp add: nat_add_distrib)
            qed
            show ?thesis
              unfolding t0_def t1 slf_def using ne i0 rb0 by (simp add: fupdate_index)
          qed
          note W3 = W(3)[unfolded oacc_def, folded st_def bs_def ex_def]
          define LR where "LR = filter (\<lambda>x. x \<le> nat mxc) Rl"
          have sumc: "(\<Sum>x\<leftarrow>LR. fqf t0 tr x * g x) = (\<Sum>x\<leftarrow>LR. fqf u tr x * g x)" for g
            unfolding LR_def by (intro arg_cong[where f = sum_list] map_cong refl) (simp add: t0f)
          have sumd: "(\<Sum>x\<leftarrow>LR. fqf u tr x * (slf t0 st x + xbf t0 ex bs x)) = (\<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))"
            if "st \<noteq> - 1"
            unfolding LR_def by (intro arg_cong[where f = sum_list] map_cong refl) (simp add: t0s[OF that] t0x)
          have A2: "opt_len_'' t2 = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr t2 x) + xbf u ex bs x))"
              "static_len_'' t2 = static_len_'' u + word_of_int (if st = - 1 then 0 else \<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))"
          proof -
            show "opt_len_'' t2 = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr t2 x) + xbf u ex bs x))"
              using W3 t0o unfolding LR_def[symmetric] t0x sumc by simp
            show "static_len_'' t2 = static_len_'' u + word_of_int (if st = - 1 then 0 else \<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))"
            proof (cases "st = - 1")
              case True
              then show ?thesis
                using W3 t0o by simp
            next
              case False
              then show ?thesis
                using W3 t0o sumd[OF False] unfolding LR_def[symmetric] sumc by simp
            qed
          qed
          have AC: "gbl_acc s d mxc u tf" if "opt_len_'' tf = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr tf x) + xbf u ex bs x))"
              "static_len_'' tf = static_len_'' u + word_of_int (if st = - 1 then 0 else \<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))" for tf
            unfolding gbl_acc_def Let_def D_def[symmetric] tr_def[symmetric] st_def[symmetric] bs_def[symmetric] ex_def[symmetric]
              hm_def[symmetric] Rl_def[symmetric] LR_def[symmetric] using that by simp
          have BND: "gbl_bnd s d tf"
            if o1: "opt_len_'' tf = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr tf x) + xbf u ex bs x))"
              and o2: "static_len_'' tf = static_len_'' u + word_of_int (if st = - 1 then 0 else \<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))"
              and lb: "\<forall>x \<in> S. 1 \<le> lenf tr tf x \<and> lenf tr tf x \<le> 15" for tf
          proof -
            define Fz where "Fz = {k \<in> S. Freq (trees_'' s.[nat tr + k]) = 0}"
            have dLR: "distinct LR"
              unfolding LR_def using dRl by simp
            have sLR: "set LR = S"
              unfolding LR_def using SRl by auto
            have FS: "Fz \<subseteq> S"
              unfolding Fz_def by auto
            have xE: "x < nat E" if "x \<in> S" for x
            proof -
              have "int x \<le> mxc"
                using B(3,11) that by (simp add: le_nat_iff)
              then show ?thesis
                using B(4) by (simp add: zless_nat_eq_int_zless)
            qed
            have dd3: "ex = ELP \<and> bs = 257 \<and> x < 286 \<or> ex = EDP \<and> bs = 0 \<and> x < 30 \<or> ex = EBP \<and> bs = 0 \<and> x < 19"
              if "x \<in> S" for x
              using ok(2,3) df(3,10,11,12) dx xE[OF that] unfolding ex_def bs_def E_def D_def
              by (cases "d = 0"; cases "d = 1") (simp_all add: nat_less_iff)
            have xbb: "0 \<le> xbf u ex bs x" "xbf u ex bs x \<le> 13" if "x \<in> S" for x
              using xbf_bnd[OF etu dd3[OF that]] by simp_all
            have fqb: "0 \<le> fqf u tr x" "fqf u tr x \<le> 65535" for x
              unfolding fqf_def using uint_lt2p[of "Freq (trees_'' u.[nat tr + x])"] by simp_all
            have slb: "0 \<le> slf u st x" "slf u st x \<le> 65535" for x
              unfolding slf_def using uint_lt2p[of "Len (trees_'' u.[nat st + x])"] by simp_all
            have fF: "fqf u tr x = 1" if "x \<in> Fz" for x
              using B(15) that unfolding Fz_def fqf_def by simp
            have sls: "slf u st x = uint (Len (trees_'' s.[nat st + x]))" if "st \<noteq> - 1" "x \<in> S" for x
            proof -
              have s0: "tr + 2 * E \<le> st" "0 \<le> st" "st + E \<le> 991"
                using df(8,13) that(1) unfolding st_def tr_def E_def D_def by auto
              have "int x < E"
                using xE[OF that(2)] by simp
              then have "nat st + x < 991" "nat tr + 2 * nat E \<le> nat st + x"
                using s0 df(1) by linarith+
              then show ?thesis
                unfolding slf_def using B(2) by simp
            qed
            have sum1: "(\<Sum>x\<leftarrow>LR. G x) = (\<Sum>x\<in>S. G x)" for G :: "nat \<Rightarrow> int"
              using sum_list_distinct_conv_sum_set[OF dLR, of G] sLR by simp
            have cS: "int (card S) \<le> E"
              using cSE df(3) by simp
            define g where "g x = fqf u tr x * (int (lenf tr tf x) + xbf u ex bs x)" for x
            have gb: "\<forall>x \<in> S. 0 \<le> g x \<and> g x \<le> 1835000"
            proof
              fix x
              assume x: "x \<in> S"
              have a: "0 \<le> int (lenf tr tf x) + xbf u ex bs x" "int (lenf tr tf x) + xbf u ex bs x \<le> 28"
                using lb x xbb[OF x] by force+
              show "0 \<le> g x \<and> g x \<le> 1835000"
                unfolding g_def using fqb[of x] a mult_mono[of "fqf u tr x" 65535 "int (lenf tr tf x) + xbf u ex bs x" 28]
                by (simp add: mult_nonneg_nonneg)
            qed
            have gF: "\<forall>x \<in> Fz. (\<lambda>_. 1::int) x \<le> g x"
            proof
              fix x
              assume x: "x \<in> Fz"
              then have xs: "x \<in> S"
                using FS by blast
              show "(\<lambda>_. 1::int) x \<le> g x"
                unfolding g_def fF[OF x] using lb xs xbb[OF xs] by force
            qed
            note AB = acc_bounds[OF fin FS gb gF]
            define g2 where "g2 x = fqf u tr x * (slf u st x + xbf u ex bs x)" for x
            have sv: "st = 634 \<and> nat E = 286 \<or> st = 922 \<and> nat E = 30" if "st \<noteq> - 1"
            proof -
              have "d = 0 \<or> d = 1 \<or> d = 2"
                using ok(2,3) by linarith
              then show ?thesis
                using ok(1) that unfolding st_def E_def D_def descs_ok_def by auto
            qed
            have sl9: "slf u st x \<le> 9" if "st \<noteq> - 1" "x \<in> S" for x
            proof -
              have "st = 634 \<and> x < 288 \<or> st = 922 \<and> x < 30"
                using sv[OF that(1)] xE[OF that(2)] by auto
              then show ?thesis
                unfolding sls[OF that] by (rule static_len_le9[OF so])
            qed
            have g2b: "\<forall>x \<in> S. 0 \<le> g2 x \<and> g2 x \<le> 1442000" if "st \<noteq> - 1"
            proof
              fix x
              assume x: "x \<in> S"
              have a: "0 \<le> slf u st x + xbf u ex bs x" "slf u st x + xbf u ex bs x \<le> 22"
                using slb[of x] sl9[OF that x] xbb[OF x] by linarith+
              show "0 \<le> g2 x \<and> g2 x \<le> 1442000"
                unfolding g2_def using fqb[of x] a mult_mono[of "fqf u tr x" 65535 "slf u st x + xbf u ex bs x" 22]
                by (simp add: mult_nonneg_nonneg)
            qed
            have g2F: "\<forall>x \<in> Fz. (\<lambda>x. uint (Len (trees_'' s.[nat st + x]))) x \<le> g2 x" if "st \<noteq> - 1"
            proof
              fix x
              assume x: "x \<in> Fz"
              then have xs: "x \<in> S"
                using FS by blast
              show "(\<lambda>x. uint (Len (trees_'' s.[nat st + x]))) x \<le> g2 x"
                unfolding g2_def fF[OF x] sls[OF that xs, symmetric] using xbb[OF xs] by simp
            qed
            define V where "V = (\<Sum>x\<in>S. g x) - int (card Fz)"
            define W where "W = (if st = - 1 then 0 else (\<Sum>x\<in>S. g2 x) - (\<Sum>x\<in>Fz. uint (Len (trees_'' s.[nat st + x]))))"
            have oV: "opt_len_'' tf = opt_len_'' s + word_of_int V"
              using o1 B(17) unfolding V_def sum1 g_def[symmetric] Fz_def[symmetric] by simp
            have oW: "static_len_'' tf = static_len_'' s + word_of_int W"
              using o2 B(18) unfolding W_def sum1 g2_def[symmetric] Fz_def[symmetric] st_def[symmetric] by (cases "st = - 1") simp_all
            have V0: "0 \<le> V" "V \<le> 1835000 * E"
            proof -
              have "int (card Fz) \<le> (\<Sum>x\<in>S. g x)"
                using AB(1) by simp
              then show "0 \<le> V"
                unfolding V_def by simp
              have "(\<Sum>x\<in>S. g x) \<le> int (card S) * 1835000"
                by (rule AB(2))
              then show "V \<le> 1835000 * E"
                unfolding V_def using cS by linarith
            qed
            have W0: "0 \<le> W \<and> W \<le> 1442000 * E"
            proof (cases "st = - 1")
              case True
              then show ?thesis
                unfolding W_def using df(3) by simp
            next
              case False
              note AB2 = acc_bounds[OF fin FS g2b[OF False] g2F[OF False]]
              have p: "0 \<le> (\<Sum>x\<in>Fz. uint (Len (trees_'' s.[nat st + x])))"
                by (intro sum_nonneg) simp
              have "0 \<le> W"
                unfolding W_def using AB2(1) False by simp
              moreover have "W \<le> 1442000 * E"
                unfolding W_def using AB2(2) cS p False by simp
              ultimately show ?thesis
                by simp
            qed
            have Wz: "st = - 1 \<Longrightarrow> W = 0"
              unfolding W_def by simp
            have WF: "W \<le> (if st = 634 then 14 else 18) * (\<Sum>k<nat E. uint (Freq (trees_'' s.[nat tr + k]))) + 26"
              if ns: "st \<noteq> - 1"
            proof -
              define XB :: int where "XB = (if st = 634 then 5 else 13)"
              define SL :: int where "SL = (if st = 634 then 9 else 5)"
              define F where "F x = uint (Freq (trees_'' s.[nat tr + x]))" for x
              have xb: "xbf u ex bs x \<le> XB" if "x \<in> S" for x
              proof (cases "st = 634")
                case True
                have "d = 0"
                proof -
                  have "d = 0 \<or> d = 1 \<or> d = 2"
                    using ok(2,3) by linarith
                  then show ?thesis
                    using ok(1) True unfolding st_def D_def descs_ok_def by auto
                qed
                then have "ex = ELP" "bs = 257"
                  using dx(1) df(10) unfolding ex_def bs_def by simp_all
                moreover have "x < 286"
                  using xE[OF that] sv[OF ns] True by auto
                ultimately show ?thesis
                  using xbf_lit5[OF etu] True unfolding XB_def by simp
              next
                case False
                then show ?thesis
                  using xbb[OF that] unfolding XB_def by simp
              qed
              have slb2: "slf u st x \<le> SL" if "x \<in> S" for x
              proof (cases "st = 634")
                case True
                then show ?thesis
                  using sl9[OF ns that] unfolding SL_def by simp
              next
                case False
                then have st9: "st = 922" "x < 30"
                  using sv[OF ns] xE[OF that] by auto
                have "unat (Len (trees_'' s.[922 + x])) = 5"
                  using so st9(2) unfolding static_ok_def by simp
                from arg_cong[where f = int, OF this]
                have "uint (Len (trees_'' s.[922 + x])) = 5"
                  by simp
                then show ?thesis
                  using sls[OF ns that] st9(1) False unfolding SL_def by simp
              qed
              have c9: "slf u st x + xbf u ex bs x \<le> SL + XB" if "x \<in> S" for x
                using slb2[OF that] xb[OF that] by simp
              have g2n: "g2 x \<le> (SL + XB) * F x" if "x \<in> S - Fz" for x
              proof -
                have xs: "x \<in> S" and nz: "Freq (trees_'' s.[nat tr + x]) \<noteq> 0"
                  using that unfolding Fz_def by auto
                have fe: "fqf u tr x = F x"
                  using B(19) xE[OF xs] nz unfolding fqf_def F_def by simp
                have "fqf u tr x * (slf u st x + xbf u ex bs x) \<le> fqf u tr x * (SL + XB)"
                  by (intro mult_left_mono c9[OF xs] fqb(1))
                then show ?thesis
                  unfolding g2_def fe by (simp add: mult.commute)
              qed
              have g2z: "g2 x - uint (Len (trees_'' s.[nat st + x])) \<le> XB" if "x \<in> Fz" for x
              proof -
                have xs: "x \<in> S"
                  using that FS by blast
                show ?thesis
                  unfolding g2_def fF[OF that] sls[OF ns xs] using xb[OF xs] by simp
              qed
              have sp: "W = (\<Sum>x\<in>S - Fz. g2 x) + (\<Sum>x\<in>Fz. g2 x - uint (Len (trees_'' s.[nat st + x])))"
                unfolding W_def using ns sum.subset_diff[OF FS fin, of g2] by (simp add: sum_subtractf)
              have s0: "(\<Sum>x\<in>S - Fz. g2 x) \<le> (\<Sum>x\<in>S - Fz. (SL + XB) * F x)"
                using g2n by (intro sum_mono) auto
              have s1: "(\<Sum>x\<in>S - Fz. (SL + XB) * F x) \<le> (SL + XB) * (\<Sum>k<nat E. F k)"
              proof -
                have "S - Fz \<subseteq> {..<nat E}"
                  using xE by auto
                then have "(\<Sum>x\<in>S - Fz. F x) \<le> (\<Sum>k<nat E. F k)"
                  by (intro sum_mono2) (auto simp: F_def)
                moreover have "(\<Sum>x\<in>S - Fz. (SL + XB) * F x) = (SL + XB) * (\<Sum>x\<in>S - Fz. F x)"
                  by (simp add: sum_distrib_left)
                moreover have "0 \<le> SL + XB"
                  unfolding SL_def XB_def by simp
                ultimately show ?thesis
                  by (simp add: mult_left_mono)
              qed
              have s2: "(\<Sum>x\<in>Fz. g2 x - uint (Len (trees_'' s.[nat st + x]))) \<le> 26"
              proof -
                have "(\<Sum>x\<in>Fz. g2 x - uint (Len (trees_'' s.[nat st + x]))) \<le> (\<Sum>x\<in>Fz. XB)"
                  using g2z by (intro sum_mono) auto
                moreover have "card Fz \<le> 2"
                  using B(16) unfolding Fz_def .
                ultimately show ?thesis
                  unfolding XB_def by (cases "st = 634") simp_all
              qed
              have "SL + XB = (if st = 634 then 14 else 18)"
                unfolding SL_def XB_def by (cases "st = 634") simp_all
              then show ?thesis
                using sp s0 s1 s2 unfolding F_def by simp
            qed
            show ?thesis
              unfolding gbl_bnd_def Let_def D_def[symmetric] E_def[symmetric] st_def[symmetric] tr_def[symmetric]
              using oV oW V0 W0 Wz WF by (intro exI[of _ V] exI[of _ W]) auto
          qed
          note P = W(2)[unfolded ph1_post_def]
          have P1: "ov = int (length (filter (\<lambda>x. mxn < dep T x) Rl))"
            using P by (elim conjE) assumption
          have P2: "\<forall>b < 16. unat (bl_count_'' t2.[b]) = length (filter (\<lambda>x. x \<le> nat mxc \<and> min (dep T x) mxn = b) Rl)"
            using P by (elim conjE) assumption
          have P3: "\<forall>x \<in> set (ids T). lenf tr t2 x = min (dep T x) mxn"
            using P by (elim conjE) assumption
          have P4: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> Len (trees_'' t2.[i]) = Len (trees_'' t0.[i])"
            using P by (elim conjE) assumption
          have P5: "g_erase t2 = g_erase t0"
            using P by (elim conjE) assumption
          have rb: "nat tr + rid T < 991"
            using idb rTi by (simp)
          have g0: "g_erase t0 = g_erase u"
            unfolding t0_def using g_erase_len[OF rb] unfolding t1 by (simp)
          have l0: "Len (trees_'' t0.[i]) = Len (trees_'' u.[i])" if "i < 991" "i \<noteq> nat tr + rid T" for i
            unfolding t0_def using that rb hu(3) by (simp add: fupdate_index)
          have fr2: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> Len (trees_'' t2.[i]) = Len (trees_'' u.[i])"
            using P4 l0 rTi by (auto)
          have P2': "\<forall>b < 16. cA (bl_count_'' t2) b = c1 b"
            unfolding cA_def c1_def using P2 length_filter_conj_card[OF dRl SRl] by (simp)
          have ovn: "nat ov = ovf mxn 0 T"
            using P1 ovR by (simp)
          have lS: "\<forall>x \<in> S. lenf tr t2 x = min (dep T x) mxn"
            using P3 Sl ids_split[of T] by (auto)
          show ?thesis
            unfolding W(1)
            apply simp
            apply runs_to_vcg
             prefer 2
            subgoal premises z
            proof -
              have kz: "ksum mxn c1 = 2 ^ (mxn + 1)"
                using kc ovn z by (simp)
              have cc: "{x \<in> S. lenf tr t2 x = b} = {x \<in> S. min (dep T x) mxn = b}" for b
                using lS by (auto)
              have G: "gb_post tr mxn S T u t2"
                unfolding gb_post_def cc
                using P5 g0 fr2 lS dep1 mxn P2' kz unfolding c1_def cA_def by (auto)
              have Ac: "gbl_acc s d mxc u t2"
                by (rule AC[OF A2])
              have Bn: "gbl_bnd s d t2"
                by (rule BND[OF A2]) (use lS dep1 mxn in \<open>auto simp: min_def\<close>)
              show ?thesis
                unfolding gbl_post_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] mxl_def[symmetric]
                  mxn_def[symmetric] hm_def[symmetric]
                using B(8,10,11,13,14) G Ac Bn unfolding Rl_def by (blast)
            qed
            subgoal premises z
            proof -
              have ovp: "0 < ov"
                using z P1 by simp
              have Rl2: "Rl = map (hv t2) [Suc hm..<573]"
              proof -
                have "heap_'' t2 = heap_'' u"
                  using g_erase_heap[OF P5] unfolding t0_def t1 by simp
                then have "hv t2 = hv u"
                  by (intro ext) (simp add: hv_def)
                then show ?thesis
                  unfolding Rl_def by simp
              qed
              have hp2: "\<forall>i. hm \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t2.[i])"
                using B(7) g_erase_heap[OF P5] unfolding t0_def t1 by simp
              have bnd: "\<forall>y \<in> set Rl. nat tr + y < 991"
                using idb sRl by blast
              have R2: "rep_inv (nat (sint (max_length_C D))) (card S) (cA (bl_count_'' t2)) (nat ov)"
                using rep_inv_cong[OF rep1] P2' mxn ovn unfolding mxn_def mxl_def by simp
              have hz2: "\<forall>b. nat (sint (max_length_C D)) < b \<and> b < 16 \<longrightarrow> cA (bl_count_'' t2) b = 0"
                using P2' hzc unfolding mxn_def mxl_def by simp
              have nb: "card S \<le> 286"
                using cSE df(4) by simp
              have l15: "\<forall>x \<in> set Rl. lenf tr t2 x \<le> 15"
                using P3 sRl mxn by auto
              show ?thesis
                apply (rule runs_to_weaken[OF gb_fix_correct[OF df(1) bnd Rl2 B(6) hp2 dRl B(3) df(5,6) R2 ovp hz2 nb cntS l15]])
                subgoal premises q for r t'
                proof -
                  obtain A h' where Q: "rep_inv mxn (card S) (cA A) 0" "\<forall>b. mxn < b \<and> b < 16 \<longrightarrow> cA A b = 0"
                      "inv3 tr mxc mxn Rl hm (cA A) (bl_count_''_update (\<lambda>_. A) t2) 0 0 h' t'"
                    using q unfolding mxn_def[symmetric] mxl_def[symmetric] by blast
                  note F = inv3_final[OF Q(3) Q(1) Q(2) dRl SRl cntS fin]
                  have g3: "g_erase t' = g_erase u" "bl_count_'' t' = A"
                    using Q(3) P5 g0 unfolding inv3_def by simp_all
                  have fr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> Len (trees_'' t'.[i]) = Len (trees_'' u.[i])"
                  proof (intro allI impI)
                    fix i
                    assume i: "i < 991" "i \<notin> (\<lambda>x. nat tr + x) ` set (ids T)"
                    then have "i \<notin> (\<lambda>x. nat tr + x) ` S"
                      using Sl ids_split[of T] by auto
                    then show "Len (trees_'' t'.[i]) = Len (trees_'' u.[i])"
                      using F(4) fr2 i by simp
                  qed
                  have G: "gb_post tr mxn S T u t'"
                    unfolding gb_post_def using g3 fr F(1,2,3) unfolding cA_def by simp
                  define t3 where "t3 = bl_count_''_update (\<lambda>_. A) t2"
                  have I3: "opt_len_'' t' = opt_len_'' t3 + word_of_int (\<Sum>x\<leftarrow>LR. fqf t3 tr x * (int (lenf tr t' x) - int (lenf tr t3 x)))"
                      "static_len_'' t' = static_len_'' t3"
                    using Q(3) unfolding inv3_def LR_def t3_def[symmetric] by simp_all
                  have f3: "fqf t3 tr x = fqf u tr x" if "x \<le> nat mxc" for x
                  proof -
                    have "Freq (trees_'' t2.[nat tr + x]) = Freq (trees_'' t0.[nat tr + x])"
                      using arg_cong[OF g_erase_trees[OF P5 xb0[OF that]], of Freq] by simp
                    then show ?thesis
                      using t0f[OF that] unfolding fqf_def t3_def by simp
                  qed
                  have s3: "(\<Sum>x\<leftarrow>LR. fqf t3 tr x * (int (lenf tr t' x) - int (lenf tr t3 x))) =
                      (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr t' x) - int (lenf tr t2 x)))"
                    unfolding LR_def by (intro arg_cong[where f = sum_list] map_cong refl) (use f3 in \<open>simp add: t3_def lenf_def\<close>)
                  have Ac: "gbl_acc s d mxc u t'"
                  proof (rule AC)
                    show "opt_len_'' t' = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr t' x) + xbf u ex bs x))"
                      using I3(1) A2(1) acc_combine[of "fqf u tr" "\<lambda>x. int (lenf tr t2 x)" "xbf u ex bs" LR "\<lambda>x. int (lenf tr t' x)"]
                      unfolding s3 by (simp add: t3_def of_int_add[symmetric] add.assoc)
                    show "static_len_'' t' = static_len_'' u + word_of_int (if st = - 1 then 0 else \<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))"
                      using I3(2) A2(2) by (simp add: t3_def)
                  qed
                  have Bn: "gbl_bnd s d t'"
                  proof (rule BND)
                    show "opt_len_'' t' = opt_len_'' u + word_of_int (\<Sum>x\<leftarrow>LR. fqf u tr x * (int (lenf tr t' x) + xbf u ex bs x))"
                      using I3(1) A2(1) acc_combine[of "fqf u tr" "\<lambda>x. int (lenf tr t2 x)" "xbf u ex bs" LR "\<lambda>x. int (lenf tr t' x)"]
                      unfolding s3 by (simp add: t3_def of_int_add[symmetric] add.assoc)
                    show "static_len_'' t' = static_len_'' u + word_of_int (if st = - 1 then 0 else \<Sum>x\<leftarrow>LR. fqf u tr x * (slf u st x + xbf u ex bs x))"
                      using I3(2) A2(2) by (simp add: t3_def)
                    show "\<forall>x \<in> S. 1 \<le> lenf tr t' x \<and> lenf tr t' x \<le> 15"
                      using F(1) mxn by force
                  qed
                  show ?thesis
                    unfolding gbl_post_def Let_def D_def[symmetric] tr_def[symmetric] E_def[symmetric] mxl_def[symmetric]
                      mxn_def[symmetric] hm_def[symmetric]
                    using B(8,10,11,13,14) G Ac Bn unfolding Rl_def by blast
                qed
                done
            qed
            subgoal by (rule AC[OF A2])
            subgoal by (rule BND[OF A2]) (use lS dep1 mxn in \<open>auto simp: min_def\<close>)
            done
        qed
        done
    qed
    done
qed
end

end
