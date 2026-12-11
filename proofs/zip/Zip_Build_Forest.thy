theory Zip_Build_Forest
  imports Zip_Pqdownheap
begin

context zip_pre
begin


subsection \<open>Heap lists\<close>

lemma hlist_pop:
  assumes "1 \<le> hl" "hl < 573"
  shows "mset (hlist (hl - 1) (Arrays.update H 1 (H.[hl]))) = mset (hlist hl H) - {#H.[1]#}"
proof (cases "hl = 1")
  case True
  then show ?thesis
    by (simp add: hlist_def)
next
  case False
  have a: "hlist hl H = hlist (hl - 1) H @ [H.[hl]]"
    using assms by (simp add: hlist_def)
  have b: "hlist (hl - 1) (Arrays.update H 1 (H.[hl])) = (hlist (hl - 1) H)[0 := H.[hl]]"
    using hlist_update[of 1 "hl - 1" H "H.[hl]"] assms False by simp
  have c: "hlist (hl - 1) H ! 0 = H.[1]"
    using hlist_nth[of 1 "hl - 1" H] assms False by simp
  have d: "0 < length (hlist (hl - 1) H)"
    using assms False by simp
  have e: "H.[1] \<in># mset (hlist (hl - 1) H)"
    using c d by (metis in_set_conv_nth set_mset_mset)
  then obtain M where M: "mset (hlist (hl - 1) H) = add_mset (H.[1]) M"
    by (metis mset_add)
  show ?thesis
    unfolding a b using c d M by (simp add: mset_update)
qed

lemma hlist_top:
  assumes "1 \<le> hl" "hl < 573"
  shows "mset (hlist hl (Arrays.update H 1 x)) = add_mset x (mset (hlist hl H) - {#H.[1]#})"
proof -
  have b: "hlist hl (Arrays.update H 1 x) = (hlist hl H)[0 := x]"
    using hlist_update[of 1 hl H x] assms by simp
  have c: "hlist hl H ! 0 = H.[1]"
    using hlist_nth[of 1 hl H] assms by simp
  show ?thesis
    unfolding b using c assms by (simp add: mset_update)
qed

lemma hlist_beyond: "hl < i \<Longrightarrow> i < 573 \<Longrightarrow> hlist hl (Arrays.update H i x) = hlist hl H"
  by (simp add: hlist_def del: upt_Suc)

lemma hd_in_hlist: "1 \<le> hl \<Longrightarrow> H.[1] \<in># mset (hlist hl H)"
  by (simp add: hlist_def upt_conv_Cons del: upt_Suc)

subsection \<open>The forest built by \<open>build_tree\<close>\<close>

definition hv :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat" where
  "hv s i = nat (sint (heap_'' s.[i]))"

definition dad :: "int \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> nat" where
  "dad tree s x = unat (Dad (trees_'' s.[nat tree + x]))"

definition wid :: "nat \<Rightarrow> 32 signed word" where
  "wid x = word_of_int (int x)"

definition forest :: "int \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> nat \<Rightarrow> htree list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "forest tree elems S nd Ts s \<longleftrightarrow>
    0 \<le> sint (heap_len_'' s) \<and> 0 \<le> sint (heap_max_'' s) \<and>
    nat (sint (heap_max_'' s)) + 2 * (nd - elems) = 573 \<and> card S \<le> 286 \<and>
    length Ts = nat (sint (heap_len_'' s)) \<and>
    mset (hlist (nat (sint (heap_len_'' s))) (heap_'' s)) = mset (map (wid \<circ> rid) Ts) \<and>
    (\<forall>i. nat (sint (heap_max_'' s)) \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' s.[i])) \<and>
    aforest elems S nd Ts (map (hv s) [nat (sint (heap_max_'' s))..<573]) (dad tree s)"

definition mf_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "mf_erase y = y\<lparr>heap_'' := undefined, heap_len_'' := 0, heap_max_'' := 0, depth_'' := undefined,
     trees_'' := ARRAY i. Dad_update (\<lambda>_. 0) (Freq_update (\<lambda>_. 0) (trees_'' y.[i]))\<rparr>"

text \<open>Merging changes the heap, the depths and the frequencies and parents in one tree.\<close>

definition mfr :: "int \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "mfr tree elems S s t \<longleftrightarrow> mf_erase t = mf_erase s \<and>
     (\<forall>i < 991. (i < nat tree \<or> nat tree + 2 * elems \<le> i) \<longrightarrow> trees_'' t.[i] = trees_'' s.[i]) \<and>
     (\<forall>i < elems. Freq (trees_'' t.[nat tree + i]) = Freq (trees_'' s.[nat tree + i])) \<and>
     (\<forall>i < elems. i \<notin> S \<longrightarrow> trees_'' t.[nat tree + i] = trees_'' s.[nat tree + i])"

definition merge_blk :: "int \<Rightarrow> int \<Rightarrow> ('a, lifted_globals) res_monad \<Rightarrow> ('a, lifted_globals) res_monad" where
  "merge_blk tree nd Kc = do {
            n::int \<leftarrow>
              gets (\<lambda>s::lifted_globals. sint (heap_'' s.[1]));
            modify
             (\<lambda>s::lifted_globals.
                 heap_''_update
                  (\<lambda>a::32 signed word[573].
                      Arrays.update a 1 (a.[unat (heap_len_'' s)]))
                  s);
            guard
             (\<lambda>s::lifted_globals.
                 sint (heap_len_'' s) \<le> INT_MAX + 1);
            modify (heap_len_''_update (\<lambda>a::32 signed word. a - 1));
            ret::unit \<leftarrow> pqdownheap' tree 1;
            guard
             (\<lambda>s::lifted_globals.
                 - INT_MAX - 1 < sint (heap_max_'' s));
            guard
             (\<lambda>s::lifted_globals.
                 sint (heap_max_'' s) \<le> INT_MAX + 1);
            m::int \<leftarrow>
              gets (\<lambda>s::lifted_globals. sint (heap_'' s.[1]));
            modify (heap_max_''_update (\<lambda>a::32 signed word. a - 1));
            guard
             (\<lambda>s::lifted_globals.
                 heap_max_'' s <s (0x23D::32 signed word));
            guard (\<lambda>s::lifted_globals. 0 \<le>s heap_max_'' s);
            modify
             (\<lambda>s::lifted_globals.
                 heap_''_update
                  (\<lambda>a::32 signed word[573].
                      Arrays.update a (unat (heap_max_'' s))
                       (word_of_int n))
                  s);
            guard
             (\<lambda>s::lifted_globals.
                 sint (heap_max_'' s) \<le> INT_MAX + 1);
            modify (heap_max_''_update (\<lambda>a::32 signed word. a - 1));
            guard
             (\<lambda>s::lifted_globals.
                 heap_max_'' s <s (0x23D::32 signed word));
            guard (\<lambda>s::lifted_globals. 0 \<le>s heap_max_'' s);
            modify
             (\<lambda>s::lifted_globals.
                 heap_''_update
                  (\<lambda>a::32 signed word[573].
                      Arrays.update a (unat (heap_max_'' s))
                       (word_of_int m))
                  s);
            guard (\<lambda>s::lifted_globals. tree + nd < (991::int));
            guard (\<lambda>s::lifted_globals. 0 \<le> tree + nd);
            guard
             (\<lambda>s::lifted_globals.
                 - INT_MAX - 1
                 \<le> uint
                        (Freq
                          (trees_''
                            s.[unat (word_of_int tree + word_of_int n :: 32 signed word)])) +
                       uint
                        (Freq
                          (trees_''
                            s.[unat (word_of_int tree + word_of_int m :: 32 signed word)])));
            guard
             (\<lambda>s::lifted_globals.
                 uint
                  (Freq
                    (trees_''
                      s.[unat (word_of_int tree + word_of_int n :: 32 signed word)])) +
                 uint
                  (Freq
                    (trees_'' s.[unat (word_of_int tree + word_of_int m :: 32 signed word)]))
                 \<le> INT_MAX);
            guard (\<lambda>s::lifted_globals. tree + m < (991::int));
            guard (\<lambda>s::lifted_globals. 0 \<le> tree + m);
            guard (\<lambda>s::lifted_globals. tree + n < (991::int));
            guard (\<lambda>s::lifted_globals. 0 \<le> tree + n);
            modify
             (trees_''_update
               (\<lambda>a::ct_data_C[991].
                   fupdate (unat (word_of_int tree + word_of_int nd :: 32 signed word))
                    (Freq_update
                      (\<lambda>b::16 word.
                          Freq
                           (a.[unat (word_of_int tree + word_of_int n :: 32 signed word)]) +
                          Freq
                           (a.[unat (word_of_int tree + word_of_int m :: 32 signed word)])))
                    a));
            guard (\<lambda>s::lifted_globals. n < (573::int));
            guard (\<lambda>s::lifted_globals. 0 \<le> n);
            guard (\<lambda>s::lifted_globals. m < (573::int));
            guard (\<lambda>s::lifted_globals. 0 \<le> m);
            ret::int \<leftarrow>
              condition (\<lambda>s::lifted_globals.
                            uint (depth_'' s.[nat m])
                            \<le> uint (depth_'' s.[nat n]))
                (gets
                  (\<lambda>s::lifted_globals. uint (depth_'' s.[nat n])))
                (gets
                  (\<lambda>s::lifted_globals. uint (depth_'' s.[nat m])));
            guard (\<lambda>s::lifted_globals. nd < (573::int));
            guard (\<lambda>s::lifted_globals. 0 \<le> nd);
            guard
             (\<lambda>s::lifted_globals. 0 \<le> (2147483649::int) + ret);
            guard (\<lambda>s::lifted_globals. ret < INT_MAX);
            modify
             (depth_''_update
               (\<lambda>a::8 word[573].
                   Arrays.update a (nat nd)
                    (SCAST(32 signed \<rightarrow> 8) (word_of_int ret) +
                     1)));
            modify
             (trees_''_update
               (fupdate (unat (word_of_int tree + word_of_int m :: 32 signed word))
                 (Dad_update
                   (\<lambda>a::16 word.
                       SCAST(32 signed \<rightarrow> 16)
                        (word_of_int nd)))));
            modify
             (trees_''_update
               (\<lambda>a::ct_data_C[991]. fupdate (unat (word_of_int tree + word_of_int n :: 32 signed word))
                 (Dad_update
                   (\<lambda>b::16 word. Dad (a.[unat (word_of_int tree + word_of_int m :: 32 signed word)])))
                 a));
            modify
             (heap_''_update
               (\<lambda>a::32 signed word[573].
                   Arrays.update a 1 (word_of_int nd)));
            ret::unit \<leftarrow> pqdownheap' tree 1;
    Kc
  }"



subsection \<open>Helpers\<close>

lemma sint_dec:
  fixes w :: "32 signed word"
  assumes "1 \<le> sint w"
  shows "sint (w - 1) = sint w - 1"
proof -
  have "sint (w + word_of_int (- 1)) = sint w + - 1"
    by (rule sint_add_small) (use assms sint_lt[of w] in simp_all)
  then show ?thesis
    by simp
qed

lemma u16_sum: "uint (a :: 16 word) + uint (b :: 16 word) \<le> 2147483647"
  using uint_lt2p[of a] uint_lt2p[of b] by simp

lemma u16_sum': "- 2147483648 \<le> uint (a :: 16 word) + uint (b :: 16 word)"
  using uint_ge_0[of a] uint_ge_0[of b] by linarith

lemma u8_lt: "uint (c :: 8 word) < 2147483647"
  using uint_lt2p[of c] by simp

lemma sint_wid: "x < 2 ^ 31 \<Longrightarrow> sint (wid x) = int x"
  unfolding wid_def by (rule sint_of_int_small) simp_all

lemma nat_sint_wid: "x < 2 ^ 31 \<Longrightarrow> nat (sint (wid x)) = x"
  by (simp add: sint_wid)

lemma wid_inj: "x < 2 ^ 31 \<Longrightarrow> y < 2 ^ 31 \<Longrightarrow> wid x = wid y \<longleftrightarrow> x = y"
  by (metis nat_sint_wid)

lemma hp_ok_ids:
  assumes "\<forall>w \<in> set (hlist hl A). \<exists>x. w = wid x \<and> x < 573 \<and> tree + int x < 991"
  shows "hp_ok tree hl A"
  unfolding hp_ok_def
proof (intro allI impI)
  fix i
  assume i: "1 \<le> i \<and> i \<le> hl"
  have "A.[i] \<in> set (hlist hl A)"
    using i unfolding hlist_def by (auto simp del: upt_Suc)
  then obtain x where x: "A.[i] = wid x" "x < 573" "tree + int x < 991"
    using assms by blast
  then show "0 \<le> sint (A.[i]) \<and> sint (A.[i]) < 573 \<and> tree + sint (A.[i]) < 991"
    using sint_wid[of x] by simp
qed


lemma mset_map_remove1: "x \<in> set xs \<Longrightarrow> mset (map f (remove1 x xs)) = mset (map f xs) - {#f x#}"
  by (simp add: image_mset_Diff)

lemma hperm_mset: "hperm hl A B \<Longrightarrow> mset (hlist hl A) = mset (hlist hl B)"
  by (simp add: hperm_def)

lemma hperm_out: "hperm hl A B \<Longrightarrow> hl < i \<Longrightarrow> i < 573 \<Longrightarrow> A.[i] = B.[i]"
  by (simp add: hperm_def)

lemma forest_facts:
  assumes "forest tree elems S nd Ts s"
  shows "0 \<le> sint (heap_len_'' s)" "0 \<le> sint (heap_max_'' s)"
    "nat (sint (heap_max_'' s)) + 2 * (nd - elems) = 573" "card S \<le> 286"
    "length Ts = nat (sint (heap_len_'' s))"
    "mset (hlist (nat (sint (heap_len_'' s))) (heap_'' s)) = mset (map (wid \<circ> rid) Ts)"
    "\<forall>i. nat (sint (heap_max_'' s)) \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' s.[i])"
    "aforest elems S nd Ts (map (hv s) [nat (sint (heap_max_'' s))..<573]) (dad tree s)"
  using assms unfolding forest_def by simp_all

lemma aforest_facts:
  assumes "aforest elems S nd Ts Rl D"
  shows "distinct (concat (map ids Ts))" "\<forall>x \<in> set (concat (map ids Ts)). x < nd"
    "set (concat (map nids Ts)) = {elems..<nd}" "set (concat (map lids Ts)) = S" "\<forall>x \<in> S. x < elems"
    "elems \<le> nd" "length Ts + (nd - elems) = card S" "distinct Rl"
    "set Rl = set (concat (map ids Ts)) - set (map rid Ts)"
  using assms unfolding aforest_def Let_def by simp_all

theorem forest_merge:
  fixes s t :: lifted_globals and A1 :: "32 signed word[573]"
  assumes F: "forest tree elems S nd Ts s" and h2: "2 \<le> sint (heap_len_'' s)" and e286: "elems \<le> 286"
    and len: "sint (heap_len_'' t) = sint (heap_len_'' s) - 1" "sint (heap_max_'' t) = sint (heap_max_'' s) - 2"
    and A1: "hperm (nat (sint (heap_len_'' s)) - 1) A1
      (Arrays.update (heap_'' s) 1 (heap_'' s.[nat (sint (heap_len_'' s))]))"
    and A2: "hperm (nat (sint (heap_len_'' s)) - 1) (heap_'' t)
      (Arrays.update (Arrays.update (Arrays.update A1 (nat (sint (heap_max_'' s)) - 1) (heap_'' s.[1]))
        (nat (sint (heap_max_'' s)) - 2) (A1.[1])) 1 (wid nd))"
    and D: "\<And>x. x < nd \<Longrightarrow> dad tree t x =
      (if x = nat (sint (heap_'' s.[1])) \<or> x = nat (sint (A1.[1])) then nd else dad tree s x)"
  shows "\<exists>Ts'. forest tree elems S (Suc nd) Ts' t \<and>
    wid nd \<notin> set (hlist (nat (sint (heap_len_'' s))) (heap_'' s)) \<and>
    nat (sint (heap_'' s.[1])) < nd \<and> nat (sint (A1.[1])) < nd \<and> nat (sint (heap_'' s.[1])) \<noteq> nat (sint (A1.[1]))"
proof -
  define hl where "hl = nat (sint (heap_len_'' s))"
  define hm where "hm = nat (sint (heap_max_'' s))"
  define H where "H = heap_'' s"
  note ff = forest_facts[OF F, folded hl_def hm_def H_def]
  note af = aforest_facts[OF ff(8)]
  define A where "A = concat (map ids Ts)"
  have hl2: "2 \<le> hl"
    using h2 unfolding hl_def by simp
  have cS: "card S \<le> elems"
  proof -
    have "S \<subseteq> {..<elems}"
      using af(5) by auto
    then show ?thesis
      using card_mono[of "{..<elems}" S] by simp
  qed
  have ndb: "nd + hl \<le> 2 * elems" "nd < 571"
    using af(6,7) ff(5) cS e286 hl2 by linarith+
  have hmb: "2 * hl + 1 \<le> hm"
    using ff(3,4) af(7) ff(5) by linarith
  have idsb: "x < nd" if "x \<in> set A" for x
    using af(2) that unfolding A_def by blast
  have small: "x < 2 ^ 31" if "x < nd" for x
    using that ndb by simp
  have drid: "distinct (map rid Ts)"
    by (rule distinct_map_sel[OF af(1)]) (simp add: rid_in_ids)
  have dTs: "distinct Ts"
    using drid by (simp add: distinct_map)
  have ridA: "rid T \<in> set A" if "T \<in> set Ts" for T
    using that rid_in_ids[of T] unfolding A_def by auto
  \<comment> \<open>the first root\<close>
  have "H.[1] \<in># mset (map (wid \<circ> rid) Ts)"
    using hd_in_hlist[of hl H] hl2 ff(6) by simp
  then obtain Tn where Tn: "Tn \<in> set Ts" "H.[1] = wid (rid Tn)"
    by auto
  have H1: "mset (hlist (hl - 1) (Arrays.update H 1 (H.[hl]))) = mset (map (wid \<circ> rid) (remove1 Tn Ts))"
  proof -
    have "hl < 573"
      using hmb ff(3) by linarith
    then show ?thesis
      using hlist_pop[of hl H] hl2 ff(6) Tn mset_map_remove1[OF Tn(1), of "wid \<circ> rid"] by simp
  qed
  have mA1: "mset (hlist (hl - 1) A1) = mset (map (wid \<circ> rid) (remove1 Tn Ts))"
    using hperm_mset[OF A1[folded hl_def H_def]] H1 by simp
  \<comment> \<open>the second root\<close>
  have "A1.[1] \<in># mset (hlist (hl - 1) A1)"
    using hd_in_hlist[of "hl - 1" A1] hl2 by simp
  then have "A1.[1] \<in># mset (map (wid \<circ> rid) (remove1 Tn Ts))"
    unfolding mA1 .
  then have "A1.[1] \<in> set (map (wid \<circ> rid) (remove1 Tn Ts))"
    by (simp only: set_mset_mset)
  then obtain Tm where Tm: "Tm \<in> set (remove1 Tn Ts)" "A1.[1] = wid (rid Tm)"
    by (auto simp del: mset_remove1 set_remove1_eq)
  have TmTs: "Tm \<in> set Ts"
    using Tm(1) by (meson notin_set_remove1)
  have nm: "rid Tn \<noteq> rid Tm"
  proof
    assume "rid Tn = rid Tm"
    then have "Tn = Tm"
      using drid Tn(1) TmTs by (meson distinct_map inj_onD)
    then show False
      using Tm(1) dTs by simp
  qed
  have nlt: "rid Tn < nd" "rid Tm < nd"
    using idsb ridA Tn(1) TmTs by blast+
  have nv: "nat (sint (heap_'' s.[1])) = rid Tn" "nat (sint (A1.[1])) = rid Tm"
    using Tn(2) Tm(2) nat_sint_wid small nlt unfolding H_def by simp_all
  \<comment> \<open>the heap afterwards\<close>
  define Ts' where "Ts' = Node nd Tn Tm # remove1 Tm (remove1 Tn Ts)"
  define H2 where "H2 = Arrays.update (Arrays.update (Arrays.update A1 (hm - 1) (H.[1])) (hm - 2) (A1.[1])) 1 (wid nd)"
  have pos: "hl - 1 < hm - 2" "hm - 1 < 573" "hm - 2 < hm - 1" "Suc 0 < hm - 2" "hm - 2 < 573"
    using hmb hl2 ff(3) by linarith+
  have mH2: "mset (hlist (hl - 1) H2) = mset (map (wid \<circ> rid) Ts')"
  proof -
    have "hlist (hl - 1) (Arrays.update (Arrays.update A1 (hm - 1) (H.[1])) (hm - 2) (A1.[1])) = hlist (hl - 1) A1"
      using pos by (simp add: hlist_beyond)
    moreover have "mset (hlist (hl - 1) (Arrays.update (Arrays.update A1 (hm - 1) (H.[1])) (hm - 2) (A1.[1]))) =
        mset (hlist (hl - 1) (Arrays.update (Arrays.update A1 (hm - 1) (H.[1])) (hm - 2) (A1.[1])))"
      ..
    ultimately show ?thesis
      unfolding H2_def Ts'_def using hlist_top[of "hl - 1" _ "wid nd"] hl2 pos mA1 Tm mset_map_remove1[OF Tm(1), of "wid \<circ> rid"]
        by (simp add: hlist_beyond)
  qed
  have A2': "hperm (hl - 1) (heap_'' t) H2"
    using A2 unfolding H2_def hl_def hm_def H_def .
  have mt: "mset (hlist (hl - 1) (heap_'' t)) = mset (map (wid \<circ> rid) Ts')"
    using hperm_mset[OF A2'] mH2 by simp
  have ht: "heap_'' t.[i] = (if i = hm - 2 then A1.[1] else if i = hm - 1 then H.[1] else H.[i])"
    if "hm - 2 \<le> i" "i < 573" for i
  proof -
    have "heap_'' t.[i] = H2.[i]"
      using hperm_out[OF A2'] that pos by simp
    moreover have "A1.[i] = (Arrays.update H 1 (H.[hl])).[i]" if "hm \<le> i"
      using hperm_out[OF A1[folded hl_def H_def]] \<open>i < 573\<close> that pos by simp
    ultimately show ?thesis
      unfolding H2_def using that pos by auto
  qed
  have hlt: "nat (sint (heap_len_'' t)) = hl - 1" "nat (sint (heap_max_'' t)) = hm - 2"
    using len ff(1,2) hl2 hmb unfolding hl_def hm_def by simp_all
  have Rl': "map (hv t) [hm - 2..<573] = rid Tm # rid Tn # map (hv s) [hm..<573]"
  proof -
    define k where "k = hm - 2"
    have k: "hm = Suc (Suc k)"
      using hmb hl2 unfolding k_def by simp
    have "[hm - 2..<573] = (hm - 2) # (hm - 1) # [hm..<573]"
      using pos unfolding k by (simp add: upt_conv_Cons)
    moreover have "map (hv t) [hm..<573] = map (hv s) [hm..<573]"
    proof (rule map_cong[OF refl])
      fix i
      assume "i \<in> set [hm..<573]"
      then have i: "hm \<le> i" "i < 573"
        by simp_all
      then have "i \<noteq> hm - 2" "i \<noteq> hm - 1" "hm - 2 \<le> i"
        using hmb hl2 by simp_all
      then show "hv t i = hv s i"
        using ht[of i] i unfolding hv_def H_def by simp
    qed
    ultimately show ?thesis
      using ht[of "hm - 2"] ht[of "hm - 1"] pos nv unfolding hv_def H_def by simp
  qed
  have AF: "aforest elems S (Suc nd) Ts' (rid Tm # rid Tn # map (hv s) [hm..<573]) (dad tree t)"
    unfolding Ts'_def
    by (rule aforest_merge[OF ff(8)[folded hm_def] Tn(1) Tm(1)]) (use D nv nlt in auto)
  have Fs: "forest tree elems S (Suc nd) Ts' t"
    unfolding forest_def
  proof (intro conjI)
    show "0 \<le> sint (heap_len_'' t)" "0 \<le> sint (heap_max_'' t)"
      using len ff(1,2) hl2 hmb unfolding hl_def hm_def by simp_all
    show "nat (sint (heap_max_'' t)) + 2 * (Suc nd - elems) = 573"
      using hlt(2) ff(3) af(6) hmb hl2 by simp
    show "card S \<le> 286"
      using ff(4) .
    show "length Ts' = nat (sint (heap_len_'' t))"
    proof -
      have "length (remove1 Tm (remove1 Tn Ts)) = hl - 2"
        using Tn(1) Tm(1) ff(5) by (simp add: length_remove1)
      then show ?thesis
        unfolding Ts'_def hlt using hl2 by simp
    qed
    show "mset (hlist (nat (sint (heap_len_'' t))) (heap_'' t)) = mset (map (wid \<circ> rid) Ts')"
      unfolding hlt by (rule mt)
    show "\<forall>i. nat (sint (heap_max_'' t)) \<le> i \<and> i < 573 \<longrightarrow> 0 \<le> sint (heap_'' t.[i])"
    proof (intro allI impI)
      fix i
      assume i: "nat (sint (heap_max_'' t)) \<le> i \<and> i < 573"
      show "0 \<le> sint (heap_'' t.[i])"
        using ht[of i] i ff(7) Tm(2) Tn(2) sint_wid small nlt unfolding hlt H_def by auto
    qed
    show "aforest elems S (Suc nd) Ts' (map (hv t) [nat (sint (heap_max_'' t))..<573]) (dad tree t)"
      unfolding hlt Rl' by (rule AF)
  qed
  have notin: "wid nd \<notin> set (hlist hl H)"
  proof
    assume "wid nd \<in> set (hlist hl H)"
    then have "wid nd \<in># mset (map (wid \<circ> rid) Ts)"
      using ff(6) by (metis set_mset_mset)
    then obtain T where "T \<in> set Ts" "wid nd = wid (rid T)"
      by auto
    then show False
      using wid_inj[of nd "rid T"] small ndb ridA idsb by fastforce
  qed
  show ?thesis
  proof (intro exI[of _ Ts'] conjI)
    show "forest tree elems S (Suc nd) Ts' t"
      by (rule Fs)
    show "wid nd \<notin> set (hlist (nat (sint (heap_len_'' s))) (heap_'' s))"
      using notin unfolding hl_def H_def .
    show "nat (sint (heap_'' s.[1])) < nd" "nat (sint (A1.[1])) < nd"
      using nlt unfolding nv by simp_all
    show "nat (sint (heap_'' s.[1])) \<noteq> nat (sint (A1.[1]))"
      using nm unfolding nv .
  qed
qed


lemma merge_K:
  fixes s t :: lifted_globals and A1 :: "32 signed word[573]"
  assumes F: "forest tree elems S nd Ts s" and h2: "2 \<le> sint (heap_len_'' s)" and e286: "elems \<le> 286"
    and A1: "hperm (nat (sint (heap_len_'' s)) - 1) A1
      (Arrays.update (heap_'' s) 1 (heap_'' s.[nat (sint (heap_len_'' s))]))"
    and K: "\<And>t Ts'. forest tree elems S (Suc nd) Ts' t \<Longrightarrow> sint (heap_len_'' t) = sint (heap_len_'' s) - 1 \<Longrightarrow>
      mfr tree elems S s t \<Longrightarrow> Kc \<bullet> t \<lbrace>Q\<rbrace>"
    and len: "sint (heap_len_'' t) = sint (heap_len_'' s) - 1" "sint (heap_max_'' t) = sint (heap_max_'' s) - 2"
    and A2: "hperm (nat (sint (heap_len_'' s)) - 1) (heap_'' t)
      (Arrays.update (Arrays.update (Arrays.update A1 (nat (sint (heap_max_'' s)) - 1) (heap_'' s.[1]))
        (nat (sint (heap_max_'' s)) - 2) (A1.[1])) 1 (wid nd))"
    and D: "\<And>x. x < nd \<Longrightarrow> dad tree t x =
      (if x = nat (sint (heap_'' s.[1])) \<or> x = nat (sint (A1.[1])) then nd else dad tree s x)"
    and M: "mfr tree elems S s t"
  shows "Kc \<bullet> t \<lbrace>Q\<rbrace>"
  using forest_merge[OF F h2 e286 len A1 A2 D] K len(1) M by blast

lemma fupdate_index:
  "i < CARD('n::finite) \<Longrightarrow> j < CARD('n) \<Longrightarrow> (fupdate i f (A :: 'a['n])).[j] = (if i = j then f (A.[j]) else A.[j])"
  by (simp add: arr_fupdate_same arr_fupdate_other)

lemma wid_nat: "wid x = word_of_nat x"
  by (simp add: wid_def)

lemma idx_tree:
  assumes "0 \<le> tree" "tree + int x < 991"
  shows "unat (word_of_int tree + word_of_nat x :: 32 signed word) = nat tree + x"
proof -
  have e: "(word_of_int tree + word_of_nat x :: 32 signed word) = of_int (tree + int x)"
    by simp
  show ?thesis
    unfolding e using assms unat_of_int_small[where 'a = "32 signed" and x = "tree + int x"] by (simp add: nat_add_distrib)
qed

lemma unat_scast_nd: "x < 2 ^ 15 \<Longrightarrow> unat (SCAST(32 signed \<rightarrow> 16) (word_of_nat x)) = x"
proof -
  assume a: "x < 2 ^ 15"
  have "sint (word_of_nat x :: 32 signed word) = int x"
    using sint_of_int_small[of "int x"] a by simp
  then have "SCAST(32 signed \<rightarrow> 16) (word_of_nat x) = (word_of_int (int x) :: 16 word)"
    using scast_eq[of "word_of_nat x :: 32 signed word"] by (simp only:)
  then show ?thesis
    using a unat_of_int_small[where 'a = 16 and x = "int x"] by simp
qed

lemma merge_step:
  fixes s :: lifted_globals and tree nd :: int
  assumes F: "forest tree elems S (nat nd) Ts s" and h2: "2 \<le> sint (heap_len_'' s)"
    and nd: "0 \<le> nd" "int elems \<le> nd" and tb: "0 \<le> tree" "tree + 2 * int elems \<le> 992" "elems \<le> 286"
    and K: "\<And>t Ts'. forest tree elems S (Suc (nat nd)) Ts' t \<Longrightarrow> sint (heap_len_'' t) = sint (heap_len_'' s) - 1 \<Longrightarrow>
      mfr tree elems S s t \<Longrightarrow> Kc \<bullet> t \<lbrace>Q\<rbrace>"
  shows "merge_blk tree nd Kc \<bullet> s \<lbrace>Q\<rbrace>"
proof -
  define hl where "hl = nat (sint (heap_len_'' s))"
  define hm where "hm = nat (sint (heap_max_'' s))"
  define H where "H = heap_'' s"
  define n where "n = nat nd"
  note ff = forest_facts[OF F, folded hl_def hm_def H_def n_def]
  note af = aforest_facts[OF ff(8)]
  have hl2: "2 \<le> hl"
    using h2 unfolding hl_def by simp
  have cS: "card S \<le> elems"
  proof -
    have "S \<subseteq> {..<elems}"
      using af(5) by auto
    then show ?thesis
      using card_mono[of "{..<elems}" S] by simp
  qed
  have ndb: "n + hl \<le> 2 * elems" "n < 571"
    using af(6,7) ff(5) cS tb(3) hl2 by linarith+
  have hmb: "2 * hl + 1 \<le> hm" "hm \<le> 573"
    using ff(3,4) af(7) ff(5) by linarith+
  have hlw: "sint (heap_len_'' s) = int hl" "sint (heap_max_'' s) = int hm"
    using ff(1,2) unfolding hl_def hm_def by simp_all
  have tnd: "tree + int n \<le> 990"
    using tb(2) ndb(1) hl2 by linarith
  have roots: "\<forall>w \<in> set (hlist hl H). \<exists>x. w = wid x \<and> x < n \<and> (x < elems \<longrightarrow> x \<in> S)"
  proof
    fix w
    assume "w \<in> set (hlist hl H)"
    then have "w \<in> set (map (wid \<circ> rid) Ts)"
      using ff(6) by (metis set_mset_mset)
    then obtain T where "T \<in> set Ts" "w = wid (rid T)"
      by auto
    moreover have "rid T \<in> set (concat (map ids Ts))"
      using \<open>T \<in> set Ts\<close> rid_in_ids[of T] by auto
    moreover have "set (concat (map ids Ts)) = S \<union> {elems..<n}"
      using af(3,4) set_ids unfolding n_def by auto
    ultimately have r: "rid T \<in> S \<union> {elems..<n}" "w = wid (rid T)"
      by auto
    have "rid T < n"
      using r(1) af(5,6) unfolding n_def by auto
    then show "\<exists>x. w = wid x \<and> x < n \<and> (x < elems \<longrightarrow> x \<in> S)"
      using r by (intro exI[of _ "rid T"]) auto
  qed
  have rootok: "\<exists>x. w = wid x \<and> x < 573 \<and> tree + int x < 991" if wi: "w \<in> set (hlist hl H)" for w
  proof -
    obtain x where "w = wid x" "x < n"
      using bspec[OF roots wi] by blast
    then show ?thesis
      using ndb tnd by fastforce
  qed
  have setH1: "set (hlist (hl - 1) (Arrays.update H 1 (H.[hl]))) \<subseteq> set (hlist hl H)"
  proof -
    have "mset (hlist (hl - 1) (Arrays.update H 1 (H.[hl]))) \<subseteq># mset (hlist hl H)"
      using hlist_pop[of hl H] hl2 hmb by simp
    then show ?thesis
      by (metis set_mset_mono set_mset_mset)
  qed
  have len1: "sint (heap_len_'' s - 1) = int hl - 1"
    using sint_dec[of "heap_len_'' s"] hlw hl2 by simp
  have uhl: "unat (heap_len_'' s) = hl"
    using unat_sint[of "heap_len_'' s"] ff(1) unfolding hl_def by simp
  show ?thesis
    unfolding merge_blk_def
    apply runs_to_vcg
     using sint_lt[of "heap_len_'' s"] apply (simp add: INT_MAX_def)
    apply (rule runs_to_weaken[OF pqdownheap'_correct[where k = 1]])
         apply (rule tb(1))
        apply simp
       using len1 hl2 apply simp
      using len1 hmb hl2 apply simp
     apply (simp add: len1 uhl)
     apply (rule hp_ok_ids)
     using rootok setH1 hl2 unfolding H_def apply (simp add: nat_diff_distrib) apply fastforce
    apply clarsimp
    subgoal premises pA for A1
    proof -
      have hA1: "hperm (hl - 1) A1 (Arrays.update H 1 (H.[hl]))"
        using pA len1 uhl hl2 unfolding H_def by (simp add: nat_diff_distrib)
      have h1in: "H.[1] \<in> set (hlist hl H)"
        using hd_in_hlist[of hl H] hl2 by simp
      obtain xn where xn: "H.[1] = wid xn" "xn < n" and xnS: "xn < elems \<longrightarrow> xn \<in> S"
        using bspec[OF roots h1in] by blast
      have "A1.[1] \<in> set (hlist (hl - 1) A1)"
        using hd_in_hlist[of "hl - 1" A1] hl2 by simp
      also have "set (hlist (hl - 1) A1) = set (hlist (hl - 1) (Arrays.update H 1 (H.[hl])))"
        using hperm_mset[OF hA1] by (metis set_mset_mset)
      finally have a1in: "A1.[1] \<in> set (hlist hl H)"
        using setH1 by blast
      obtain xm where xm: "A1.[1] = wid xm" "xm < n" and xmS: "xm < elems \<longrightarrow> xm \<in> S"
        using bspec[OF roots a1in] by blast
      have sx: "sint (H.[1]) = int xn" "sint (A1.[1]) = int xm"
        using xn xm sint_wid ndb by simp_all
      have hm1: "sint (heap_max_'' s - 1) = int hm - 1"
        using sint_dec[of "heap_max_'' s"] hlw hmb hl2 by simp
      have hm2: "sint (0xFFFFFFFE + heap_max_'' s) = int hm - 2"
      proof -
        have "sint (heap_max_'' s + word_of_int (- 2)) = sint (heap_max_'' s) + - 2"
          by (rule sint_add_small) (use hlw hmb hl2 sint_lt[of "heap_max_'' s"] in simp_all)
        moreover have "heap_max_'' s + word_of_int (- 2) = 0xFFFFFFFE + heap_max_'' s"
          by simp
        ultimately show ?thesis
          using hlw by (simp add: add.commute)
      qed
      have uhm: "unat (heap_max_'' s - 1) = hm - 1" "unat (0xFFFFFFFE + heap_max_'' s) = hm - 2"
        using unat_sint[of "heap_max_'' s - 1"] unat_sint[of "0xFFFFFFFE + heap_max_'' s"] hm1 hm2 hmb hl2 by simp_all
      have ndn: "nd = int n"
        using nd unfolding n_def by simp
      have fq: "uint (w :: 16 word) < 65536" for w
        using uint_lt2p[of w] by simp
      have dq: "uint (w :: 8 word) < 256" for w
        using uint_lt2p[of w] by simp
      have hp2: "hp_ok tree (hl - 1) (Arrays.update (Arrays.update (Arrays.update A1 (hm - Suc 0) (wid xn))
          (hm - 2) (wid xm)) (Suc 0) (word_of_nat n))"
      proof (rule hp_ok_ids)
        have "set (hlist (hl - 1) (Arrays.update (Arrays.update (Arrays.update A1 (hm - Suc 0) (wid xn))
            (hm - 2) (wid xm)) (Suc 0) (word_of_nat n))) \<subseteq> insert (word_of_nat n) (set (hlist (hl - 1) A1))"
        proof -
          have b: "hlist (hl - 1) (Arrays.update (Arrays.update A1 (hm - Suc 0) (wid xn)) (hm - 2) (wid xm)) =
              hlist (hl - 1) A1"
            using hmb hl2 by (simp add: hlist_beyond)
          have "mset (hlist (hl - 1) (Arrays.update (Arrays.update (Arrays.update A1 (hm - Suc 0) (wid xn))
              (hm - 2) (wid xm)) (Suc 0) (word_of_nat n))) =
              add_mset (word_of_nat n) (mset (hlist (hl - 1) A1) - {#A1.[1]#})"
            using hlist_top[of "hl - 1" "Arrays.update (Arrays.update A1 (hm - Suc 0) (wid xn)) (hm - 2) (wid xm)"
                "word_of_nat n"] hmb hl2 b by simp
          then show ?thesis
            by (metis in_diffD insert_iff set_mset_add_mset_insert set_mset_mset subsetI)
        qed
        moreover have "set (hlist (hl - 1) A1) \<subseteq> set (hlist hl H)"
          using hperm_mset[OF hA1] setH1 by (metis set_mset_mset)
        ultimately show "\<forall>w \<in> set (hlist (hl - 1) (Arrays.update (Arrays.update (Arrays.update A1 (hm - Suc 0) (wid xn))
            (hm - 2) (wid xm)) (Suc 0) (word_of_nat n))). \<exists>x. w = wid x \<and> x < 573 \<and> tree + int x < 991"
          using rootok ndb tnd by (fastforce simp: wid_def)
      qed
      have ix: "unat (word_of_int tree + word_of_nat x :: 32 signed word) = nat tree + x" if "x < n" for x
        using idx_tree[of tree x] tb(1) tnd that by simp
      have arr: "Arrays.update (Arrays.update (Arrays.update A1 (hm - Suc 0) (word_of_nat xn)) (hm - 2) (word_of_nat xm))
          (Suc 0) (word_of_nat n) =
        Arrays.update (Arrays.update (Arrays.update A1 (Suc 0) (word_of_nat n)) (hm - Suc 0) (word_of_nat xn))
          (hm - 2) (word_of_nat xm)"
      proof -
        have d: "Suc 0 \<noteq> hm - Suc 0" "Suc 0 \<noteq> hm - 2" "hm - 2 \<noteq> hm - Suc 0"
          using hmb hl2 by linarith+
        show ?thesis
          by (simp add: cart_eq index_update index_update2 d)
      qed
      have bnd: "nat tree + n < 991"
        using tnd tb(1) by linarith
      have ixn: "unat (word_of_int tree + word_of_nat n :: 32 signed word) = nat tree + n"
        using idx_tree[of tree n] tb(1) tnd by simp
      show ?thesis
        apply runs_to_vcg
        using hlw hm1 hm2 uhm sx xn xm ndb tnd tb hmb hl2 fq dq unfolding H_def ndn
                                  apply (simp_all (no_asm_simp) add: word_sless_alt word_sle_eq INT_MAX_def u16_sum u16_sum' u8_lt)
                 apply (simp_all add: word_sless_alt word_sle_eq INT_MAX_def u16_sum u16_sum' u8_lt)
        subgoal
          apply (rule runs_to_weaken[OF pqdownheap'_correct[where k = 1]])
               apply (rule tb(1))
              apply simp
             using len1 hl2 apply simp
            using len1 hmb hl2 apply simp
           using hp2 len1 hl2 apply (simp add: comp_def nat_diff_distrib)
          apply clarsimp
          subgoal premises pB for A2
            apply (rule merge_K[OF F h2 tb(3) hA1[unfolded hl_def H_def]])
                 apply (rule K, assumption+)
            subgoal using len1 hlw by simp
            subgoal using hm2 hlw by (simp add: comp_def)
            subgoal using pB xn xm hlw len1 hl2 arr unfolding H_def n_def[symmetric]
              by (simp add: comp_def wid_nat nat_diff_distrib)
            subgoal for x
              using ix[of x] ix[of xm] ix[of xn] ixn xn xm sx ndb bnd unfolding dad_def H_def n_def[symmetric]
              by (auto simp: comp_def fupdate_index wid_nat unat_scast_nd)
            subgoal
            proof -
              have xb: "nat tree + xn < 991" "nat tree + xm < 991"
                using xn(2) xm(2) bnd unfolding n_def by linarith+
              have fi: "nat tree + i < 991" "nat tree + i \<noteq> nat tree + nat nd" if "i < elems" for i
                using that nd tb by linarith+
              have xnd: "nat tree + nat nd < 991"
                using tnd tb(1) nd(1) unfolding n_def by linarith
              show ?thesis
                unfolding mfr_def
                apply (intro conjI)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm ndb bnd hl2 unfolding mf_erase_def
                  by (auto simp: comp_def fupdate_index wid_nat cart_eq)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm ndb bnd hl2
                  by (auto simp: comp_def fupdate_index wid_nat cart_eq)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm xb fi xnd unfolding n_def
                  by (auto simp: comp_def fupdate_index wid_nat)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm xb fi xnd xnS xmS unfolding n_def
                  by (auto simp: comp_def fupdate_index wid_nat)
                done
            qed
            done
          done
        subgoal
          apply (rule runs_to_weaken[OF pqdownheap'_correct[where k = 1]])
               apply (rule tb(1))
              apply simp
             using len1 hl2 apply simp
            using len1 hmb hl2 apply simp
           using hp2 len1 hl2 apply (simp add: comp_def nat_diff_distrib)
          apply clarsimp
          subgoal premises pB for A2
            apply (rule merge_K[OF F h2 tb(3) hA1[unfolded hl_def H_def]])
                 apply (rule K, assumption+)
            subgoal using len1 hlw by simp
            subgoal using hm2 hlw by (simp add: comp_def)
            subgoal using pB xn xm hlw len1 hl2 arr unfolding H_def n_def[symmetric]
              by (simp add: comp_def wid_nat nat_diff_distrib)
            subgoal for x
              using ix[of x] ix[of xm] ix[of xn] ixn xn xm sx ndb bnd unfolding dad_def H_def n_def[symmetric]
              by (auto simp: comp_def fupdate_index wid_nat unat_scast_nd)
            subgoal
            proof -
              have xb: "nat tree + xn < 991" "nat tree + xm < 991"
                using xn(2) xm(2) bnd unfolding n_def by linarith+
              have fi: "nat tree + i < 991" "nat tree + i \<noteq> nat tree + nat nd" if "i < elems" for i
                using that nd tb by linarith+
              have xnd: "nat tree + nat nd < 991"
                using tnd tb(1) nd(1) unfolding n_def by linarith
              show ?thesis
                unfolding mfr_def
                apply (intro conjI)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm ndb bnd hl2 unfolding mf_erase_def
                  by (auto simp: comp_def fupdate_index wid_nat cart_eq)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm ndb bnd hl2
                  by (auto simp: comp_def fupdate_index wid_nat cart_eq)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm xb fi xnd unfolding n_def
                  by (auto simp: comp_def fupdate_index wid_nat)
                subgoal
                  using ix[of xm] ix[of xn] ixn xn xm xb fi xnd xnS xmS unfolding n_def
                  by (auto simp: comp_def fupdate_index wid_nat)
                done
            qed
            done
          done
        done
    qed
    done
qed

end

end
