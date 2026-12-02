theory Zip_Tree_Codes
  imports Zip_Gen_Bitlen
begin

lemma sum_S_kraft:
  fixes L :: "nat \<Rightarrow> nat"
  assumes fin: "finite S" and L: "\<forall>x \<in> S. 1 \<le> L x \<and> L x \<le> mx"
    and ks: "ksum mx (\<lambda>b. card {x \<in> S. L x = b}) = 2 ^ (mx + 1)"
  shows "(\<Sum>x \<in> S. 2 ^ (mx - L x) :: nat) = 2 ^ mx"
proof -
  define xs where "xs = sorted_list_of_set S"
  have dx: "distinct xs" and sx: "set xs = S"
    unfolding xs_def using fin by simp_all
  have "(\<Sum>p\<leftarrow>xs. (\<lambda>b. 2 ^ (mx + 1 - b) :: nat) (L p)) = (\<Sum>b\<le>mx. length (filter (\<lambda>p. L p = b) xs) * 2 ^ (mx + 1 - b))"
    by (rule sum_by_val) (use L sx in auto)
  moreover have "length (filter (\<lambda>p. L p = b) xs) = card {x \<in> S. L x = b}" for b
    using length_filter_distinct[OF dx] sx by simp
  moreover have "(\<Sum>p\<leftarrow>xs. (\<lambda>b. 2 ^ (mx + 1 - b) :: nat) (L p)) = (\<Sum>x \<in> S. 2 ^ (mx + 1 - L x))"
    using sum_list_distinct_conv_sum_set[OF dx] sx by simp
  ultimately have a: "(\<Sum>x \<in> S. 2 ^ (mx + 1 - L x) :: nat) = 2 ^ (mx + 1)"
    using ks unfolding ksum_def by simp
  have "(\<Sum>x \<in> S. 2 ^ (mx + 1 - L x) :: nat) = (\<Sum>x \<in> S. 2 * 2 ^ (mx - L x))"
  proof (rule sum.cong)
    fix x
    assume "x \<in> S"
    then have "mx + 1 - L x = Suc (mx - L x)"
      using L by auto
    then show "(2 :: nat) ^ (mx + 1 - L x) = 2 * 2 ^ (mx - L x)"
      by simp
  qed simp
  then show ?thesis
    using a by (simp add: sum_distrib_left[symmetric])
qed

context gzip_core_global_addresses
begin

lemma gbl_codes_pre:
  fixes s u t :: lifted_globals and tr :: int and mx :: nat and ls :: "nat list"
  assumes ok: "descs_ok s" "0 \<le> d" "d < 3" and bp: "bt_post s d mxc u" and G: "gbl_post s d mxc u t"
    and tr_def: "tr = sint (dyn_tree_C (descs_'' s.[nat d]))" and mx_def: "mx = nat (sint (max_length_C (descs_'' s.[nat d])))"
    and ls_def: "ls = map (\<lambda>k. unat (len_C (trees_'' t.[nat tr + k]))) [0..<Suc (nat mxc)]"
  shows "0 \<le> tr" "0 \<le> mxc" "tr + mxc < 991" "\<forall>x \<in> set ls. x \<le> mx" "mx \<le> 15" "kraft mx ls = 2 ^ mx" "kraft_ok ls"
    "\<forall>b \<le> 15. unat (bl_count_'' t.[b]) = bl_count ls b"
    "\<forall>k \<le> nat mxc. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> ls ! k \<noteq> 0"
proof -
  define D where "D = descs_'' s.[nat d]"
  define E where "E = sint (elems_C D)"
  note df = desc_facts[OF ok, folded D_def, folded tr_def[unfolded D_def[symmetric]] E_def]
  have mE: "0 \<le> mxc" "mxc < E"
    using bp unfolding bt_post_def Let_def D_def[symmetric] tr_def[symmetric, unfolded D_def[symmetric]] E_def[symmetric]
    by simp_all
  obtain S nd T where A: "aforest (nat E) S nd [T] (map (hv u) [Suc (nat (sint (heap_max_'' u)))..<573]) (dad tr u)"
      "nat mxc \<in> S" "\<forall>x \<in> S. x \<le> nat mxc" "\<forall>k < nat E. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> k \<in> S"
      "\<forall>k < nat E. k \<notin> S \<longrightarrow> len_C (trees_'' u.[nat tr + k]) = 0" "gb_post tr mx S T u t"
    using G unfolding gbl_post_def Let_def D_def[symmetric] tr_def[symmetric, unfolded D_def[symmetric]]
      E_def[symmetric] mx_def[symmetric, unfolded D_def[symmetric]] by blast
  note af = aforest_facts[OF A(1)]
  note Gp = A(6)[unfolded gb_post_def]
  have Gfr: "\<forall>i < 991. i \<notin> (\<lambda>x. nat tr + x) ` set (ids T) \<longrightarrow> len_C (trees_'' t.[i]) = len_C (trees_'' u.[i])"
    using Gp by (elim conjE) assumption
  have Glen: "\<forall>x \<in> S. 1 \<le> lenf tr t x \<and> lenf tr t x \<le> mx"
    using Gp by (elim conjE) assumption
  have Gbl: "\<forall>b < 16. unat (bl_count_'' t.[b]) = card {x \<in> S. lenf tr t x = b}"
    using Gp by (elim conjE) assumption
  have Gks: "ksum mx (\<lambda>b. card {x \<in> S. lenf tr t x = b}) = 2 ^ (mx + 1)"
    using Gp by (elim conjE) assumption
  have Sl: "set (lids T) = S" and nl: "set (nids T) = {nat E..<nd}"
    using af(3,4) by simp_all
  have fin: "finite S"
    using Sl by auto
  have SM: "S \<subseteq> {..nat mxc}"
    using A(3) by auto
  have mEn: "nat mxc < nat E"
    using mE by simp
  define L where "L k = lenf tr t k" for k
  have lsn: "ls ! k = L k" if "k \<le> nat mxc" for k
    unfolding ls_def L_def lenf_def using that by (simp del: upt_Suc)
  have len_ls: "length ls = Suc (nat mxc)"
    unfolding ls_def by simp
  have Lz: "L k = 0" if "k \<le> nat mxc" "k \<notin> S" for k
  proof -
    have kE: "k < nat E"
      using le_less_trans[OF that(1) mEn] .
    have "k \<notin> set (ids T)"
      using that(2) kE Sl nl ids_split[of T] by auto
    then have ni: "nat tr + k \<notin> (\<lambda>x. nat tr + x) ` set (ids T)"
      by auto
    have kb: "nat tr + k < 991"
      using kE df(1,2) by linarith
    show ?thesis
      unfolding L_def lenf_def using Gfr kb ni A(5) kE that(2) by simp
  qed
  show "0 \<le> tr"
    using df(1) unfolding D_def tr_def by simp
  show "0 \<le> mxc"
    by (rule mE(1))
  show "tr + mxc < 991"
    using df(1,2) mE unfolding D_def tr_def by simp
  show m15: "mx \<le> 15"
    using df(6) unfolding mx_def D_def by simp
  show lsle: "\<forall>x \<in> set ls. x \<le> mx"
  proof
    fix x
    assume "x \<in> set ls"
    then obtain k where k0: "k < length ls" "x = ls ! k"
      by (auto simp: in_set_conv_nth)
    then have k: "k \<le> nat mxc" "x = ls ! k"
      using len_ls by simp_all
    show "x \<le> mx"
      using k lsn Lz[of k] Glen unfolding L_def by (cases "k \<in> S") auto
  qed
  have ks: "kraft mx ls = (\<Sum>x \<in> S. 2 ^ (mx - L x))"
  proof -
    have "kraft mx ls = (\<Sum>k\<leftarrow>[0..<Suc (nat mxc)]. if L k = 0 then 0 else 2 ^ (mx - L k))"
      unfolding kraft_def ls_def L_def lenf_def by (simp add: comp_def del: upt_Suc)
    also have "\<dots> = (\<Sum>k \<in> {0..<Suc (nat mxc)}. if L k = 0 then 0 else 2 ^ (mx - L k))"
      by (simp add: sum_set_upt_conv_sum_list_nat[symmetric] del: upt_Suc)
    also have "\<dots> = (\<Sum>k \<in> S. if L k = 0 then 0 else 2 ^ (mx - L k))"
    proof (rule sum.mono_neutral_right)
      show "S \<subseteq> {0..<Suc (nat mxc)}"
        using SM by auto
      show "\<forall>k \<in> {0..<Suc (nat mxc)} - S. (if L k = 0 then 0 else 2 ^ (mx - L k)) = 0"
        using Lz by auto
    qed simp
    also have "\<dots> = (\<Sum>k \<in> S. 2 ^ (mx - L k))"
      using Glen unfolding L_def by (intro sum.cong) auto
    finally show ?thesis .
  qed
  show km: "kraft mx ls = 2 ^ mx"
    unfolding ks L_def by (rule sum_S_kraft[OF fin Glen Gks])
  show "kraft_ok ls"
    by (rule kraft_okI[OF lsle]) (simp add: km)
  show "\<forall>b \<le> 15. unat (bl_count_'' t.[b]) = bl_count ls b"
  proof (intro allI impI)
    fix b :: nat
    assume b: "b \<le> 15"
    show "unat (bl_count_'' t.[b]) = bl_count ls b"
    proof (cases "b = 0")
      case True
      have e: "{x \<in> S. lenf tr t x = 0} = {}"
        using Glen by auto
      have "unat (bl_count_'' t.[0]) = 0"
        using Gbl[rule_format, of 0] unfolding e by simp
      then show ?thesis
        using True by (simp add: bl_count_def)
    next
      case False
      have "count_list ls b = length (filter (\<lambda>i. ls ! i = b) [0..<length ls])"
        by (rule length_filter_nth_eq_count[symmetric])
      also have "\<dots> = card {i \<in> {0..<Suc (nat mxc)}. ls ! i = b}"
        unfolding len_ls using length_filter_distinct[of "[0..<Suc (nat mxc)]"] by (simp del: upt_Suc)
      also have "{i \<in> {0..<Suc (nat mxc)}. ls ! i = b} = {x \<in> S. lenf tr t x = b}"
      proof (rule set_eqI)
        fix i
        show "i \<in> {i \<in> {0..<Suc (nat mxc)}. ls ! i = b} \<longleftrightarrow> i \<in> {x \<in> S. lenf tr t x = b}"
          using lsn[of i] Lz[of i] SM False unfolding L_def by (cases "i \<in> S") auto
      qed
      finally show ?thesis
        using Gbl b False by (simp add: bl_count_def)
    qed
  qed
  show "\<forall>k \<le> nat mxc. freq_C (trees_'' s.[nat tr + k]) \<noteq> 0 \<longrightarrow> ls ! k \<noteq> 0"
  proof (intro allI impI)
    fix k
    assume k: "k \<le> nat mxc" "freq_C (trees_'' s.[nat tr + k]) \<noteq> 0"
    then have "k \<in> S"
      using A(4) le_less_trans[OF k(1) mEn] by simp
    then show "ls ! k \<noteq> 0"
      using lsn[OF k(1)] Glen unfolding L_def by fastforce
  qed
qed

definition codes_post :: "int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "codes_post tr mxc t t' \<longleftrightarrow> (let ls = map (\<lambda>k. unat (len_C (trees_'' t.[nat tr + k]))) [0..<Suc (nat mxc)] in
     \<exists>tr'. t' = trees_''_update (\<lambda>_. tr') t \<and>
       (\<forall>i < 991. code_C_update (\<lambda>_. 0) (tr'.[i]) = code_C_update (\<lambda>_. 0) (trees_'' t.[i])) \<and>
       (\<forall>i < 991. (i < nat tr \<or> nat tr + nat mxc < i) \<longrightarrow> tr'.[i] = trees_'' t.[i]) \<and>
       (\<forall>k \<le> nat mxc. ls ! k \<noteq> 0 \<longrightarrow> code_ok ls k (code_C (tr'.[nat tr + k]))))"

theorem bt_tail_correct:
  fixes s u :: lifted_globals
  assumes ok: "descs_ok s" "0 \<le> d" "d < 3" and bp: "bt_post s d mxc u" and et: "etabs_ok s" and so: "static_ok s"
  shows "bt_tail d (sint (dyn_tree_C (descs_'' s.[nat d]))) mxc \<bullet> u
    \<lbrace>\<lambda>r t'. r = Result () \<and> (\<exists>t. gbl_post s d mxc u t \<and> codes_post (sint (dyn_tree_C (descs_'' s.[nat d]))) mxc t t') \<and>
      gbl_bnd s d t'\<rbrace>"
  unfolding bt_tail_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF gen_bitlen'_correct[OF ok bp et so]])
  subgoal premises p for r t
  proof -
    have r: "r = Result ()" and G: "gbl_post s d mxc u t" and Bn: "gbl_bnd s d t"
      using p by simp_all
    note C = gbl_codes_pre[OF ok bp G refl refl refl]
    have l15: "\<forall>x \<in> set (map (\<lambda>k. unat (len_C (trees_'' t.[nat (sint (dyn_tree_C (descs_'' s.[nat d]))) + k]))) [0..<Suc (nat mxc)]). x \<le> 15"
      using C(4,5) by fastforce
    show ?thesis
      unfolding r
      apply simp
      apply (rule runs_to_weaken[OF gen_codes'_correct[OF C(1,2,3) refl l15 C(7,8)]])
      subgoal premises q for r' t'
      proof -
        obtain trs where e: "t' = trees_''_update (\<lambda>_. trs) t"
          using q by blast
        have "gbl_bnd s d t'"
          using Bn unfolding e gbl_bnd_def Let_def by simp
        then show ?thesis
          using G q unfolding codes_post_def Let_def by blast
      qed
      done
  qed
  done

theorem build_tree'_full:
  fixes s :: lifted_globals
  assumes ok: "descs_ok s" "0 \<le> d" "d < 3" and et: "etabs_ok s" and so: "static_ok s"
  shows "build_tree' d \<bullet> s \<lbrace>\<lambda>r t'. r = Result () \<and> (\<exists>mxc u t. bt_post s d mxc u \<and> gbl_post s d mxc u t \<and>
    codes_post (sint (dyn_tree_C (descs_'' s.[nat d]))) mxc t t') \<and> gbl_bnd s d t'\<rbrace>"
  apply (rule build_tree'_correct[OF ok])
  subgoal premises p for u mxc
    by (rule runs_to_weaken[OF bt_tail_correct[OF ok p et so]]) (use p in blast)
  done

end

end
