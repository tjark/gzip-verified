theory Unzip_Total_Decode
  imports Unzip_Inflate_Block Unzip_Huft_Prologue Huft_Total
begin

section \<open>Table lookups that reach an invalid code\<close>

context gzip_all_global_addresses
begin

lemma walk99_SucE:
  assumes "walk99 f P t l S i"
  obtains f0 e b n t' where "f = Suc f0" "l \<le> 16" "P (t + sbits S i l) = Some (e, b, n, t')" "b \<le> l"
    "l \<le> b + 8" "16 < e" "e = 99 \<or> (e \<le> 32 \<and> walk99 f0 P t' (e - 16) S (i + b))"
proof (cases f)
  case 0
  then show ?thesis using assms by simp
next
  case (Suc f0)
  show ?thesis
  proof (cases "P (t + sbits S i l)")
    case None
    then show ?thesis using assms Suc by simp
  next
    case (Some x)
    obtain e b n t' where x: "x = (e, b, n, t')"
      by (cases x)
    show ?thesis
      using assms Suc Some x by (intro that[of f0 e b n t']) (simp_all split: if_splits)
  qed
qed

lemma lookupl99:
  assumes ok: "dec_oklr cs j b k u" and pu: "pool_of u = P" and Lk: "L \<le> unat k"
    and wk: "walk99 f P ta L (pbit cs) j" and tw: "unat (tw :: 32 word) = ta"
  obtains f0 I e1 b1 n1 t2 where "f = Suc f0" "L \<le> 16"
    "tw + (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = of_nat I"
    "uint (of_nat I :: 32 word) = int I" "unat (of_nat I :: 32 word) = I"
    "P I = Some (e1, b1, n1, t2)" "b1 \<le> L" "L \<le> b1 + 8" "16 < e1"
    "e1 = 99 \<or> (e1 \<le> 32 \<and> walk99 f0 P t2 (e1 - 16) (pbit cs) (j + b1))"
proof -
  obtain f0 e1 b1 n1 t2 where f: "f = Suc f0" and L: "L \<le> 16"
    and p1: "P (ta + sbits (pbit cs) j L) = Some (e1, b1, n1, t2)" and b1: "b1 \<le> L" and b8: "L \<le> b1 + 8"
    and e16: "16 < e1" and nd: "e1 = 99 \<or> (e1 \<le> 32 \<and> walk99 f0 P t2 (e1 - 16) (pbit cs) (j + b1))"
    by (rule walk99_SucE[OF wk]) blast
  define I where "I = ta + sbits (pbit cs) j L"
  have lt: "I < 0x4000"
    using pool_ofD(1)[of u I] p1 pu by (simp add: I_def)
  have r: "unat (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = sbits (pbit cs) j L"
    by (rule read_bitsl[OF ok Lk L])
  have u: "unat (tw + (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))) = I"
    using lt r tw by (simp add: I_def unat_add_lem[THEN iffD1])
  have un: "unat (of_nat I :: 32 word) = I"
    using lt by (simp add: unat_of_nat_eq)
  show ?thesis
  proof (rule that[OF f L _ _ un _ b1 b8 e16 nd])
    show "tw + (u32_of_ulg b AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = of_nat I"
      using u by (metis word_unat.Rep_inverse)
    show "uint (of_nat I :: 32 word) = int I"
      using un by (metis uint_nat)
    show "P I = Some (e1, b1, n1, t2)"
      using p1 by (simp add: I_def)
  qed
qed

text \<open>The invariant of the \<open>do \<dots> while\<close> loop on the way to an invalid code.\<close>

definition dec_inv99 :: "byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow>
    ulg \<times> 32 word \<times> 32 word \<times> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_inv99 obs cs os w s fu v u \<longleftrightarrow> (case v of (b, e, k, t) \<Rightarrow> \<exists>j bb n t1.
     dec_statelr cs obs j os b k w u \<and> la (7 + bb) k u \<and> doe u = doe s \<and>
     pool_of s (unat t) = Some (unat e, bb, n, t1) \<and> bb \<le> unat k \<and> 16 < unat e \<and>
     (unat e = 99 \<or> (unat e \<le> 32 \<and> walk99 fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb))))"

lemma dec_inv99E:
  assumes "dec_inv99 obs cs os w s fu (b, e, k, t) u"
  obtains j bb n t1 where "dec_statelr cs obs j os b k w u" "la (7 + bb) k u" "doe u = doe s"
    "pool_of s (unat t) = Some (unat e, bb, n, t1)" "bb \<le> unat k" "16 < unat e"
    "unat e = 99 \<or> (unat e \<le> 32 \<and> walk99 fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb))"
  using assms unfolding dec_inv99_def by auto

lemma dec_inv99_gt: "dec_inv99 obs cs os w s fu (b, e, k, t) u \<Longrightarrow> 0x10 < e"
  by (erule dec_inv99E) (simp add: word_less_nat_alt)

lemma dec_inv99_valid:
  assumes inv: "dec_inv99 obs cs os w s fu (b, e, k, t) u"
  shows "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t)"
proof -
  obtain j bb n t1 where de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)"
    by (rule dec_inv99E[OF inv])
  have "pool_of u (unat t) = Some (unat e, bb, n, t1)"
    using ps pool_of_doe[OF de] by simp
  then show ?thesis
    unfolding uint_nat[of t] by (rule pool_ofD(2))
qed

lemma DWr_step99:
  assumes inv: "dec_inv99 obs cs os w s fu (b, e, k, t) u" and n99: "e \<noteq> 0x63"
  shows "DWr w b e k t \<bullet> u \<lbrace>\<lambda>r u'. \<exists>v fu'. r = Result v \<and> fu = Suc fu' \<and> dec_inv99 obs cs os w s fu' v u'\<rbrace>"
proof -
  obtain j bb n t1 where st: "dec_statelr cs obs j os b k w u" and lst: "la (7 + bb) k u"
    and de: "doe u = doe s" and ps: "pool_of s (unat t) = Some (unat e, bb, n, t1)" and bk: "bb \<le> unat k"
    and c': "16 < unat e"
    and nd: "unat e = 99 \<or> (unat e \<le> 32 \<and> walk99 fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb))"
    by (rule dec_inv99E[OF inv])
  have "unat e \<noteq> 99"
  proof
    assume "unat e = 99"
    then have "e = 0x63"
      by (intro word_unat_eq_iff[THEN iffD2]) simp
    then show False
      using n99 by simp
  qed
  then have e32: "unat e \<le> 32" and wk: "walk99 fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + bb)"
    using nd by simp_all
  have pu: "pool_of u = pool_of s"
    by (rule pool_of_doe[OF de])
  have pu0: "pool_of u (unat t) = Some (unat e, bb, n, t1)"
    using ps pu by simp
  note D = dump_entry[OF st lst pu0 bk]
  have eu: "unat (e - 0x10) = unat e - 16"
    by (rule unat_sub16[OF c'])
  have el: "e - 0x10 \<le> 16"
    using eu e32 by (simp add: word_le_nat_alt)
  show ?thesis
    unfolding DWr_def
    apply runs_to_vcg
    subgoal by (rule D(1))
    apply (rule runs_to_weaken[OF NB_full[OF D(3)[unfolded dec_statel_r, THEN conjunct1]
          D(3)[unfolded dec_statel_r, THEN conjunct2] el]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: case_exception_or_result_Result prod.case)
    subgoal premises p for r u2 b2 k2
    proof -
      have st2: "dec_statelr cs obs (j + bb) os b2 k2 w u2" and ek: "e - 0x10 \<le> k2"
        and de2: "doe u2 = doe u"
        and la2: "la (max 7 (unat (e - 0x10) - 1)) k2 u2"
        using p by simp_all
      have pu2: "pool_of u2 = pool_of s"
        using pool_of_doe[OF de2] pu by simp
      have pu20: "pool_of u2 (unat t) = Some (unat e, bb, n, t1)"
        using ps pu2 by simp
      have ht2: "unat (UCAST(16 \<rightarrow> 32) (t_C (hp u2 t))) = t1"
        unfolding uint_nat[of t] unat_ucast16 by (rule pool_ofD(6)[OF pu20])
      have ok2: "dec_oklr cs (j + bb) b2 k2 u2"
        using st2 by (simp add: dec_statelr_def)
      have Lk: "unat e - 16 \<le> unat k2"
        using ek eu by (simp add: word_le_nat_alt)
      obtain f0 I e1 b1 n1 t2 where f: "fu = Suc f0"
        and I: "UCAST(16 \<rightarrow> 32) (t_C (hp u2 t)) + (u32_of_ulg b2 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e - 16])) = of_nat I"
        and Iu: "uint (of_nat I :: 32 word) = int I" and In: "unat (of_nat I :: 32 word) = I"
        and pI: "pool_of s I = Some (e1, b1, n1, t2)" and b1: "b1 \<le> unat e - 16" and b18: "unat e - 16 \<le> b1 + 8"
        and e1: "16 < e1" and nd1: "e1 = 99 \<or> (e1 \<le> 32 \<and> walk99 f0 (pool_of s) t2 (e1 - 16) (pbit cs) (j + bb + b1))"
        by (rule lookupl99[OF ok2 pu2 Lk wk ht2]) blast
      have pI2: "pool_of u2 I = Some (e1, b1, n1, t2)"
        using pI pu2 by simp
      have vI: "IS_VALID(huft_C) u2 (huft_pool_'' u2 +\<^sub>p int I)"
        by (rule pool_ofD(2)[OF pI2])
      have eI: "unat (UCAST(8 \<rightarrow> 32) (e_C (hp u2 (of_nat I)))) = e1"
        using pool_ofD(3)[OF pI2] Iu by (simp add: unat_ucast8)
      have vt: "IS_VALID(huft_C) u2 (huft_pool_'' u2 +\<^sub>p uint t)"
        unfolding uint_nat[of t] by (rule pool_ofD(2)[OF pu20])
      have laI: "la (7 + b1) k2 u2"
        using la_mono[OF la2] eu b18 by simp
      have inv2: "dec_inv99 obs cs os w s f0 (b2, UCAST(8 \<rightarrow> 32) (e_C (hp u2 (of_nat I))), k2, of_nat I) u2"
        unfolding dec_inv99_def
        using st2 laI de2 de pI In eI b1 Lk e1 nd1 pu by auto
      show ?thesis
        apply runs_to_vcg
        subgoal using el by (simp add: word_less_nat_alt word_le_nat_alt)
        subgoal by (rule vt)
        apply (simp_all only: eu I)
        subgoal using vI Iu by simp
        subgoal by (intro exI[of _ f0] conjI f inv2)
        done
    qed
    done
qed

lemma DW_step99:
  assumes inv: "dec_inv99 obs cs os w s fu v u"
  shows "DW w v \<bullet> u \<lbrace>\<lambda>r u'. r = Exn (Inl 1) \<or> (\<exists>fu'. (\<exists>v'. r = Result v' \<and> dec_inv99 obs cs os w s fu' v' u') \<and> fu' < fu)\<rbrace>"
proof -
  obtain b e k t where v: "v = (b, e, k, t)"
    by (cases v) auto
  have inv': "dec_inv99 obs cs os w s fu (b, e, k, t) u"
    using inv v by simp
  show ?thesis
    unfolding v DW_eq
    apply runs_to_vcg
    subgoal using dec_inv99_valid[OF inv'] by simp
    subgoal premises n
      apply (rule runs_to_weaken[OF DWr_step99[OF inv' n]])
      apply (elim exE conjE)
      apply hypsubst
      apply simp
      apply blast
      done
    done
qed

theorem DEC_walk99:
  assumes st: "dec_statel cs obs i os b k w s" and bl: "0 \<le> bl" "bl \<le> 16"
    and wk: "walk99 f (pool_of s) (unat tz0) (nat bl) (pbit cs) i"
  shows "DEC tz0 bl w b k \<bullet> s \<lbrace>\<lambda>r u. r = Exn (Inl 1)\<rbrace>"
proof -
  have lw: "unat (word_of_int bl :: 32 word) = nat bl"
    using bl by (intro unat_word_of_int_small) simp_all
  have wl: "word_of_int bl \<le> (16 :: 32 word)"
    using lw bl by (simp add: word_le_nat_alt)
  show ?thesis
    unfolding DEC_alt
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF NB_full[OF st[unfolded dec_statel_r, THEN conjunct1]
          st[unfolded dec_statel_r, THEN conjunct2] wl]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
    subgoal premises p for r u1 b1 k1
    proof -
      have st1: "dec_statelr cs obs i os b1 k1 w u1" and bk1: "nat bl \<le> unat k1"
        and de1: "doe u1 = doe s"
        and la1: "la (max 7 (nat bl - 1)) k1 u1"
        using p lw by (simp_all add: word_le_nat_alt)
      have pu1: "pool_of u1 = pool_of s"
        by (rule pool_of_doe[OF de1])
      have ok1: "dec_oklr cs i b1 k1 u1"
        using st1 by (simp add: dec_statelr_def)
      obtain f0 I e1 b0 n1 t2 where f: "f = Suc f0"
        and I: "tz0 + (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])) = of_nat I"
        and Iu: "uint (of_nat I :: 32 word) = int I" and In: "unat (of_nat I :: 32 word) = I"
        and pI: "pool_of s I = Some (e1, b0, n1, t2)" and b0: "b0 \<le> nat bl" and b08: "nat bl \<le> b0 + 8"
        and e1: "16 < e1" and nd1: "e1 = 99 \<or> (e1 \<le> 32 \<and> walk99 f0 (pool_of s) t2 (e1 - 16) (pbit cs) (i + b0))"
        by (rule lookupl99[OF ok1 pu1 bk1 wk refl]) blast
      have pI1: "pool_of u1 I = Some (e1, b0, n1, t2)"
        using pI pu1 by simp
      have vI: "IS_VALID(huft_C) u1 (huft_pool_'' u1 +\<^sub>p int I)"
        by (rule pool_ofD(2)[OF pI1])
      have eI: "unat (UCAST(8 \<rightarrow> 32) (e_C (hp u1 (of_nat I)))) = e1"
        using pool_ofD(3)[OF pI1] Iu by (simp add: unat_ucast8)
      have laI: "la (7 + b0) k1 u1"
        using la_mono[OF la1] b08 by simp
      have inv1: "dec_inv99 obs cs os w s f0 (b1, UCAST(8 \<rightarrow> 32) (e_C (hp u1 (of_nat I))), k1, of_nat I) u1"
        unfolding dec_inv99_def
        using st1 laI de1 pI In eI b0 bk1 e1 nd1 by auto
      have gt: "0x10 < UCAST(8 \<rightarrow> 32) (e_C (hp u1 (of_nat I)))"
        by (rule dec_inv99_gt[OF inv1])
      show ?thesis
        apply (simp only: I Iu)
        apply runs_to_vcg
        subgoal using vI Iu by simp
        subgoal premises q
          apply (rule runs_to_weaken[OF DWr_step99[OF inv1 q(2)]])
          apply (elim exE conjE)
          apply hypsubst
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms case_exception_or_result_Result)
          subgoal premises q0 for r t v fu'
            apply (rule runs_to_whileLoop'[where I = "\<lambda>fu r u. r = Exn (Inl 1) \<or> (\<exists>v. r = Result v \<and> dec_inv99 obs cs os w s fu v u)"
                  and R = "measure id" and x = fu'])
            subgoal premises b for r0 s0 x0
            proof -
              have iv: "dec_inv99 obs cs os w s x0 r0 s0"
                using b(1) by simp
              show ?thesis
                by (rule runs_to_weaken[OF DW_step99[OF iv]]) auto
            qed
            subgoal premises b for x0 r0 s0
            proof -
              obtain bq eq kq tq where r0: "r0 = (bq, eq, kq, tq)"
                by (cases r0) auto
              have iv: "dec_inv99 obs cs os w s x0 (bq, eq, kq, tq) s0"
                using b(1) r0 by simp
              have "0x10 < eq"
                by (rule dec_inv99_gt[OF iv])
              then show ?thesis
                using b(2) r0 by simp
            qed
            subgoal by simp
            subgoal by simp
            subgoal using q0 by simp
            done
          done
        using gt by simp_all
    qed
    done
qed

subsection \<open>One table lookup on any bits\<close>

lemma tab_ok_complete:
  assumes tab: "tab_ok ls G L V pl t0 u" and G1: "1 \<le> G"
  shows "code_seq.complete (hks ls G (2 ^ G - kraft G ls)) G"
proof -
  obtain TBL T0 where ht: "huft_tables (hks ls G (2 ^ G - kraft G ls)) G L" and lsG: "\<forall>x \<in> set ls. x \<le> G"
    using tab unfolding tab_ok_def by blast
  interpret c: code_seq "hks ls G (2 ^ G - kraft G ls)" G
    by (rule hks_code_seq[OF G1])
  have f: "c.fits"
    using ht unfolding huft_tables_def huft_tables_axioms_def by blast
  have cp: "c.cv_pos c.hb_c_sum = kraft G ls + (2 ^ G - kraft G ls)"
    by (rule hks_cv_pos[OF lsG G1])
  have "kraft G ls \<le> 2 ^ G"
  proof (rule ccontr)
    assume n: "\<not> kraft G ls \<le> 2 ^ G"
    then have "c.cv_pos c.hb_c_sum = kraft G ls"
      using cp by simp
    then show False
      using f n unfolding c.fits_def by simp
  qed
  then show ?thesis
    using cp unfolding c.complete_def by simp
qed

theorem DEC_total:
  assumes tab: "tab_ok ls G L V (pool_of s) (unat tr) u" and G1: "1 \<le> G"
    and VV: "\<forall>m < length (hks ls G (2 ^ G - kraft G ls)). fst (V m) \<le> 16 \<or> fst (V m) = 99"
    and st: "dec_statel cs obs i os b k w s"
  defines "ks \<equiv> hks ls G (2 ^ G - kraft G ls)"
  shows "DEC tr (int L) w b k \<bullet> s \<lbrace>\<lambda>r t. r = Exn (Inl 1) \<or>
     (\<exists>b' e' k' t' m bb tt. r = Result (b', e', k', t') \<and> m < length ks \<and> fst (V m) \<le> 16 \<and>
        unat e' = fst (V m) \<and> pool_of s (unat t') = Some (unat e', bb, snd (V m), tt) \<and>
        (\<forall>kk < ks ! m. pbit cs (i + kk) = code_seq.cv_bits ks G m ! kk) \<and>
        dec_statel cs obs (i + ks ! m) os b' k' w t \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s)\<rbrace>"
proof -
  obtain TBL T0 where ht: "huft_tables ks G L"
    and ok: "huft_tables.tabs_ok ks G L V (pool_of s) TBL (length ks)"
    and sh: "huft_tables.shape_ok ks G L TBL"
    and pa: "huft_tables.paths_ok ks G L TBL (length ks)"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L" "tu T0 = unat tr"
    and G16: "G \<le> 16"
    using tab unfolding tab_ok_def ks_def by blast
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have c: "hb.complete"
    using tab_ok_complete[OF tab G1] unfolding ks_def .
  have L16: "L \<le> 16"
    by (rule hb.l16)
  have bl: "0 \<le> int L" "int L \<le> 16"
    using L16 by simp_all
  note tt = hb.tables_total[OF ok sh pa c T0(1-3) G16 VV[folded ks_def], where S = "pbit cs" and i = i]
  show ?thesis
    using tt
  proof
    assume "\<exists>m < length ks. (\<forall>kk < ks ! m. pbit cs (i + kk) = hb.cv_bits m ! kk) \<and> fst (V m) \<le> 16 \<and>
      (\<exists>idx b t. walk 17 (pool_of s) (tu T0) (tz T0) (pbit cs) i = Some (idx, i + ks ! m) \<and>
        pool_of s idx = Some (fst (V m), b, snd (V m), t))"
    then obtain m idx bx tx where m: "m < length ks" and bits: "\<forall>kk < ks ! m. pbit cs (i + kk) = hb.cv_bits m ! kk"
      and fv: "fst (V m) \<le> 16"
      and wk: "walk 17 (pool_of s) (tu T0) (tz T0) (pbit cs) i = Some (idx, i + ks ! m)"
      and pe: "pool_of s idx = Some (fst (V m), bx, snd (V m), tx)"
      by blast
    have wk': "walk 17 (pool_of s) (unat tr) (nat (int L)) (pbit cs) i = Some (idx, i + ks ! m)"
      using wk T0 by simp
    show ?thesis
      apply (rule runs_to_weaken[OF DEC_walk[OF st bl wk']])
      subgoal premises q for r t
      proof -
        obtain b' e' k' t' bb n tt where q1: "r = Result (b', e', k', t')" "unat t' = idx"
          "pool_of s idx = Some (unat e', bb, n, tt)" "dec_statel cs obs (i + ks ! m) os b' k' w t"
          "dst_cap_'' t = dst_cap_'' s" "doe t = doe s"
          using q by blast
        have ev: "unat e' = fst (V m)" "n = snd (V m)" "bb = bx" "tt = tx"
          using q1(3) pe by simp_all
        show ?thesis
          apply (rule disjI2)
          apply (rule exI[of _ b'])
          apply (rule exI[of _ e'])
          apply (rule exI[of _ k'])
          apply (rule exI[of _ t'])
          apply (rule exI[of _ m])
          apply (rule exI[of _ bb])
          apply (rule exI[of _ tt])
          using q1 ev m fv bits by simp
      qed
      done
  next
    assume "walk99 17 (pool_of s) (tu T0) (tz T0) (pbit cs) i"
    then have w99: "walk99 17 (pool_of s) (unat tr) (nat (int L)) (pbit cs) i"
      using T0 by simp
    show ?thesis
      by (rule runs_to_weaken[OF DEC_walk99[OF st bl w99]]) simp
  qed
qed

end

end
