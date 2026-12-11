theory Unzip_Total_Dynamic
  imports Unzip_Total_Codes Unzip_Inflate_Dynamic
begin

section \<open>Dynamic blocks on any input\<close>

subsection \<open>One-level tables on any bits\<close>

context huft_tables
begin

text \<open>If all codes fit into the root table, any bits select a root entry of some code.\<close>

theorem tables_root_total:
  assumes ok: "tabs_ok pl TBL hb_c_sum" and sh: "shape_ok TBL" and c: "complete"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L" and GL: "G \<le> L"
  shows "\<exists>m < hb_c_sum. (\<forall>k < hb_k m. S (i + k) = cv_bits m ! k) \<and> L \<le> hb_k m + 8 \<and>
     (\<exists>n t. pl (tu T0 + sbits S i L) = Some (fst (V m), hb_k m, n, t) \<and> (fst (V m) \<le> 16 \<longrightarrow> n = snd (V m)))"
proof -
  obtain m where m: "m < hb_c_sum" and pre: "prefix (cv_bits m) (map S [i..<i + G])"
    using complete_match[OF c, of "map S [i..<i + G]"] by auto
  have km: "1 \<le> hb_k m" "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp_all
  have Sm: "\<forall>k < hb_k m. S (i + k) = cv_bits m ! k"
  proof (intro allI impI)
    fix k assume k: "k < hb_k m"
    obtain zs where "map S [i..<i + G] = cv_bits m @ zs"
      using pre by (auto simp: prefix_def)
    then have "map S [i..<i + G] ! k = cv_bits m ! k"
      using k by (simp add: nth_append)
    then show "S (i + k) = cv_bits m ! k"
      using k km by simp
  qed
  have Q: "inQ (td T0) (tq T0) m"
    using inQ_0[OF m] T0 by simp
  have la: "tz T0 \<le> hb_k m - td T0 + 8"
    using sh T0(1) Q unfolding shape_ok_def by blast
  define j where "j = sbits S i L"
  have jl: "j < 2 ^ tz T0"
    using bits_nat_less'[of "map S [i..<i + L]"] T0(4) by (simp add: j_def sbits_def)
  have KL: "hb_k m \<le> td T0 + tz T0"
    using km GL T0 by simp
  have am: "\<forall>k < min (hb_k m) (td T0 + tz T0). addr T0 (sbits S (i + td T0) (tz T0)) ! k = cv_bits m ! k"
    by (rule addr_match[OF Q Sm])
  have pre2: "prefix (cv_bits m) (addr T0 j)"
    using am KL T0 by (intro prefix_by_nth) (simp_all add: j_def)
  have lk: "leaf_ok pl T0 j m"
    using ok T0(1) jl m unfolding tabs_ok_def by blast
  have dk: "td T0 < hb_k m"
    using km T0 by simp
  obtain n t where "pl (tu T0 + j) = Some (fst (V m), hb_k m - td T0, n, t)" "fst (V m) \<le> 16 \<longrightarrow> n = snd (V m)"
    using lk pre2 dk unfolding leaf_ok_def by blast
  then show ?thesis
    using m Sm la T0 unfolding j_def by auto
qed

end

context gzip_all_global_addresses
begin

subsection \<open>The table of the code length code\<close>

text \<open>The table of the code length code, or the table of two invalid entries for an all-zero code.\<close>

definition blT :: "nat list \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> bool" where
  "blT bt L tlb pl \<longleftrightarrow>
     (\<exists>G V u. tab_ok bt G L V pl (unat tlb) u \<and> 1 \<le> G \<and> G \<le> L \<and> vals_ok bt G V 19 (\<lambda>v. (16, v))) \<or>
     ((\<forall>x \<in> set bt. x = 0) \<and> L = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pl (unat tlb + j) = Some (99, 1, nn, tt)))"

lemma blT_entry:
  assumes tab: "blT bt L tlb pl"
  shows "\<exists>e bb n tt. pl (unat tlb + sbits (pbit cs) j L) = Some (e, bb, n, tt) \<and> 1 \<le> bb \<and> bb \<le> L \<and> L \<le> bb + 8 \<and>
     L \<le> 16 \<and> (e = 99 \<or> (e = 16 \<and> n < 19 \<and>
       (j + bb \<le> 8 * length cs \<longrightarrow> decode_sym bt (bytes_bits cs) j = Some (n, j + bb))))"
  using tab unfolding blT_def
proof
  assume "\<exists>G V u. tab_ok bt G L V pl (unat tlb) u \<and> 1 \<le> G \<and> G \<le> L \<and> vals_ok bt G V 19 (\<lambda>v. (16, v))"
  then obtain G V u where t: "tab_ok bt G L V pl (unat tlb) u" and G1: "1 \<le> G" and GL: "G \<le> L"
    and vo: "vals_ok bt G V 19 (\<lambda>v. (16, v))"
    by blast
  define ks where "ks = hks bt G (2 ^ G - kraft G bt)"
  obtain TBL T0 where ht: "huft_tables ks G L"
    and ok: "huft_tables.tabs_ok ks G L V pl TBL (length ks)"
    and sh: "huft_tables.shape_ok ks G L TBL"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L" "tu T0 = unat tlb"
    using t unfolding tab_ok_def ks_def by blast
  interpret hb: huft_tables ks G L V
    by (rule ht)
  have c: "hb.complete"
    using tab_ok_complete[OF t G1] unfolding ks_def .
  obtain m n tt where m: "m < length ks" and bits: "\<forall>k < ks ! m. pbit cs (j + k) = hb.cv_bits m ! k"
    and la: "L \<le> ks ! m + 8"
    and pe: "pl (tu T0 + sbits (pbit cs) j L) = Some (fst (V m), ks ! m, n, tt)" and nv: "fst (V m) \<le> 16 \<longrightarrow> n = snd (V m)"
    using hb.tables_root_total[OF ok sh c T0(1-4) GL, of "pbit cs" j] by blast
  have kb: "1 \<le> ks ! m" "ks ! m \<le> G"
    using hb.hb_k_bounds[OF m] by simp_all
  have L16: "L \<le> 16"
    by (rule hb.l16)
  have vv: "fst (V m) \<le> 16 \<or> fst (V m) = 99"
    using vo m unfolding vals_ok_def ks_def by blast
  show ?thesis
  proof (cases "fst (V m) = 99")
    case True
    then show ?thesis
      using pe kb la L16 GL T0(5) by auto
  next
    case False
    then have f16: "fst (V m) \<le> 16"
      using vv by simp
    have v: "m < length (syms bt G)" "syms bt G ! m < 19" "V m = (16, syms bt G ! m)"
      using vo m f16 unfolding vals_ok_def ks_def by auto
    have dec: "j + ks ! m \<le> 8 * length cs \<Longrightarrow> decode_sym bt (bytes_bits cs) j = Some (syms bt G ! m, j + ks ! m)"
      using leaf_decode[OF t G1 v(1)] bits unfolding ks_def by blast
    show ?thesis
      apply (rule exI[of _ 16])
      apply (rule exI[of _ "ks ! m"])
      apply (rule exI[of _ "syms bt G ! m"])
      apply (rule exI[of _ tt])
      using pe nv f16 v kb la L16 GL T0(5) dec by simp
  qed
next
  assume z: "(\<forall>x \<in> set bt. x = 0) \<and> L = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pl (unat tlb + j) = Some (99, 1, nn, tt))"
  have "sbits (pbit cs) j 1 < 2"
    using bits_nat_less'[of "map (pbit cs) [j..<j + 1]"] by (simp add: sbits_def)
  then obtain nn tt where "pl (unat tlb + sbits (pbit cs) j 1) = Some (99, 1, nn, tt)"
    using z by blast
  then show ?thesis
    using z by auto
qed

lemma RLD_total:
  assumes tabs: "blT bt (nat bl) tlb (pool_of s)" and b: "0 \<le> bl" "bl \<le> 16"
    and st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and sl: "rl_slots tlp blp tdp tlb bl s" and m: "m = UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])"
  shows "RLD tlp blp tdp m w b k \<bullet> s \<lbrace>\<lambda>r t. r = Exn 2 \<or> (\<exists>b' k' sy j1. r = Result (b', of_nat sy, k') \<and> sy < 19 \<and> j < j1 \<and>
    dec_statel cs obs j1 os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and>
    dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s) \<and>
    (\<forall>p. p \<noteq> tdp \<longrightarrow> heap_w32 t p = heap_w32 s p) \<and>
    (j1 \<le> 8 * length cs \<longrightarrow> decode_sym bt (bytes_bits cs) j = Some (sy, j1)))\<rbrace>"
proof -
  obtain e bb sy tt where pe: "pool_of s (unat tlb + sbits (pbit cs) j (nat bl)) = Some (e, bb, sy, tt)"
    and b1: "1 \<le> bb" and bL: "bb \<le> nat bl" and bl8: "nat bl \<le> bb + 8"
    and ec: "e = 99 \<or> (e = 16 \<and> sy < 19 \<and>
       (j + bb \<le> 8 * length cs \<longrightarrow> decode_sym bt (bytes_bits cs) j = Some (sy, j + bb)))"
    using blT_entry[OF tabs, of cs j] by blast
  have lw: "unat (word_of_int bl :: 32 word) = nat bl"
    using b by (intro unat_word_of_int_small) simp_all
  have wl: "word_of_int bl \<le> (16 :: 32 word)"
    using lw b by (simp add: word_le_nat_alt)
  have l16: "nat bl \<le> 16"
    using b by simp
  have hbl: "heap_w32 s (mptr blp) = word_of_int bl" and htl: "heap_w32 s tlp = tlb" and ne: "tdp \<noteq> tlp" "tdp \<noteq> mptr blp"
    using sl by (simp_all add: rl_slots_def)
  show ?thesis
    unfolding RLD_def
    apply runs_to_vcg
    apply (subst NBs_NB[OF hbl])
    apply (rule runs_to_weaken[OF NB_dyn[OF st[unfolded dec_statel_r, THEN conjunct1]
          st[unfolded dec_statel_r, THEN conjunct2] oc wl]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
    subgoal premises p for r u b1 k1
    proof -
      have st1: "dec_statelr cs obs j os b1 k1 w u" and bk1: "nat bl \<le> unat k1" and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0"
        and e1: "dec_erase (oerase u) = dec_erase (oerase s)" and la1: "la (max 7 (nat bl - 1)) k1 u"
        using p lw by (simp_all add: word_le_nat_alt)
      have pu: "pool_of u = pool_of s"
        by (rule pool_of_oerase[OF e1])
      have hu: "heap_w32 u = heap_w32 s"
        using arg_cong[OF e1, of heap_w32] by (simp add: dec_erase_def oerase_def)
      have fr: "dec_erase (oerase (u\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
        using e1 by (simp add: hu[symmetric])
      have ok1: "dec_oklr cs j b1 k1 u"
        using st1 by (simp add: dec_statelr_def)
      define I0 where "I0 = unat tlb + sbits (pbit cs) j (nat bl)"
      have pa0: "pool_of u I0 = Some (e, bb, sy, tt)"
        using pe pu by (simp add: I0_def)
      have lt: "I0 < 0x40000"
        using pool_ofD(1)[OF pa0] .
      have rb: "unat (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])) = sbits (pbit cs) j (nat bl)"
        by (rule read_bitsl[OF ok1 bk1 l16])
      have uT: "unat (tlb + (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl]))) = I0"
        using lt rb by (simp add: I0_def unat_add_lem[THEN iffD1])
      have T0: "tlb + (u32_of_ulg b1 AND UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])) = of_nat I0"
        using uT by (metis word_unat.Rep_inverse)
      have ui: "uint (of_nat I0 :: 32 word) = int I0"
        using lt by (simp add: uint_nat unat_of_nat_eq)
      let ?h = "heap_huft_C u (huft_pool_'' u +\<^sub>p int I0)"
      have pv: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p int I0)"
        by (rule pool_ofD(2)[OF pa0])
      have hb: "unat (b_C ?h) = bb" and he: "unat (e_C ?h) = e" and hn: "unat (n_C ?h) = sy"
        using pool_ofD(3,4,5)[OF pa0] by simp_all
      have hb': "UCAST(8 \<rightarrow> 32) (b_C ?h) = of_nat bb"
        by (rule word_of_unat) (simp add: hb unat_ucast8)
      have hb32: "(of_nat bb :: 32 word) < ulg_width"
        using bL l16 by (simp add: word_less_nat_alt unat_of_nat_eq)
      have he': "uint (e_C ?h) = int e"
        using he by (simp add: uint_nat)
      have hn': "UCAST(16 \<rightarrow> 32) (n_C ?h) = of_nat sy"
        by (rule word_of_unat) (simp add: hn unat_ucast16)
      have tdv: "heap_w32 u tlp + (u32_of_ulg b1 AND m) = of_nat I0"
        using T0 hu htl m by simp
      have heu: "unat (UCAST(8 \<rightarrow> 32 signed) (e_C ?h)) = e"
        using he by (simp add: unat_ucast_up_simp)
      show ?thesis
      proof (cases "e = 99")
        case True
        have he'': "UCAST(8 \<rightarrow> 32 signed) (e_C ?h) = 0x63"
          using heu True by (simp add: word_unat_eq_iff)
        show ?thesis
          apply runs_to_vcg
          apply (simp_all add: tdv ui)
          using pv hb' hb32 he'' by auto
      next
        case False
        have ec2: "e = 16" "sy < 19" "j + bb \<le> 8 * length cs \<longrightarrow> decode_sym bt (bytes_bits cs) j = Some (sy, j + bb)"
          using ec False by simp_all
        have ub: "unat (of_nat bb :: 32 word) = bb"
          using bL l16 by (simp add: unat_of_nat_eq)
        have bk1': "(of_nat bb :: 32 word) \<le> k1"
          using bL bk1 ub by (simp add: word_le_nat_alt)
        have st2: "dec_statel cs obs (j + bb) os (b1 >> bb) (k1 - of_nat bb) w u"
        proof -
          have "la (max 7 (unat (word_of_int bl :: 32 word) - 1)) k1 u"
            using la1 lw by simp
          then have "la 7 (k1 - of_nat bb) u"
            by (rule la_need_dump[OF _ bk1']) (use lw ub bl8 in simp)
          then show ?thesis
            using DUMPBITS_statelr[OF st1 bk1'] ub by (simp add: dec_statel_r)
        qed
        have jl: "j < j + bb"
          using b1 by simp
        have he'': "UCAST(8 \<rightarrow> 32 signed) (e_C ?h) \<noteq> 0x63"
          using heu ec2(1) by auto
        show ?thesis
          apply runs_to_vcg
          apply (simp_all add: tdv ui)
          subgoal using pv by simp
          subgoal using hb' hb32 by simp
          subgoal using pv by simp
          subgoal using pv by simp
          apply (rule exI[of _ sy], intro conjI)
          subgoal using hn' by simp
          subgoal by (rule ec2(2))
          apply (rule exI[of _ "j + bb"])
          using hb' ub st2 o1 fr hu ne ec2 jl by auto
      qed
    qed
    done
qed


subsection \<open>Fields of any input bits\<close>

lemma NBU_fieldp:
  assumes st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and W: "unat W \<le> 16" and M: "M = mask (unat W)"
  shows "NBU W w (b, k) \<bullet> s \<lbrace>\<lambda>res t. \<exists>b' k'. res = Result (b', k') \<and>
    (u32_of_ulg b' AND M :: 32 word) = of_nat (pbits cs j (unat W)) \<and> pbits cs j (unat W) < 2 ^ unat W \<and>
    dec_statel cs obs (j + unat W) os (b' >> unat W) (k' - W) w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> dec_erase (oerase t) = dec_erase (oerase s)\<rbrace>"
proof -
  define r where "r = pbits cs j (unat W)"
  have rl: "r < 2 ^ unat W"
    unfolding r_def by (rule pbits_less)
  have Wl: "W \<le> 16"
    using W by (simp add: word_le_nat_alt)
  show ?thesis
    apply (fold r_def)
    apply (rule runs_to_weaken[OF NBU_dyn[OF st[unfolded dec_statel_r, THEN conjunct1]
          st[unfolded dec_statel_r, THEN conjunct2] oc Wl]])
    subgoal premises p for res t
    proof -
      obtain b' k' where q: "res = Result (b', k')" "dec_statelr cs obs j os b' k' w t" "W \<le> k'"
        "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" "dec_erase (oerase t) = dec_erase (oerase s)" "la (max 7 (unat W - 1)) k' t"
        using p by blast
      have bo: "buf_ok cs j (unat k') (unat b')"
        using q(2) by (simp add: dec_statelr_def dec_oklr_def)
      have mv: "unat (u32_of_ulg b' AND M :: 32 word) = r"
      proof -
        have "unat (u32_of_ulg b' AND M :: 32 word) = unat (u32_of_ulg b' :: 32 word) mod 2 ^ unat W"
          unfolding M by (rule unat_and_mask_mod)
        moreover have "unat (u32_of_ulg b' :: 32 word) mod 2 ^ unat W = unat b' mod 2 ^ unat W"
          using W by (intro unat_u32_of_ulg_mod) simp
        moreover have "unat b' mod 2 ^ unat W = pbits cs j (unat W)"
          using bo pbits_mod[of "unat W" "unat k'" cs j] q(3) by (simp add: buf_ok_def word_le_nat_alt)
        ultimately show ?thesis
          unfolding r_def by simp
      qed
      have mw: "u32_of_ulg b' AND M = (of_nat r :: 32 word)"
        using mv by (metis word_unat.Rep_inverse)
      have sd: "dec_statel cs obs (j + unat W) os (b' >> unat W) (k' - W) w t"
        using DUMPBITS_statelr[OF q(2) q(3)] la_need_dump[OF q(6) q(3)] by (simp add: dec_statel_r)
      show ?thesis
        using q mw rl sd by blast
    qed
    done
qed

subsection \<open>Reading the code lengths on any input\<close>

lemma rls_lit:
  "length acc < N \<Longrightarrow> decode_sym bt bs j = Some (sy, j1) \<Longrightarrow> sy < 16 \<Longrightarrow>
    read_lens bt N bs j l acc = read_lens bt N bs j1 sy (acc @ [sy])"
  by (subst read_lens.simps) simp

lemma rls_rep:
  "length acc < N \<Longrightarrow> decode_sym bt bs j = Some (16, j1) \<Longrightarrow> get_bits bs j1 2 = Some (r, j') \<Longrightarrow>
    length acc + (3 + r) \<le> N \<Longrightarrow> read_lens bt N bs j l acc = read_lens bt N bs j' l (acc @ replicate (3 + r) l)"
  by (subst read_lens.simps) simp

lemma rls_z3:
  "length acc < N \<Longrightarrow> decode_sym bt bs j = Some (17, j1) \<Longrightarrow> get_bits bs j1 3 = Some (r, j') \<Longrightarrow>
    length acc + (3 + r) \<le> N \<Longrightarrow> read_lens bt N bs j l acc = read_lens bt N bs j' 0 (acc @ replicate (3 + r) 0)"
  by (subst read_lens.simps) simp

lemma rls_z7:
  "length acc < N \<Longrightarrow> decode_sym bt bs j = Some (sy, j1) \<Longrightarrow> 18 \<le> sy \<Longrightarrow> get_bits bs j1 7 = Some (r, j') \<Longrightarrow>
    length acc + (11 + r) \<le> N \<Longrightarrow> read_lens bt N bs j l acc = read_lens bt N bs j' 0 (acc @ replicate (11 + r) 0)"
  by (subst read_lens.simps) simp

lemma rep_branchT:
  fixes s :: lifted_globals and n W C M x R :: "32 word" and i :: int
  assumes st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and W: "unat W \<le> 16" "Wn = unat W" and M: "M = mask (unat W)" and C: "unat C + 2 ^ unat W \<le> 139"
    and i0: "0 \<le> i" and i316: "nat i \<le> unat n" and n316: "unat n \<le> 316"
  shows "(do {
       (b, k) \<leftarrow> liftE (NBU W w (b, k));
       j \<leftarrow> return (C + (u32_of_ulg b && M));
       when (n < word_of_int i + j) (throw 1);
       liftE (do {
         (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
           (\<lambda>(i, j). do {
              guard (\<lambda>s. i < 316);
              guard (\<lambda>s. 0 \<le> i);
              modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) x));
              return (i + 1, j - 1)
            }) (i, j);
         return (shiftr b Wn, i, k - W, R)
       })
     } :: (int, ulg \<times> int \<times> 32 word \<times> 32 word, lifted_globals) exn_monad) \<bullet> s
    \<lbrace>\<lambda>res t. res = Exn 1 \<or> (nat i + (unat C + pbits cs j (unat W)) \<le> unat n \<and>
      (\<exists>b' k'. res = Result (b', i + int (unat C + pbits cs j (unat W)), k', R) \<and>
      dec_statel cs obs (j + unat W) os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> loerase t = loerase s \<and>
      ll_'' t = afill (ll_'' s) (nat i) (nat i + (unat C + pbits cs j (unat W))) x))\<rbrace>"
proof -
  define r where "r = pbits cs j (unat W)"
  have r139: "r < 139"
  proof -
    have "r < 2 ^ unat W"
      unfolding r_def by (rule pbits_less)
    then show ?thesis
      using C by linarith
  qed
  show ?thesis
    apply (fold r_def)
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF NBU_fieldp[OF st oc W(1) M]])
    apply (elim exE conjE)
    apply hypsubst
    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
    subgoal premises p for res u b1 k1
    proof -
      have mw: "u32_of_ulg b1 AND M = (of_nat r :: 32 word)" and st1: "dec_statel cs obs (j + unat W) os (b1 >> unat W) (k1 - W) w u"
        and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" and e1: "dec_erase (oerase u) = dec_erase (oerase s)"
        using p by (simp_all add: r_def)
      have cw: "C + (of_nat (pbits cs j (unat W)) :: 32 word) = of_nat (unat C + r)"
        unfolding r_def by simp
      have uw: "unat (of_nat (unat C + r) :: 32 word) = unat C + r"
        by (rule unat_of_nat_eq) (use r139 C in simp)
      have wi: "(word_of_int i :: 32 word) = of_nat (nat i)"
        using i0 by simp
      have ui: "unat (of_nat (nat i) :: 32 word) = nat i"
        by (rule unat_of_nat_eq) (use i316 n316 in simp)
      have us: "unat (of_nat (nat i) + of_nat (unat C + r) :: 32 word) = nat i + (unat C + r)"
        using uw ui i316 n316 r139 C by (subst unat_add_lem[THEN iffD1]) simp_all
      have cmp: "(n < word_of_int i + (C + of_nat r)) \<longleftrightarrow> \<not> (nat i + (unat C + r) \<le> unat n)"
        unfolding wi using us by (simp add: word_less_nat_alt not_le)
      show ?thesis
      proof (cases "nat i + (unat C + r) \<le> unat n")
        case False
        show ?thesis
          apply (fold r_def)
          apply runs_to_vcg
          apply (insert cmp False)
          apply simp_all
          done
      next
        case room: True
        have ucr: "unat (C + of_nat r :: 32 word) = unat C + r"
          using uw by simp
        have b316: "nat i + unat (C + of_nat r :: 32 word) \<le> 316"
          unfolding ucr using room n316 by simp
        have llu: "ll_'' u = ll_'' s"
          using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
        show ?thesis
          apply (fold r_def)
          apply runs_to_vcg
          apply (rule runs_to_weaken[OF rep_loop[OF i0 b316]])
          apply (elim conjE)
          apply hypsubst
          apply (simp only: case_exception_or_result_Result prod.case ucr)
          apply runs_to_vcg
            apply (insert st1 o1 loerase_dec[OF e1] llu W(2) room)
            apply simp_all
          done
      qed
    qed
    done
qed

definition rlqT :: "byte list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat) option \<Rightarrow> nat list \<Rightarrow>
    32 word \<Rightarrow> lifted_globals \<Rightarrow> (int option, ulg \<times> int \<times> 32 word \<times> 32 word) exception_or_result \<Rightarrow>
    lifted_globals \<Rightarrow> bool" where
  "rlqT obs bt N cs os j0 RL0 acc w s r t \<longleftrightarrow> r = Exn 1 \<or> r = Exn 2 \<or> (loerase t = loerase s \<and>
     (\<exists>b2 i2 k2 l2 j2 acc2. r = Result (b2, i2, k2, l2) \<and> dec_statel cs obs j2 os b2 k2 w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and>
       j0 < j2 \<and> (j2 \<le> 8 * length cs \<longrightarrow> RL0 = read_lens bt N (bytes_bits cs) j2 (unat l2) acc2) \<and>
       0 \<le> i2 \<and> nat i2 = length acc2 \<and> length acc < length acc2 \<and> length acc2 \<le> N \<and>
       (\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k) \<and> unat l2 < 16 \<and> (\<forall>x \<in> set acc2. x < 16)))"

lemma rep_caseT:
  fixes s :: lifted_globals and n W C M x :: "32 word" and i :: int
  assumes st: "dec_statel cs obs j1 os b1 k1 w u" and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" and lu: "loerase u = loerase s"
    and llu: "ll_'' u = ll_'' s"
    and W: "unat W \<le> 16" "Wn = unat W" and M: "M = mask (unat W)" and C: "unat C + 2 ^ unat W \<le> 139"
    and i0: "0 \<le> i" and ia: "nat i = length acc" and lt: "length acc \<le> unat n"
    and n316: "unat n \<le> 316" and la: "\<forall>k < length acc. aview (ll_'' s) k = acc ! k"
    and sp: "\<And>r. length acc + (unat C + r) \<le> unat n \<Longrightarrow> j1 + unat W \<le> 8 * length cs \<Longrightarrow>
       get_bits (bytes_bits cs) j1 (unat W) = Some (r, j1 + unat W) \<Longrightarrow>
       RL0 = read_lens bt (unat n) (bytes_bits cs) (j1 + unat W) (unat x) (acc @ replicate (unat C + r) (unat x))"
    and x16: "unat x < 16" and C1: "1 \<le> unat C" and jj: "j0 < j1" and a16: "\<forall>x \<in> set acc. x < 16"
  shows "(do {
       (b, k) \<leftarrow> liftE (NBU W w (b1, k1));
       j \<leftarrow> return (C + (u32_of_ulg b && M));
       when (n < word_of_int i + j) (throw 1);
       liftE (do {
         (i, j) \<leftarrow> whileLoop (\<lambda>(i, j) s. j \<noteq> 0)
           (\<lambda>(i, j). do {
              guard (\<lambda>s. i < 316);
              guard (\<lambda>s. 0 \<le> i);
              modify (ll_''_update (\<lambda>a. Arrays.update a (nat i) x));
              return (i + 1, j - 1)
            }) (i, j);
         return (shiftr b Wn, i, k - W, x)
       })
     } :: (int, ulg \<times> int \<times> 32 word \<times> 32 word, lifted_globals) exn_monad) \<bullet> u
    \<lbrace>rlqT obs bt (unat n) cs os j0 RL0 acc w s\<rbrace>"
proof -
  have i316: "nat i \<le> unat n"
    using ia lt by simp
  show ?thesis
    apply (rule runs_to_weaken[OF rep_branchT[OF st o1 W M C i0 i316 n316]])
    subgoal premises q for res t
    proof -
      define r where "r = pbits cs j1 (unat W)"
      from q consider (e) "res = Exn 1" | (ok) "length acc + (unat C + r) \<le> unat n" "\<exists>b' k'. res = Result (b', i + int (unat C + r), k', x) \<and>
          dec_statel cs obs (j1 + unat W) os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> loerase t = loerase u \<and>
          ll_'' t = afill (ll_'' u) (nat i) (nat i + (unat C + r)) x"
        unfolding r_def using ia by auto
      then show ?thesis
      proof cases
        case e
        then show ?thesis
          by (simp add: rlqT_def)
      next
        case ok
        obtain b' k' where q1: "res = Result (b', i + int (unat C + r), k', x)" "dec_statel cs obs (j1 + unat W) os b' k' w t"
          "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" "loerase t = loerase u" "ll_'' t = afill (ll_'' u) (nat i) (nat i + (unat C + r)) x"
          using ok(2) by blast
        have room: "length acc + (unat C + r) \<le> unat n"
          by (rule ok(1))
        have av: "\<forall>k < length (acc @ replicate (unat C + r) (unat x)). aview (ll_'' t) k = (acc @ replicate (unat C + r) (unat x)) ! k"
          using aview_rep[OF la, of "unat C + r" x] room n316 q1(5) llu ia by simp
        have spe: "j1 + unat W \<le> 8 * length cs \<longrightarrow>
            RL0 = read_lens bt (unat n) (bytes_bits cs) (j1 + unat W) (unat x) (acc @ replicate (unat C + r) (unat x))"
        proof
          assume b: "j1 + unat W \<le> 8 * length cs"
          have "get_bits (bytes_bits cs) j1 (unat W) = Some (r, j1 + unat W)"
            unfolding r_def by (rule pbits_get_bits[OF b])
          then show "RL0 = read_lens bt (unat n) (bytes_bits cs) (j1 + unat W) (unat x) (acc @ replicate (unat C + r) (unat x))"
            by (rule sp[OF room b])
        qed
        have ni: "nat (i + int (unat C + r)) = length acc + (unat C + r)"
          using i0 ia by (simp add: nat_add_distrib)
        have jj2: "j0 < j1 + unat W"
          using jj by simp
        show ?thesis
          unfolding rlqT_def
          apply (rule disjI2, rule disjI2, rule conjI)
          subgoal using q1(4) lu by simp
          apply (rule exI[of _ b'])
          apply (rule exI[of _ "i + int (unat C + r)"])
          apply (rule exI[of _ k'])
          apply (rule exI[of _ x])
          apply (rule exI[of _ "j1 + unat W"])
          apply (rule exI[of _ "acc @ replicate (unat C + r) (unat x)"])
          using q1 spe i0 ia room av x16 C1 ni jj2 a16 by simp
      qed
    qed
    done
qed

lemma rl_stepT:
  fixes s :: lifted_globals and n tlb l :: "32 word" and bl i :: int
  assumes tabs: "blT bt (nat bl) tlb (pool_of s)" and b: "0 \<le> bl" "bl \<le> 16"
    and st: "dec_statel cs obs j os b k w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and i0: "0 \<le> i" and ia: "nat i = length acc" and lt: "length acc < unat n" and n316: "unat n \<le> 316"
    and la: "\<forall>k < length acc. aview (ll_'' s) k = acc ! k" and l16: "unat l < 16" and a16: "\<forall>x \<in> set acc. x < 16"
    and sl: "rl_slots tlp blp tdp tlb bl s" and mm: "m = UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])"
  shows "rl_body tlp blp tdp m n w (b, i, k, l) \<bullet> s
    \<lbrace>rlqT obs bt (unat n) cs os j (read_lens bt (unat n) (bytes_bits cs) j (unat l) acc) acc w s\<rbrace>"
  unfolding rl_body_def prod.case
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF RLD_total[OF tabs b st oc sl mm]])
  subgoal premises p for ra t
  proof -
    let ?RL = "read_lens bt (unat n) (bytes_bits cs) j (unat l) acc"
    from p consider (err) "ra = Exn 2" | (ok) b1 k1 sy j1 where "ra = Result (b1, of_nat sy, k1)" "sy < 19" "j < j1"
      "dec_statel cs obs j1 os b1 k1 w t" "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0"
      "dec_erase (oerase (t\<lparr>heap_w32 := heap_w32 s\<rparr>)) = dec_erase (oerase s)"
      "j1 \<le> 8 * length cs \<longrightarrow> decode_sym bt (bytes_bits cs) j = Some (sy, j1)"
      by blast
    then show ?thesis
    proof cases
      case err
      then show ?thesis
        by (simp add: rlqT_def)
    next
      case ok
      have llt: "ll_'' t = ll_'' s"
        using arg_cong[OF ok(6), of ll_''] by (simp add: dec_erase_def oerase_def)
      have lt': "loerase t = loerase s"
        by (rule loerase_w32[OF ok(6)])
      have usy: "unat (of_nat sy :: 32 word) = sy"
        using ok(2) by (simp add: unat_of_nat_eq)
      show ?thesis
      proof (cases "sy < 16")
        case True
        have sy16: "(of_nat sy :: 32 word) < 0x10"
          using usy True by (simp add: word_less_nat_alt)
        have il: "i < 316"
          using ia lt n316 i0 by linarith
        have av: "\<forall>k < length (acc @ [sy]). aview (Arrays.update (ll_'' t) (nat i) (of_nat sy)) k = (acc @ [sy]) ! k"
        proof (intro allI impI)
          fix k assume k: "k < length (acc @ [sy])"
          have "aview (Arrays.update (ll_'' t) (nat i) (of_nat sy)) = (aview (ll_'' t))(nat i := unat (of_nat sy :: 32 word))"
            by (rule aview_update) (use ia lt n316 in simp)
          then show "aview (Arrays.update (ll_'' t) (nat i) (of_nat sy)) k = (acc @ [sy]) ! k"
            using k la llt ia usy by (auto simp: nth_append less_Suc_eq)
        qed
        have spe: "j1 \<le> 8 * length cs \<longrightarrow> ?RL = read_lens bt (unat n) (bytes_bits cs) j1 sy (acc @ [sy])"
          using ok(7) rls_lit[OF lt _ True] by blast
        show ?thesis
          unfolding ok(1)
          apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
          apply (simp only: runs_to_condition_iff sy16 if_True liftE_bind[symmetric] liftE_guard liftE_modify liftE_return)
          apply (simp only: runs_to_guard_bind_iff res_exc_triv simp_thms)
          apply (rule conjI)
          subgoal using il by simp
          apply (rule conjI)
          subgoal using i0 by simp
          apply runs_to_vcg
          unfolding rlqT_def
          apply (rule disjI2, rule disjI2, rule conjI)
          subgoal using lt' by simp
          apply (rule exI[of _ b1])
          apply (rule exI[of _ "i + 1"])
          apply (rule exI[of _ k1])
          apply (rule exI[of _ "of_nat sy"])
          apply (rule exI[of _ j1])
          apply (rule exI[of _ "acc @ [sy]"])
          using ok(3,4,5) spe usy i0 ia lt av True a16 by simp
      next
        case F16: False
        show ?thesis
        proof (cases "sy = 16")
          case True
          have W: "unat (2 :: 32 word) \<le> 16" "(2::nat) = unat (2 :: 32 word)" and M: "(3 :: 32 word) = mask (unat (2 :: 32 word))"
            and C: "unat (3 :: 32 word) + 2 ^ unat (2 :: 32 word) \<le> 139"
            by (simp_all add: mask_def)
          have c16: "\<not> (of_nat 16 :: 32 word) < 0x10" "(of_nat 16 :: 32 word) = 0x10"
            "((0x10 :: 32 word) < 0x10) = False" "((0x10 :: 32 word) = 0x10) = True"
            by simp_all
          have sp: "?RL = read_lens bt (unat n) (bytes_bits cs) (j1 + unat (2 :: 32 word)) (unat l)
              (acc @ replicate (unat (3 :: 32 word) + r) (unat l))"
            if "length acc + (unat (3 :: 32 word) + r) \<le> unat n" "j1 + unat (2 :: 32 word) \<le> 8 * length cs"
              "get_bits (bytes_bits cs) j1 (unat (2 :: 32 word)) = Some (r, j1 + unat (2 :: 32 word))" for r
            using rls_rep[OF lt, of bt "bytes_bits cs" j j1 r "j1 + 2" "unat l"] ok(7) that True by simp
          note RC = rep_caseT[OF ok(4,5) lt' llt W M C i0 ia _ n316 la sp]
          show ?thesis
            unfolding ok(1) True
            apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
            apply (simp only: runs_to_condition_iff c16 if_False if_True)
            apply (rule RC)
            using lt l16 ok(3) a16 by simp_all
        next
          case F17: False
          show ?thesis
          proof (cases "sy = 17")
            case True
            have W: "unat (3 :: 32 word) \<le> 16" "(3::nat) = unat (3 :: 32 word)" and M: "(7 :: 32 word) = mask (unat (3 :: 32 word))"
              and C: "unat (3 :: 32 word) + 2 ^ unat (3 :: 32 word) \<le> 139"
              by (simp_all add: mask_def)
            have c17: "\<not> (of_nat 17 :: 32 word) < 0x10" "(of_nat 17 :: 32 word) \<noteq> 0x10" "(of_nat 17 :: 32 word) = 0x11"
              "((0x11 :: 32 word) < 0x10) = False" "((0x11 :: 32 word) = 0x10) = False" "((0x11 :: 32 word) = 0x11) = True"
              by simp_all
            have sp: "?RL = read_lens bt (unat n) (bytes_bits cs) (j1 + unat (3 :: 32 word)) (unat (0 :: 32 word))
                (acc @ replicate (unat (3 :: 32 word) + r) (unat (0 :: 32 word)))"
              if "length acc + (unat (3 :: 32 word) + r) \<le> unat n" "j1 + unat (3 :: 32 word) \<le> 8 * length cs"
                "get_bits (bytes_bits cs) j1 (unat (3 :: 32 word)) = Some (r, j1 + unat (3 :: 32 word))" for r
              using rls_z3[OF lt, of bt "bytes_bits cs" j j1 r "j1 + 3" "unat l"] ok(7) that True by simp
            note RC = rep_caseT[OF ok(4,5) lt' llt W M C i0 ia _ n316 la sp]
            show ?thesis
              unfolding ok(1) True
              apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
              apply (simp only: runs_to_condition_iff c17 if_False if_True)
              apply (rule RC)
              using lt ok(3) a16 by simp_all
          next
            case F18: False
            have W: "unat (7 :: 32 word) \<le> 16" "(7::nat) = unat (7 :: 32 word)" and M: "(0x7F :: 32 word) = mask (unat (7 :: 32 word))"
              and C: "unat (0xB :: 32 word) + 2 ^ unat (7 :: 32 word) \<le> 139"
              by (simp_all add: mask_def)
            have sy18: "18 \<le> sy"
              using F16 F17 F18 by simp
            have c18: "\<not> (of_nat sy :: 32 word) < 0x10" "(of_nat sy :: 32 word) \<noteq> 0x10" "(of_nat sy :: 32 word) \<noteq> 0x11"
              using usy sy18 by (auto simp: word_less_nat_alt)
            have sp: "?RL = read_lens bt (unat n) (bytes_bits cs) (j1 + unat (7 :: 32 word)) (unat (0 :: 32 word))
                (acc @ replicate (unat (0xB :: 32 word) + r) (unat (0 :: 32 word)))"
              if "length acc + (unat (0xB :: 32 word) + r) \<le> unat n" "j1 + unat (7 :: 32 word) \<le> 8 * length cs"
                "get_bits (bytes_bits cs) j1 (unat (7 :: 32 word)) = Some (r, j1 + unat (7 :: 32 word))" for r
              using rls_z7[OF lt, of bt "bytes_bits cs" j sy j1 r "j1 + 7" "unat l"] ok(7) that sy18 by simp
            note RC = rep_caseT[OF ok(4,5) lt' llt W M C i0 ia _ n316 la sp]
            show ?thesis
              unfolding ok(1)
              apply (simp only: Result_eq_Result Result_neq_Exn res_exc_triv simp_thms prod.case case_exception_or_result_Result)
              apply (simp only: runs_to_condition_iff c18 if_False if_True)
              apply (rule RC)
              using lt ok(3) a16 by simp_all
          qed
        qed
      qed
    qed
  qed
  done

theorem rl_loopT:
  fixes s :: lifted_globals and n tlb :: "32 word" and bl :: int
  assumes tabs: "blT bt (nat bl) tlb (pool_of s)" and b: "0 \<le> bl" "bl \<le> 16"
    and st: "dec_statel cs obs i os b0 k0 w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and n316: "unat n \<le> 316"
    and sl: "rl_slots tlp blp tdp tlb bl s" and mm: "m = UCAST(16 \<rightarrow> 32) (mask_bits.[nat bl])"
  shows "whileLoop (\<lambda>(b, i, k, l) s. word_of_int i < n) (rl_body tlp blp tdp m n w) (b0, 0, k0, 0) \<bullet> s
    \<lbrace>\<lambda>r t. r = Exn 1 \<or> r = Exn 2 \<or> (\<exists>b' i2 k' l' j' lens. r = Result (b', i2, k', l') \<and> dec_statel cs obs j' os b' k' w t \<and>
      (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> i \<le> j' \<and> length lens = unat n \<and> (\<forall>k < unat n. aview (ll_'' t) k = lens ! k) \<and>
      (\<forall>x \<in> set lens. x < 16) \<and>
      loerase t = loerase s \<and> (j' \<le> 8 * length cs \<longrightarrow> read_lens bt (unat n) (bytes_bits cs) i 0 [] = Some (lens, j')))\<rbrace>"
proof -
  let ?RL = "read_lens bt (unat n) (bytes_bits cs) i 0 []"
  define W where "W = (\<lambda>(v :: ulg \<times> int \<times> 32 word \<times> 32 word) (t :: lifted_globals). case v of (b, i2, k, l) \<Rightarrow>
    \<exists>j2 acc2. dec_statel cs obs j2 os b k w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> i \<le> j2 \<and>
    (j2 \<le> 8 * length cs \<longrightarrow> ?RL = read_lens bt (unat n) (bytes_bits cs) j2 (unat l) acc2) \<and> 0 \<le> i2 \<and> nat i2 = length acc2 \<and>
    length acc2 \<le> unat n \<and> (\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k) \<and> unat l < 16 \<and> (\<forall>x \<in> set acc2. x < 16))"
  define LI where "LI = (\<lambda>(r :: (int option, ulg \<times> int \<times> 32 word \<times> 32 word) exception_or_result) (t :: lifted_globals).
    r = Exn 1 \<or> r = Exn 2 \<or> (loerase t = loerase s \<and> rl_slots tlp blp tdp tlb bl t \<and> (\<forall>e. r \<noteq> Exn e) \<and> (\<forall>v. r = Result v \<longrightarrow> W v t)))"
  have init: "W (b0, 0, k0, 0) s"
    unfolding W_def using st oc by auto
  have wi: "(word_of_int i2 :: 32 word) < n \<longleftrightarrow> nat i2 < unat n" if "0 \<le> i2" "nat i2 \<le> unat n" for i2
  proof -
    have e: "(word_of_int i2 :: 32 word) = of_nat (nat i2)"
      using that by simp
    have "unat (of_nat (nat i2) :: 32 word) = nat i2"
      by (rule unat_of_nat_eq) (use that n316 in simp)
    then show ?thesis
      unfolding e by (simp add: word_less_nat_alt)
  qed
  show ?thesis
    apply (rule runs_to_whileLoop_exn[where I = LI and
          R = "measure (\<lambda>(v :: ulg \<times> int \<times> 32 word \<times> 32 word, t :: lifted_globals). unat n - nat (fst (snd v)))"])
    subgoal by simp
    subgoal unfolding LI_def using init sl by simp
    subgoal premises p for v t
    proof -
      obtain b2 i2 k2 l2 where v: "v = (b2, i2, k2, l2)"
        by (cases v) auto
      have nl: "\<not> word_of_int i2 < n" and lt: "loerase t = loerase s" and w: "W (b2, i2, k2, l2) t"
        using p unfolding LI_def v by simp_all
      obtain j2 acc2 where w1: "dec_statel cs obs j2 os b2 k2 w t" "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" "i \<le> j2"
        "j2 \<le> 8 * length cs \<longrightarrow> ?RL = read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2" "0 \<le> i2" "nat i2 = length acc2"
        "length acc2 \<le> unat n" "\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k" "\<forall>x \<in> set acc2. x < 16"
        using w unfolding W_def by auto
      have len: "length acc2 = unat n"
        using nl wi[OF w1(5)] w1(6,7) by simp
      have d: "read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2 = Some (acc2, j2)"
        using len by (subst read_lens.simps) simp
      show ?thesis
        apply (rule disjI2, rule disjI2)
        apply (rule exI[of _ b2])
        apply (rule exI[of _ i2])
        apply (rule exI[of _ k2])
        apply (rule exI[of _ l2])
        apply (rule exI[of _ j2])
        apply (rule exI[of _ acc2])
        unfolding v using w1 len d lt by auto
    qed
    subgoal premises p for e t
      using p unfolding LI_def by auto
    subgoal premises p for v t
    proof -
      obtain b2 i2 k2 l2 where v: "v = (b2, i2, k2, l2)"
        by (cases v) auto
      have il: "word_of_int i2 < n" and lt: "loerase t = loerase s" and w: "W (b2, i2, k2, l2) t"
        and slt: "rl_slots tlp blp tdp tlb bl t"
        using p unfolding LI_def v by simp_all
      have qn: "tlp \<noteq> tdp" "mptr blp \<noteq> tdp" and hq: "heap_w32 t tlp = tlb" "heap_w32 t (mptr blp) = word_of_int bl"
        using slt by (auto simp: rl_slots_def)
      obtain j2 acc2 where w1: "dec_statel cs obs j2 os b2 k2 w t" "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" "i \<le> j2"
        "j2 \<le> 8 * length cs \<longrightarrow> ?RL = read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2" "0 \<le> i2" "nat i2 = length acc2"
        "length acc2 \<le> unat n" "\<forall>k < length acc2. aview (ll_'' t) k = acc2 ! k" "unat l2 < 16"
        "\<forall>x \<in> set acc2. x < 16"
        using w unfolding W_def by auto
      have ltn: "length acc2 < unat n"
        using il wi[OF w1(5)] w1(6,7) by simp
      have tabs': "blT bt (nat bl) tlb (pool_of t)"
        using tabs loerase_sel(1)[OF lt] by simp
      show ?thesis
        unfolding v
        apply (rule runs_to_weaken[OF runs_to_of_runs_to_partial_runs_to'[OF rl_stepT[OF tabs' b w1(1,2,5,6) ltn n316 w1(8,9,10) slt mm]
              runs_to_partial_conj[OF runs_to_partial_of_runs_to[OF rl_stepT[OF tabs' b w1(1,2,5,6) ltn n316 w1(8,9,10) slt mm]]
                runs_to_partial_conj[OF wstD[OF wst_rl_body[OF qn(1)] hq(1)] wstD[OF wst_rl_body[OF qn(2)] hq(2)]]]]])
        subgoal premises q0 for r u
        proof -
          have q: "rlqT obs bt (unat n) cs os j2 (read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2) acc2 w t r u"
            and hu: "heap_w32 u tlp = tlb" "heap_w32 u (mptr blp) = word_of_int bl"
            using q0 by simp_all
          have slu: "rl_slots tlp blp tdp tlb bl u"
            using slt hu by (simp add: rl_slots_def)
          from q consider (e) "r = Exn 1 \<or> r = Exn 2" | (ok) "loerase u = loerase t" "\<exists>b3 i3 k3 l3 j3 acc3. r = Result (b3, i3, k3, l3) \<and>
              dec_statel cs obs j3 os b3 k3 w u \<and> (outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0) \<and> j2 < j3 \<and>
              (j3 \<le> 8 * length cs \<longrightarrow> read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2 =
                 read_lens bt (unat n) (bytes_bits cs) j3 (unat l3) acc3) \<and>
              0 \<le> i3 \<and> nat i3 = length acc3 \<and> length acc2 < length acc3 \<and> length acc3 \<le> unat n \<and>
              (\<forall>k < length acc3. aview (ll_'' u) k = acc3 ! k) \<and> unat l3 < 16 \<and> (\<forall>x \<in> set acc3. x < 16)"
            unfolding rlqT_def by blast
          then show ?thesis
          proof cases
            case e
            then show ?thesis
              unfolding LI_def by auto
          next
            case ok
            obtain b3 i3 k3 l3 j3 acc3 where q1: "r = Result (b3, i3, k3, l3)"
              "dec_statel cs obs j3 os b3 k3 w u" "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" "j2 < j3"
              "j3 \<le> 8 * length cs \<longrightarrow> read_lens bt (unat n) (bytes_bits cs) j2 (unat l2) acc2 =
                 read_lens bt (unat n) (bytes_bits cs) j3 (unat l3) acc3"
              "0 \<le> i3" "nat i3 = length acc3" "length acc2 < length acc3" "length acc3 \<le> unat n"
              "\<forall>k < length acc3. aview (ll_'' u) k = acc3 ! k" "unat l3 < 16" "\<forall>x \<in> set acc3. x < 16"
              using ok(2) by blast
            have sp3: "j3 \<le> 8 * length cs \<longrightarrow> ?RL = read_lens bt (unat n) (bytes_bits cs) j3 (unat l3) acc3"
              using q1(4,5) w1(4) by auto
            have "W (b3, i3, k3, l3) u"
              unfolding W_def prod.case
              apply (rule exI[of _ j3])
              apply (rule exI[of _ acc3])
              using q1 sp3 w1(3) by simp
            moreover have "unat n - nat i3 < unat n - nat i2"
              using q1(7,8,9) w1(6) by simp
            ultimately show ?thesis
              using q1(1) ok(1) lt slu unfolding LI_def by auto
          qed
        qed
        done
    qed
    done
qed


subsection \<open>Building the tables of a dynamic block\<close>

lemma okbT:
  fixes ls :: "nat list"
  assumes hk: "huft_ok ls" and mm: "8 \<le> m0 \<or> length ls < 2 ^ Suc m0" and m: "1 \<le> m0" "m0 \<le> 15"
    and Nl: "length ls \<le> Nmax" and Nm: "Nmax < 2 ^ Suc m0" and us: "used + tb Nmax 15 m0 \<le> 0x3FFFF"
  defines "G \<equiv> fold max ls 0"
  defines "j0 \<equiv> LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0"
  defines "L \<equiv> min (max m0 j0) G"
  defines "y \<equiv> 2 ^ G - kraft G ls"
  shows "kraft G ls \<le> 2 ^ G \<and> tb (length (hks ls G y)) G L \<le> tb Nmax 15 m0 \<and>
    ((kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L) \<and>
    used + 3 \<le> 0x3FFFF \<and> used + tb (length (hks ls G y)) G L \<le> 0x3FFFF"
proof -
  have tbg: "2 ^ m0 + 1 \<le> tb Nmax 15 m0"
    by (rule tb_ge)
  have p2: "(2::nat) \<le> 2 ^ m0"
    using m(1) by (metis power_one_right power_increasing zero_less_numeral one_le_numeral)
  have b3: "used + 3 \<le> 0x3FFFF"
    using us tbg p2 by linarith
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  have hk': "G \<le> 15" "kraft G ls = 2 ^ G \<or> (kraft G ls < 2 ^ G \<and> G \<le> 1)"
    using hk unfolding huft_ok_def G_def Let_def by simp_all
  have kr: "kraft G ls \<le> 2 ^ G"
    using hk'(2) by auto
  show ?thesis
  proof (cases "\<exists>x \<in> set ls. x \<noteq> 0")
    case True
    obtain x where x: "x \<in> set ls" "x \<noteq> 0"
      using True by blast
    have G0: "0 < G"
      using lsG x by fastforce
    have cx: "1 \<le> x \<and> count_list ls x \<noteq> 0"
      using x by (simp add: count_list_0_iff)
    have L1: "1 \<le> L"
      unfolding L_def using m(1) G0 by simp
    have few: "(kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L"
    proof (cases "G \<le> max m0 j0")
      case True
      then show ?thesis
        unfolding L_def by simp
    next
      case False
      then have LM: "L = max m0 j0"
        unfolding L_def by (auto simp: min_def max_def)
      show ?thesis
      proof (cases "8 \<le> m0")
        case True
        then show ?thesis
          using LM hk'(1) by (simp add: max_def)
      next
        case False
        then have ls2: "length ls < 2 ^ Suc m0"
          using mm by simp
        have "(2::nat) ^ Suc m0 \<le> 2 ^ Suc L"
          using LM by (intro power_increasing) simp_all
        then have "length (syms ls G) < 2 ^ Suc L"
          using ls2 length_syms_le[of ls G] by linarith
        moreover have "kraft G ls = 2 ^ G"
          using hk'(2) \<open>\<not> G \<le> max m0 j0\<close> m(1) by auto
        ultimately show ?thesis
          by simp
      qed
    qed
    have TV: "tb (length (hks ls G y)) G L \<le> tb Nmax 15 m0"
      using tb_valid[OF hk True Nl Nm m] unfolding G_def L_def j0_def y_def .
    show ?thesis
      using kr TV few b3 us by linarith
  next
    case False
    have G0: "G = 0"
      using lsG False unfolding G_def using fold_max_in[of ls 0] by auto
    have L0: "L = 0"
      unfolding L_def G0 by simp
    have t2: "tb M 0 0 = 2" for M
      unfolding tb_def by simp
    have "tb (length (hks ls G y)) G L = 2"
      unfolding G0 L0 by (rule t2)
    then show ?thesis
      using kr G0 L0 b3 us tbg p2 by simp
  qed
qed

lemma code_buildT:
  fixes y :: lifted_globals and b n sa :: "32 word" and d e :: "16 word ptr" and vf :: "nat \<Rightarrow> nat \<times> nat"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' y) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and l15: "\<forall>x \<in> set ls. x \<le> 15"
    and m: "slv y m = of_nat m0" "1 \<le> m0" "m0 \<le> 9" and mm: "8 \<le> m0 \<or> length ls < 2 ^ Suc m0"
    and Nl: "length ls \<le> Nmax" and Nm: "Nmax < 2 ^ Suc m0"
    and vt: "IS_VALID(32 word) y tp" and vm: "IS_VALID(32 word) y (mptr m)" and tm: "tp \<noteq> mptr m"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) y (e +\<^sub>p int k) \<and> IS_VALID(16 word) y (d +\<^sub>p int k)"
    and us: "unat (huft_used_'' y) = used" "used + tb Nmax 15 m0 \<le> 0x3FFFF" and pv: "pool_valid y"
    and ok: "\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> (v < lim \<longrightarrow> symv (heap_w16 y) sa d e v = vf v) \<and>
      (lim \<le> v \<longrightarrow> fst (symv (heap_w16 y) sa d e v) = 99)"
    and vf16: "\<forall>v < lim. fst (vf v) \<le> 16"
  shows "huft_build' b n sa d e tp m \<bullet> y \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or> (huft_ok ls \<and> hbe t = hbe y \<and>
      (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p) \<and> 2 \<le> unat (heap_w32 t tp) \<and>
      (\<exists>L. slv t m = of_nat L \<and> 1 \<le> L \<and> L \<le> 16 \<and>
        ((\<exists>G V. G = fold max ls 0 \<and> tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and> 1 \<le> G \<and>
            (G \<le> m0 \<longrightarrow> G \<le> L) \<and> vals_ok ls G V lim vf) \<or>
         ((\<forall>x \<in> set ls. x = 0) \<and> L = 1 \<and> unat (heap_w32 t tp) + 1 \<le> unat (huft_used_'' t) \<and> (\<forall>j < 2. \<exists>nn tt. pool_of t (unat (heap_w32 t tp) + j) = Some (99, 1, nn, tt))))) \<and>
      unat (huft_used_'' t) \<le> used + tb Nmax 15 m0 \<and> pool_valid t \<and> (\<forall>x \<le> used. pool_of t x = pool_of y x))\<rbrace>"
proof -
  define G where "G = fold max ls 0"
  define j0 where "j0 = (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)"
  define L where "L = min (max m0 j0) G"
  define y0 where "y0 = 2 ^ G - kraft G ls"
  have m15: "m0 \<le> 15"
    using m(3) by simp
  have us': "unat (huft_used_'' y) = used" "used \<le> 0x3FFFF"
    using us by simp_all
  have tbg: "2 ^ m0 + 1 \<le> tb Nmax 15 m0"
    by (rule tb_ge)
  have p2: "(2::nat) \<le> 2 ^ m0"
    using m(2) by (metis power_one_right power_increasing zero_less_numeral one_le_numeral)
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  note OB = okbT[OF _ mm m(2) m15 Nl Nm us(2)]
  show ?thesis
    apply (rule runs_to_weaken[OF huft_build_tabT[OF ls n l15 m vt vm tm sy us' pv]])
    subgoal using OB by blast
    subgoal premises p for r t
    proof (cases "r = Result 0")
      case False
      then show ?thesis
        by simp
    next
      case True
      have hk: "huft_ok ls"
        using p True by blast
      have ob: "kraft G ls \<le> 2 ^ G" "tb (length (hks ls G y0)) G L \<le> tb Nmax 15 m0"
        "(kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L"
        "used + 3 \<le> 0x3FFFF" "used + tb (length (hks ls G y0)) G L \<le> 0x3FFFF"
        using OB[OF hk] unfolding G_def L_def j0_def y0_def by simp_all
      have frt: "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p"
        using p ob unfolding G_def L_def j0_def y0_def by blast
      have AB: "(G = 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
          (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
          (\<forall>x \<le> used. pool_of t x = pool_of y x) \<and> hbe t = hbe y) \<or>
        (0 < G \<and> hbe t = hbe y \<and> slv t m = of_nat L \<and>
          (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
            (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 y) sa d e v) \<and>
            (\<forall>m < length (hks ls G y0). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0))) \<and>
          unat (huft_used_'' t) \<le> used + tb (length (hks ls G y0)) G L \<and> pool_valid t \<and>
          (\<forall>x \<le> used. pool_of t x = pool_of y x))"
        using p ob unfolding G_def L_def j0_def y0_def by blast
      then show ?thesis
      proof
        assume A: "G = 0 \<and> slv t m = 1 \<and> unat (huft_used_'' t) = used + 3 \<and> unat (heap_w32 t tp) = used + 2 \<and>
          (\<forall>j < 2. \<exists>nn tt. pool_of t (used + 2 + j) = Some (99, 1, nn, tt)) \<and> pool_valid t \<and>
          (\<forall>x \<le> used. pool_of t x = pool_of y x) \<and> hbe t = hbe y"
        have z: "\<forall>x \<in> set ls. x = 0"
          using lsG A by auto
        have u3: "unat (huft_used_'' t) \<le> used + tb Nmax 15 m0"
          using A tbg p2 by linarith
        show ?thesis
          apply (rule disjI2)
          apply (intro conjI)
          subgoal by (rule hk)
          subgoal using A by blast
          subgoal by (rule frt)
          subgoal using A by simp
          subgoal
            apply (rule exI[of _ 1])
            using A z by simp
          subgoal by (rule u3)
          subgoal using A by blast
          subgoal using A by blast
          done
      next
        assume B: "0 < G \<and> hbe t = hbe y \<and> slv t m = of_nat L \<and>
          (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
            (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 y) sa d e v) \<and>
            (\<forall>m < length (hks ls G y0). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0))) \<and>
          unat (huft_used_'' t) \<le> used + tb (length (hks ls G y0)) G L \<and> pool_valid t \<and>
          (\<forall>x \<le> used. pool_of t x = pool_of y x)"
        obtain V where tV: "tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t))"
          and sv: "\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 y) sa d e v"
          and dm: "\<forall>m < length (hks ls G (2 ^ G - kraft G ls)). length (syms ls G) \<le> m \<longrightarrow> V m = (99, 0)"
          using B unfolding y0_def by blast
        have G1: "1 \<le> G"
          using B by simp
        have vo: "vals_ok ls G V lim vf"
          by (rule vals_ok_symv[OF G1 lsG sv dm ok vf16])
        have G15: "G \<le> 15"
          using hk unfolding huft_ok_def G_def Let_def by simp
        have L1: "1 \<le> L" "L \<le> G"
          unfolding L_def using m(2) G1 by simp_all
        have GL: "G \<le> m0 \<longrightarrow> G \<le> L"
          unfolding L_def by simp
        have t2: "2 \<le> unat (heap_w32 t tp)"
          by (rule tab_ok_pos[OF tV])
        have u3: "unat (huft_used_'' t) \<le> used + tb Nmax 15 m0"
          using B ob(2) by linarith
        show ?thesis
          apply (rule disjI2)
          apply (intro conjI)
          subgoal by (rule hk)
          subgoal using B by blast
          subgoal by (rule frt)
          subgoal by (rule t2)
          subgoal
            apply (rule exI[of _ L])
            apply (intro conjI)
            subgoal using B by blast
            subgoal by (rule L1(1))
            subgoal using L1(2) G15 by simp
            apply (rule disjI1)
            apply (rule exI[of _ G])
            apply (rule exI[of _ V])
            using tV G1 GL vo G_def by simp
          subgoal by (rule u3)
          subgoal using B by blast
          subgoal using B by blast
          done
      qed
    qed
    done
qed

lemma bl_loop1T:
  fixes s :: lifted_globals and nb :: "32 word"
  assumes st: "dec_statel cs obs j os b0 k0 w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0" and nb: "unat nb \<le> 19"
  defines "cl \<equiv> map (\<lambda>k. pbits cs (j + 3 * k) 3) [0..<unat nb]"
  shows "whileLoop (\<lambda>(ba, j, k) s. j < nb) (bl_body w) (b0, 0, k0) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', nb, k') \<and> dec_statel cs obs (j + 3 * unat nb) os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and>
      loerase t = loerase s \<and>
      (\<forall>k < unat nb. aview (ll_'' t) (Deflate_Spec.border ! k) = cl ! k) \<and>
      (\<forall>k. unat nb \<le> k \<longrightarrow> k < 19 \<longrightarrow> aview (ll_'' t) (Deflate_Spec.border ! k) = aview (ll_'' s) (Deflate_Spec.border ! k))\<rbrace>"
proof -
  define B where "B = Deflate_Spec.border"
  have Bd: "\<And>a b. a < 19 \<Longrightarrow> b < 19 \<Longrightarrow> B ! a = B ! b \<longleftrightarrow> a = b"
    unfolding B_def using border_facts(1,2) by (simp add: nth_eq_iff_index_eq)
  define I where "I = (\<lambda>(v :: ulg \<times> 32 word \<times> 32 word) (t :: lifted_globals). case v of (b, jw, k) \<Rightarrow>
    unat jw \<le> unat nb \<and> dec_statel cs obs (j + 3 * unat jw) os b k w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> loerase t = loerase s \<and>
    (\<forall>k < unat jw. aview (ll_'' t) (B ! k) = cl ! k) \<and>
    (\<forall>k. unat jw \<le> k \<longrightarrow> k < 19 \<longrightarrow> aview (ll_'' t) (B ! k) = aview (ll_'' s) (B ! k)))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>(v :: ulg \<times> 32 word \<times> 32 word, t :: lifted_globals). unat nb - unat (fst (snd v)))"])
    subgoal by simp
    subgoal unfolding I_def using st oc by simp
    subgoal premises p for v t
    proof -
      obtain b jw k where v: "v = (b, jw, k)"
        by (cases v) auto
      have "unat jw = unat nb"
        using p unfolding I_def v by (simp add: word_less_nat_alt)
      then have "jw = nb"
        by (metis word_unat_eq_iff)
      then show ?thesis
        using p unfolding I_def B_def v by auto
    qed
    subgoal premises p for v t
    proof -
      obtain b jw k where v: "v = (b, jw, k)"
        by (cases v) auto
      have jl: "jw < nb" and il: "unat jw \<le> unat nb" and stt: "dec_statel cs obs (j + 3 * unat jw) os b k w t"
        and ot: "outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0" and lt: "loerase t = loerase s"
        and done1: "\<forall>k < unat jw. aview (ll_'' t) (B ! k) = cl ! k"
        and rest: "\<forall>k. unat jw \<le> k \<longrightarrow> k < 19 \<longrightarrow> aview (ll_'' t) (B ! k) = aview (ll_'' s) (B ! k)"
        using p unfolding I_def v by simp_all
      have ujl: "unat jw < unat nb"
        using jl by (simp add: word_less_nat_alt)
      have j19: "unat jw < 19"
        using ujl nb by simp
      have bv: "unat (Gzip_C.border.[unat jw]) = B ! unat jw"
        unfolding B_def by (rule border_val[OF j19])
      have b19: "B ! unat jw < 19"
        unfolding B_def by (rule border_lt[OF j19])
      have clv: "cl ! unat jw = pbits cs (j + 3 * unat jw) 3"
        unfolding cl_def using ujl by simp
      have W3: "unat (3 :: 32 word) \<le> 16" and M7: "(7 :: 32 word) = mask (unat (3 :: 32 word))"
        by (simp_all add: mask_def)
      have ui1: "unat (jw + 1) = Suc (unat jw)"
      proof -
        have "unat (jw + 1) = unat jw + unat (1 :: 32 word)"
          by (rule unat_add_lem[THEN iffD1]) (use j19 in simp)
        then show ?thesis
          by simp
      qed
      note NF = NBU_fieldp[OF stt ot W3 M7, simplified]
      show ?thesis
        unfolding v bl_body_def prod.case
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF NF])
        subgoal premises q for r u
        proof -
          obtain b1 k1 where r: "r = Result (b1, k1)" and mv: "u32_of_ulg b1 AND 7 = of_nat (cl ! unat jw)"
            and st1: "dec_statel cs obs (j + 3 * unat jw + 3) os (b1 >> 3) (k1 - 3) w u"
            and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" and e1: "dec_erase (oerase u) = dec_erase (oerase t)"
            using q clv by auto
          have llu: "ll_'' u = ll_'' t"
            using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
          have cl8: "cl ! unat jw < 8"
            using clv pbits_less[of cs "j + 3 * unat jw" 3] by simp
          define u1 where "u1 = ll_''_update (\<lambda>a. Arrays.update a (unat (Gzip_C.border.[unat jw])) (u32_of_ulg b1 AND 7)) u"
          have av1: "aview (ll_'' u1) = (aview (ll_'' t))(B ! unat jw := cl ! unat jw)"
            unfolding u1_def using aview_update[of "unat (Gzip_C.border.[unat jw])" "ll_'' u" "u32_of_ulg b1 AND 7"] bv b19 mv llu cl8
            by (simp add: unat_of_nat_eq)
          have i4: "\<forall>k < unat (jw + 1). aview (ll_'' u1) (B ! k) = cl ! k"
          proof (intro allI impI)
            fix k assume k: "k < unat (jw + 1)"
            show "aview (ll_'' u1) (B ! k) = cl ! k"
            proof (cases "k = unat jw")
              case True
              then show ?thesis
                using av1 by simp
            next
              case False
              then have kj: "k < unat jw"
                using k ui1 by simp
              have "B ! k \<noteq> B ! unat jw"
                using Bd[of k "unat jw"] kj j19 False by simp
              then show ?thesis
                using av1 done1 kj by simp
            qed
          qed
          have i5: "\<forall>k. unat (jw + 1) \<le> k \<longrightarrow> k < 19 \<longrightarrow> aview (ll_'' u1) (B ! k) = aview (ll_'' s) (B ! k)"
          proof (intro allI impI)
            fix k assume k: "unat (jw + 1) \<le> k" "k < 19"
            have "B ! k \<noteq> B ! unat jw"
              using Bd[of k "unat jw"] k j19 ui1 by simp
            then show "aview (ll_'' u1) (B ! k) = aview (ll_'' s) (B ! k)"
              using av1 rest k ui1 by simp
          qed
          have e3: "j + 3 * unat (jw + 1) = j + 3 * unat jw + 3"
            using ui1 by simp
          have st1': "dec_statel cs obs (j + 3 * unat (jw + 1)) os (b1 >> 3) (k1 - 3) w u1"
            unfolding e3 u1_def using st1 by simp
          have o1': "outcnt_'' u1 = w \<or> src_eof_'' u1 \<noteq> 0 \<and> outcnt_'' u1 = 0" and l1': "loerase u1 = loerase s"
            using o1 loerase_dec[OF e1] lt by (simp_all add: u1_def)
          have il1: "unat (jw + 1) \<le> unat nb"
            using ui1 ujl by simp
          have II: "I (b1 >> 3, jw + 1, k1 - 3) u1"
            unfolding I_def prod.case using il1 st1' o1' l1' i4 i5 by blast
          have MM: "unat nb - unat (jw + 1) < unat nb - unat jw"
            using ui1 ujl by simp
          show ?thesis
            unfolding r
            apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case)
            apply runs_to_vcg
            subgoal using bv b19 by (simp add: word_less_nat_alt)
            subgoal using j19 by (simp add: word_less_nat_alt)
            apply (fold u1_def)
            apply (simp add: II)
            by (rule MM)
        qed
        done
    qed
    done
qed


lemma res_unit_ex: "\<exists>v. (r :: (unit, 'a) exception_or_result) = Result v"
  by (cases r) (auto simp: default_unit_def)

lemma unless_throw_runs:
  fixes f :: "(int, 'a, lifted_globals) exn_monad"
  assumes "v \<noteq> 0" "Q (Exn v) s"
  shows "(do { unless (v = 0) (do { liftE (when (v = 1) skip); throw v }); f }) \<bullet> s \<lbrace>Q\<rbrace>"
  using assms by runs_to_vcg simp_all

lemma gets2_unless_throw_runs:
  fixes g :: "32 word \<Rightarrow> int \<Rightarrow> (int, 'a, lifted_globals) exn_monad"
  assumes "v \<noteq> 0" "Q (Exn v) s"
  shows "(do { tl \<leftarrow> gets f1; bl \<leftarrow> gets f2; unless (v = 0) (do { liftE (when (v = 1) skip); throw v }); g tl bl }) \<bullet> s \<lbrace>Q\<rbrace>"
  using assms by runs_to_vcg simp_all

lemma dyn_tailT:
  fixes y :: lifted_globals and nl nd :: "32 word"
  assumes lt: "lt = map (\<lambda>i. aview (ll_'' y) (unat (0 :: 32 word) + i)) [0..<unat nl]"
    and dt: "dt = map (\<lambda>i. aview (ll_'' y) (unat nl + i)) [0..<unat nd]"
    and nl: "257 \<le> unat nl" "unat nl \<le> 286" and nd: "1 \<le> unat nd" "unat nd \<le> 30"
    and l15: "\<forall>x \<in> set lt. x \<le> 15" "\<forall>x \<in> set dt. x \<le> 15"
    and st: "dec_state cs obs j os y"
    and us: "unat (huft_used_'' y) = u" "u \<le> 5317" and pv: "pool_valid y" and ct: "ctabs_ok y"
    and RL: "8 * length cs < R" and bud: "length obs + length os + 258 * (R - j) \<le> out_lim"
    and v: "IS_VALID(32 word) y tlp" "IS_VALID(32 word) y tdp" "IS_VALID(32 word) y (mptr blp)" "IS_VALID(32 word) y (mptr bdp)"
    and ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr blp" "tdp \<noteq> mptr blp" "tlp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp" "mptr blp \<noteq> mptr bdp"
  shows "dyn_tail tlp tdp blp bdp nl nd \<bullet> y \<lbrace>\<lambda>r t. (\<exists>e. r = Exn e \<and> e \<noteq> 0) \<or> (r = Exn 0 \<and> (\<exists>i' os' toks. dec_state cs obs i' os' t \<and> j < i' \<and>
      lz_decode toks os = Some os' \<and> length obs + length os' + 258 * (R - i') \<le> out_lim \<and> huft_ok lt \<and> huft_ok dt \<and>
      (i' \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) j = Some (toks, i')) \<and>
      dst_cap_'' t = dst_cap_'' y \<and> pool_valid t \<and> ble t = ble y \<and>
      (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 y p)))\<rbrace>"
proof -
  define y1 where "y1 = heap_w32_update (\<lambda>h. h(mptr blp := UCAST(32 signed \<rightarrow> 32) lbits)) y"
  have vy1: "IS_VALID(32 word) y1 tlp" "IS_VALID(32 word) y1 (mptr blp)"
    using v by (simp_all add: y1_def)
  have lt1: "lt = map (\<lambda>i. aview (ll_'' y1) (unat (0 :: 32 word) + i)) [0..<unat nl]"
    using lt by (simp add: y1_def)
  have n: "1 \<le> unat nl" "unat (0 :: 32 word) + unat nl \<le> 316" "unat nl \<le> 288"
    using nl by simp_all
  have m: "slv y1 blp = of_nat 9" "1 \<le> (9::nat)" "(9::nat) \<le> 9"
    by (simp_all add: y1_def lbits_def)
  have mm: "8 \<le> (9::nat) \<or> length lt < 2 ^ Suc 9"
    by simp
  have ct1: "ctabs_ok y1"
    using ct by (simp add: y1_def)
  have sy: "\<forall>k. unat (0x101 :: 32 word) + k < unat nl \<longrightarrow> IS_VALID(16 word) y1 (LEp +\<^sub>p int k) \<and> IS_VALID(16 word) y1 (LBp +\<^sub>p int k)"
  proof (intro allI impI)
    fix k assume "unat (0x101 :: 32 word) + k < unat nl"
    then have k: "k < 31"
      using nl by simp
    have "tab16 y1 LBp cplens_v" "tab16 y1 LEp cplext_v"
      using ct1 by (simp_all add: ctabs_ok_def)
    then show "IS_VALID(16 word) y1 (LEp +\<^sub>p int k) \<and> IS_VALID(16 word) y1 (LBp +\<^sub>p int k)"
      using k tab16_at(2) by simp
  qed
  have us1: "unat (huft_used_'' y1) = u" "u + tb 288 15 9 \<le> 0x3FFFF"
    using us tb_values(1) by (simp_all add: y1_def)
  have pv1: "pool_valid y1"
    using pv by (simp add: y1_def pool_valid_upd)
  have Nl: "length lt \<le> 288"
    using lt nl by simp
  have Nm: "(288::nat) < 2 ^ Suc 9"
    by simp
  have okl: "\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> (v < 286 \<longrightarrow> symv (heap_w16 y1) 0x101 LBp LEp v = lit_v v) \<and>
      (286 \<le> v \<longrightarrow> fst (symv (heap_w16 y1) 0x101 LBp LEp v) = 99)"
    using symv_lit_v[OF ct1] lt nl by simp
  have vfl: "\<forall>v < 286. fst (lit_v v) \<le> 16"
  proof (intro allI impI)
    fix v :: nat assume v: "v < 286"
    show "fst (lit_v v) \<le> 16"
    proof (cases "v < 257")
      case False
      then have "len_extra ! (v - 257) \<le> 5"
        using v by (intro len_extra_le) simp
      then show ?thesis
        using False by (simp add: lit_v_def)
    qed (simp add: lit_v_def)
  qed
  have vfd: "\<forall>v < 30. fst (dist_v v) \<le> 16"
  proof (intro allI impI)
    fix v :: nat assume "v < 30"
    then have "dist_extra ! v \<le> 13"
      by (rule dist_extra_le)
    then show "fst (dist_v v) \<le> 16"
      by (simp add: dist_v_def)
  qed
  note LB = code_buildT[OF lt1 n l15(1) m mm Nl Nm vy1 ne(2) sy us1 pv1 okl vfl]
  show ?thesis
    unfolding dyn_tail_def
    apply runs_to_vcg
    apply (fold y1_def)
    subgoal using ctabs_valid(1)[OF ct] by blast
    subgoal using ctabs_valid(2)[OF ct] by blast
    apply (rule runs_to_weaken[OF LB])
    subgoal premises q for r t1
    proof -
      from res_unit_ex[of r] obtain v where rv: "r = Result v" ..
      show ?thesis
        unfolding rv
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn simp_thms)
        subgoal
        proof (cases "v = 0")
      case False
      show ?thesis
        by (rule unless_throw_runs[OF False]) (simp add: False)
    next
      case True
      have r0: "r = Result 0"
        using rv True by simp
      have q1: "huft_ok lt" "hbe t1 = hbe y1" "2 \<le> unat (heap_w32 t1 tlp)"
        "unat (huft_used_'' t1) \<le> u + tb 288 15 9" "pool_valid t1" "\<forall>x \<le> u. pool_of t1 x = pool_of y1 x"
        using q r0 by simp_all
      have fr1: "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> heap_w32 t1 p = heap_w32 y1 p"
        using q r0 by simp
      have ht1: "heap_typing t1 = heap_typing y"
        using hbe_typing[OF q1(2)] by (simp add: y1_def)
      obtain Ll where L: "slv t1 blp = of_nat Ll" "1 \<le> Ll" "Ll \<le> 16"
        and TL: "(\<exists>G V. tab_ok lt G Ll V (pool_of t1) (unat (heap_w32 t1 tlp)) (unat (huft_used_'' t1)) \<and> 1 \<le> G \<and>
            (G \<le> 9 \<longrightarrow> G \<le> Ll) \<and> vals_ok lt G V 286 lit_v) \<or>
          ((\<forall>x \<in> set lt. x = 0) \<and> Ll = 1 \<and> unat (heap_w32 t1 tlp) + 1 \<le> unat (huft_used_'' t1) \<and>
            (\<forall>j < 2. \<exists>nn tt. pool_of t1 (unat (heap_w32 t1 tlp) + j) = Some (99, 1, nn, tt)))"
        using q r0 by blast
      define y2 where "y2 = heap_w32_update (\<lambda>h. h(mptr bdp := UCAST(32 signed \<rightarrow> 32) dbits)) t1"
      have vy2: "IS_VALID(32 word) y2 tdp" "IS_VALID(32 word) y2 (mptr bdp)"
        using v ht1 by (simp_all add: y2_def)
      have llt: "ll_'' t1 = ll_'' y"
        using hbe_ll[OF q1(2)] by (simp add: y1_def)
      have dt2: "dt = map (\<lambda>i. aview (ll_'' y2) (unat nl + i)) [0..<unat nd]"
        using dt llt by (simp add: y2_def)
      have n2: "1 \<le> unat nd" "unat nl + unat nd \<le> 316" "unat nd \<le> 288"
        using nl nd by simp_all
      have m2: "slv y2 bdp = of_nat 6" "1 \<le> (6::nat)" "(6::nat) \<le> 9"
        by (simp_all add: y2_def dbits_def)
      have mm2: "8 \<le> (6::nat) \<or> length dt < 2 ^ Suc 6"
        using dt nd by simp
      have Nl2: "length dt \<le> 30"
        using dt nd by simp
      have Nm2: "(30::nat) < 2 ^ Suc 6"
        by simp
      have ctt1: "ctabs_ok t1"
        using ctabs_ok_hbe[OF q1(2)] ct1 by simp
      have ct2: "ctabs_ok y2"
        using ctt1 by (simp add: y2_def)
      have sy2: "\<forall>k. unat (0 :: 32 word) + k < unat nd \<longrightarrow> IS_VALID(16 word) y2 (DEp +\<^sub>p int k) \<and> IS_VALID(16 word) y2 (DBp +\<^sub>p int k)"
      proof (intro allI impI)
        fix k assume "unat (0 :: 32 word) + k < unat nd"
        then have k: "k < 30"
          using nd by simp
        have "tab16 y2 DBp cpdist_v" "tab16 y2 DEp cpdext_v"
          using ct2 by (simp_all add: ctabs_ok_def)
        then show "IS_VALID(16 word) y2 (DEp +\<^sub>p int k) \<and> IS_VALID(16 word) y2 (DBp +\<^sub>p int k)"
          using k tab16_at(2) by simp
      qed
      have us2: "unat (huft_used_'' y2) = unat (huft_used_'' t1)" "unat (huft_used_'' t1) + tb 30 15 6 \<le> 0x3FFFF"
        using q1(4) us(2) tb_values(1,2) by (simp_all add: y2_def)
      have pv2: "pool_valid y2"
        using q1(5) by (simp add: y2_def pool_valid_upd)
      have okd: "\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> (v < 30 \<longrightarrow> symv (heap_w16 y2) 0 DBp DEp v = dist_v v) \<and>
          (30 \<le> v \<longrightarrow> fst (symv (heap_w16 y2) 0 DBp DEp v) = 99)"
        using symv_dist_v[OF ct2] dt nd by simp
      note DB = code_buildT[OF dt2 n2 l15(2) m2 mm2 Nl2 Nm2 vy2 ne(5) sy2 us2 pv2 okd vfd]
      have st1: "dec_state cs obs j os t1"
        using dec_state_hbe[OF q1(2)] st by (simp add: y1_def dec_state_upd)
      have dc1: "dst_cap_'' t1 = dst_cap_'' y"
        using hbe_dst_cap[OF q1(2)] by (simp add: y1_def)
      have bl1: "ble t1 = ble y"
        using ble_hbe[OF q1(2)] by (simp add: y1_def)
      show ?thesis
        unfolding True
        apply runs_to_vcg
        apply (fold y2_def)
        subgoal using ctabs_valid(3)[OF ctt1] by (simp add: y2_def)
        subgoal using ctabs_valid(4)[OF ctt1] by (simp add: y2_def)
        apply (rule runs_to_weaken[OF DB])
        subgoal premises q2 for r2 t2
        proof -
          from res_unit_ex[of r2] obtain v2 where rv2: "r2 = Result v2" ..
          show ?thesis
            unfolding rv2
            apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn simp_thms)
            subgoal
            proof (cases "v2 = 0")
          case False
          show ?thesis
            by (rule unless_throw_runs[OF False]) (simp add: False)
        next
          case True
          have r20: "r2 = Result 0"
            using rv2 True by simp
          have q3: "huft_ok dt" "hbe t2 = hbe y2" "pool_valid t2"
            "\<forall>x \<le> unat (huft_used_'' t1). pool_of t2 x = pool_of y2 x"
            using q2 r20 us2(1) by simp_all
          have fr2: "\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t2 p = heap_w32 y2 p"
            using q2 r20 by simp
          have g: "heap_w32 t2 tlp = heap_w32 t1 tlp" "heap_w32 t2 (mptr blp) = heap_w32 t1 (mptr blp)"
            using fr2 ne by (simp_all add: y2_def)
          obtain Ld where LD: "slv t2 bdp = of_nat Ld" "1 \<le> Ld" "Ld \<le> 16"
            and TD: "(\<exists>G V. tab_ok dt G Ld V (pool_of t2) (unat (heap_w32 t2 tdp)) (unat (huft_used_'' t2)) \<and> 1 \<le> G \<and>
                (G \<le> 6 \<longrightarrow> G \<le> Ld) \<and> vals_ok dt G V 30 dist_v) \<or>
              ((\<forall>x \<in> set dt. x = 0) \<and> Ld = 1 \<and> unat (heap_w32 t2 tdp) + 1 \<le> unat (huft_used_'' t2) \<and>
                (\<forall>j < 2. \<exists>nn tt. pool_of t2 (unat (heap_w32 t2 tdp) + j) = Some (99, 1, nn, tt)))"
            using q2 r20 by blast
          have sd: "sint (heap_w32 t2 (mptr blp)) = int Ll" "sint (heap_w32 t2 (mptr bdp)) = int Ld"
            using hm_sint[of t1 blp Ll] hm_sint[of t2 bdp Ld] L LD g(2) by simp_all
          have fr: "\<forall>x \<le> unat (huft_used_'' t1). pool_of t2 x = pool_of t1 x"
            using q3(4) by (simp add: y2_def pool_of_upd)
          have tabs: "icT lt dt Ll Ld (heap_w32 t1 tlp) (heap_w32 t2 tdp) (pool_of t2)"
            unfolding icT_def
          proof (rule conjI)
            show "(\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl (pool_of t2) (unat (heap_w32 t1 tlp)) ul \<and> 1 \<le> Gl \<and> vals_ok lt Gl Vl 286 lit_v) \<or>
                ((\<forall>x \<in> set lt. x = 0) \<and> Ll = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pool_of t2 (unat (heap_w32 t1 tlp) + j) = Some (99, 1, nn, tt)))"
              using TL
            proof
              assume "\<exists>G V. tab_ok lt G Ll V (pool_of t1) (unat (heap_w32 t1 tlp)) (unat (huft_used_'' t1)) \<and> 1 \<le> G \<and>
                  (G \<le> 9 \<longrightarrow> G \<le> Ll) \<and> vals_ok lt G V 286 lit_v"
              then obtain G V where g: "tab_ok lt G Ll V (pool_of t1) (unat (heap_w32 t1 tlp)) (unat (huft_used_'' t1))" "1 \<le> G"
                "vals_ok lt G V 286 lit_v"
                by blast
              have "tab_ok lt G Ll V (pool_of t2) (unat (heap_w32 t1 tlp)) (unat (huft_used_'' t1))"
                by (rule tab_ok_frame[OF g(1) fr])
              then show ?thesis
                using g(2,3) by blast
            next
              assume z: "(\<forall>x \<in> set lt. x = 0) \<and> Ll = 1 \<and> unat (heap_w32 t1 tlp) + 1 \<le> unat (huft_used_'' t1) \<and>
                (\<forall>j < 2. \<exists>nn tt. pool_of t1 (unat (heap_w32 t1 tlp) + j) = Some (99, 1, nn, tt))"
              have "\<forall>j < 2. \<exists>nn tt. pool_of t2 (unat (heap_w32 t1 tlp) + j) = Some (99, 1, nn, tt)"
              proof (intro allI impI)
                fix jj :: nat assume jj: "jj < 2"
                have "pool_of t2 (unat (heap_w32 t1 tlp) + jj) = pool_of t1 (unat (heap_w32 t1 tlp) + jj)"
                  using fr z jj by simp
                then show "\<exists>nn tt. pool_of t2 (unat (heap_w32 t1 tlp) + jj) = Some (99, 1, nn, tt)"
                  using z jj by simp
              qed
              then show ?thesis
                using z by blast
            qed
            show "(\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of t2) (unat (heap_w32 t2 tdp)) ud \<and> 1 \<le> Gd \<and> vals_ok dt Gd Vd 30 dist_v) \<or>
                ((\<forall>x \<in> set dt. x = 0) \<and> Ld = 1 \<and> (\<forall>j < 2. \<exists>nn tt. pool_of t2 (unat (heap_w32 t2 tdp) + j) = Some (99, 1, nn, tt)))"
              using TD by blast
          qed
          have st2: "dec_state cs obs j os t2"
            using dec_state_hbe[OF q3(2)] st1 by (simp add: y2_def dec_state_upd)
          have dc2: "dst_cap_'' t2 = dst_cap_'' y"
            using hbe_dst_cap[OF q3(2)] dc1 by (simp add: y2_def)
          have bl2: "ble t2 = ble y"
            using ble_hbe[OF q3(2)] bl1 by (simp add: y2_def)
          have bud2: "length obs + length os + 258 * (R - j) \<le> out_lim"
            using bud dc2 by simp
          note IC = inflate_codes_total[OF tabs st2 L(3) LD(3) RL bud2]
          show ?thesis
            unfolding True
            apply runs_to_vcg
            apply (simp only: sd g(1))
            apply (rule runs_to_weaken[OF IC])
            subgoal premises w for r3 t3
            proof (cases "r3 = Result 0")
              case False
              then show ?thesis
                by simp
            next
              case True
              obtain i' os' toks where w1: "dec_state cs obs i' os' t3" "j < i'" "lz_decode toks os = Some os'"
                "length obs + length os' + 258 * (R - i') \<le> out_lim"
                "i' \<le> 8 * length cs \<longrightarrow> inflate_codes lt dt (bytes_bits cs) j = Some (toks, i')"
                "pool_of t3 = pool_of t2" "dst_cap_'' t3 = dst_cap_'' t2" "doe t3 = doe t2"
                using w True by blast
              have h3: "heap_w32 t3 = heap_w32 t2"
                using arg_cong[OF w1(8), of heap_w32] by (simp add: doe_def dec_erase_def out_erase_def)
              have fr3: "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t3 p = heap_w32 y p"
                using h3 fr2 fr1 by (simp add: y1_def y2_def)
              show ?thesis
                using True w1 dc2 bl2 q1(1) q3(1,3) pool_valid_pool_of[OF w1(6) q3(3)] ble_doe[OF w1(8)] fr3
                by simp blast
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


subsection \<open>The dynamic block\<close>

lemma get_bits_list_pbits:
  "i + w * n \<le> 8 * length cs \<Longrightarrow>
    get_bits_list (bytes_bits cs) i w n = Some (map (\<lambda>k. pbits cs (i + w * k) w) [0..<n], i + w * n)"
proof (induction n arbitrary: i)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have g: "get_bits (bytes_bits cs) i w = Some (pbits cs i w, i + w)"
    by (rule pbits_get_bits) (use Suc.prems in simp)
  have IH: "get_bits_list (bytes_bits cs) (i + w) w n = Some (map (\<lambda>k. pbits cs (i + w + w * k) w) [0..<n], i + w + w * n)"
    by (rule Suc.IH) (use Suc.prems in \<open>simp add: algebra_simps\<close>)
  have m: "map (\<lambda>k. pbits cs (i + w * k) w) [0..<Suc n] = pbits cs i w # map (\<lambda>k. pbits cs (i + w + w * k) w) [0..<n]"
    apply (rule nth_equalityI)
     apply (simp del: upt_Suc)
    subgoal for k by (cases k) (simp_all del: upt_Suc add: algebra_simps)
    done
  show ?case
    unfolding m using g IH by (simp del: upt_Suc add: mult_Suc_right add.assoc)
qed

lemma gets2_cond_ret_runs:
  fixes g :: "32 word \<Rightarrow> int \<Rightarrow> (int, lifted_globals) res_monad"
  assumes "v \<noteq> 0" "Q (Result v) s"
  shows "(do { tl \<leftarrow> gets f1; bl \<leftarrow> gets f2; condition (\<lambda>s. v \<noteq> 0) (do { when (v = 1) skip; return v }) (g tl bl) }) \<bullet> s \<lbrace>Q\<rbrace>"
  using assms by runs_to_vcg simp_all

lemma inflate_dynamic_specT:
  fixes cs :: "byte list" and i :: nat
  defines "xl \<equiv> pbits cs i 5" and "xd \<equiv> pbits cs (i + 5) 5" and "xc \<equiv> pbits cs (i + 10) 4"
  defines "cl \<equiv> map (\<lambda>k. pbits cs (i + 14 + 3 * k) 3) [0..<4 + xc]"
  assumes c: "257 + xl \<le> 286" "1 + xd \<le> 30"
    and bh: "huft_ok (bl_lens cl)"
    and i45: "i + 14 + 3 * (4 + xc) \<le> ib"
    and rl: "read_lens (bl_lens cl) (257 + xl + (1 + xd)) (bytes_bits cs) (i + 14 + 3 * (4 + xc)) 0 [] = Some (lens, ib)"
    and hk: "huft_ok (take (257 + xl) lens)" "huft_ok (drop (257 + xl) lens)"
    and ic: "inflate_codes (take (257 + xl) lens) (drop (257 + xl) lens) (bytes_bits cs) ib = Some (toks, i')"
    and b: "ib \<le> 8 * length cs"
  shows "inflate_dynamic (bytes_bits cs) i = Some (toks, i')"
proof -
  have g1: "get_bits (bytes_bits cs) i 5 = Some (xl, i + 5)"
    using pbits_get_bits[of i 5 cs] i45 b by (simp add: xl_def)
  have g2: "get_bits (bytes_bits cs) (i + 5) 5 = Some (xd, i + 10)"
    using pbits_get_bits[of "i + 5" 5 cs] i45 b by (simp add: xd_def)
  have g3: "get_bits (bytes_bits cs) (i + 10) 4 = Some (xc, i + 14)"
    using pbits_get_bits[of "i + 10" 4 cs] i45 b by (simp add: xc_def)
  have gl: "get_bits_list (bytes_bits cs) (i + 14) 3 (4 + xc) = Some (cl, i + 14 + 3 * (4 + xc))"
    using get_bits_list_pbits[of "i + 14" 3 "4 + xc" cs] i45 b by (simp add: cl_def)
  show ?thesis
    unfolding inflate_dynamic_def using g1 g2 g3 gl c bh rl hk ic by (simp add: Let_def)
qed

lemma cond_ret_runs:
  fixes g :: "(int, lifted_globals) res_monad"
  assumes "v \<noteq> 0" "Q (Result v) s"
  shows "condition (\<lambda>s. v \<noteq> 0) (do { when (v = 1) skip; return v }) g \<bullet> s \<lbrace>Q\<rbrace>"
  using assms by (runs_to_vcg; simp)

lemma dyn_bodyT:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and RL: "8 * length cs < R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
    and v: "IS_VALID(32 word) s tlp" "IS_VALID(32 word) s tdp" "IS_VALID(32 word) s (mptr blp)" "IS_VALID(32 word) s (mptr bdp)"
    and ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr blp" "tdp \<noteq> mptr blp" "tlp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp" "mptr blp \<noteq> mptr bdp"
  shows "dyn_body tlp tdp blp bdp \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or>
    ((\<exists>i' os' toks. dec_state cs obs i' os' t \<and> i < i' \<and> (src_eof_'' t = 0 \<longrightarrow> lz_decode toks os = Some os') \<and>
       length obs + length os' + 258 * (R - i') \<le> out_lim \<and>
       (i' \<le> 8 * length cs \<longrightarrow> inflate_dynamic (bytes_bits cs) i = Some (toks, i')) \<and>
       dst_cap_'' t = dst_cap_'' s \<and> pool_valid t) \<and> ble t = ble s \<and>
     (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 s p))\<rbrace>"
proof -
  define w where "w = outcnt_'' s"
  define hl where "hl = pbits cs i 5"
  define hd where "hd = pbits cs (i + 5) 5"
  define hc where "hc = pbits cs (i + 10) 4"
  have st0: "dec_statel cs obs i os (bb_'' s) (bk_'' s) w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    using st by (simp_all add: dec_state_statel w_def)
  have W5: "unat (5 :: 32 word) \<le> 16" and M5: "(0x1F :: 32 word) = mask (unat (5 :: 32 word))"
    and W4: "unat (4 :: 32 word) \<le> 16" and M4: "(0xF :: 32 word) = mask (unat (4 :: 32 word))"
    by (simp_all add: mask_def)
  have hl32: "hl < 32" and hd32: "hd < 32" and hc16: "hc < 16"
    using pbits_less[of cs i 5] pbits_less[of cs "i + 5" 5] pbits_less[of cs "i + 10" 4]
    by (simp_all add: hl_def hd_def hc_def)
  show ?thesis
    unfolding dyn_body_def
    apply runs_to_vcg
    apply (fold w_def)
    apply (rule runs_to_weaken[OF NBU_fieldp[OF st0 oc W5 M5]])
    subgoal premises p for r u1
    proof -
      obtain b1 k1 where r: "r = Result (b1, k1)" and mv1: "u32_of_ulg b1 AND 0x1F = of_nat (pbits cs i (unat (5 :: 32 word)))"
        and st1': "dec_statel cs obs (i + unat (5 :: 32 word)) os (b1 >> unat (5 :: 32 word)) (k1 - 5) w u1"
        and o1: "outcnt_'' u1 = w \<or> src_eof_'' u1 \<noteq> 0 \<and> outcnt_'' u1 = 0" and e1: "dec_erase (oerase u1) = dec_erase (oerase s)"
        using p by blast
      have mv1': "u32_of_ulg b1 AND 0x1F = of_nat hl"
        using mv1 by (simp add: hl_def)
      have st1: "dec_statel cs obs (i + 5) os (b1 >> 5) (k1 - 5) w u1"
        using st1' by simp
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv1')
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF NBU_fieldp[OF st1 o1 W5 M5]])
        subgoal premises p2 for r2 u2
        proof -
          obtain b2 k2 where r2: "r2 = Result (b2, k2)" and mv2: "u32_of_ulg b2 AND 0x1F = of_nat (pbits cs (i + 5) (unat (5 :: 32 word)))"
            and st2': "dec_statel cs obs (i + 5 + unat (5 :: 32 word)) os (b2 >> unat (5 :: 32 word)) (k2 - 5) w u2"
            and o2: "outcnt_'' u2 = w \<or> src_eof_'' u2 \<noteq> 0 \<and> outcnt_'' u2 = 0" and e2: "dec_erase (oerase u2) = dec_erase (oerase u1)"
            using p2 by blast
          have mv2': "u32_of_ulg b2 AND 0x1F = of_nat hd"
            using mv2 by (simp add: hd_def)
          have st2: "dec_statel cs obs (i + 10) os (b2 >> 5) (k2 - 5) w u2"
          proof -
            have "i + 5 + unat (5 :: 32 word) = i + 10" "unat (5 :: 32 word) = 5"
              by simp_all
            then show ?thesis
              using st2' by (simp only:)
          qed
          show ?thesis
            unfolding r2
            apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv2')
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF NBU_fieldp[OF st2 o2 W4 M4]])
            subgoal premises p3 for r3 u3
            proof -
              obtain b3 k3 where r3: "r3 = Result (b3, k3)" and mv3: "u32_of_ulg b3 AND 0xF = of_nat (pbits cs (i + 10) (unat (4 :: 32 word)))"
                and st3': "dec_statel cs obs (i + 10 + unat (4 :: 32 word)) os (b3 >> unat (4 :: 32 word)) (k3 - 4) w u3"
                and o3: "outcnt_'' u3 = w \<or> src_eof_'' u3 \<noteq> 0 \<and> outcnt_'' u3 = 0" and e3: "dec_erase (oerase u3) = dec_erase (oerase u2)"
                using p3 by blast
              have mv3': "u32_of_ulg b3 AND 0xF = of_nat hc"
                using mv3 by (simp add: hc_def)
              have st3: "dec_statel cs obs (i + 14) os (b3 >> 4) (k3 - 4) w u3"
              proof -
                have "i + 10 + unat (4 :: 32 word) = i + 14" "unat (4 :: 32 word) = 4"
                  by simp_all
                then show ?thesis
                  using st3' by (simp only:)
              qed
              have uNL: "unat (0x101 + of_nat hl :: 32 word) = 257 + hl"
                using hl32 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              have uND: "unat (1 + of_nat hd :: 32 word) = 1 + hd"
                using hd32 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              have uNB: "unat (4 + of_nat hc :: 32 word) = 4 + hc"
                using hc16 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              have nb19: "unat (4 + of_nat hc :: 32 word) \<le> 19"
                using uNB hc16 by simp
              have e3s: "dec_erase (oerase u3) = dec_erase (oerase s)"
                using e3 e2 e1 by simp
              have hw3: "heap_w32 u3 = heap_w32 s"
                using arg_cong[OF e3s, of heap_w32] by (simp add: dec_erase_def oerase_def)
              show ?thesis
              proof (cases "0x11E < (0x101 + of_nat hl :: 32 word) \<or> 0x1E < (1 + of_nat hd :: 32 word)")
                case True
                show ?thesis
                  unfolding r3
                  apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv3')
                  apply runs_to_vcg
                  apply (simp_all add: True)?
                  subgoal premises pr
                  proof -
                    have False
                      using True pr by simp
                    then show ?thesis ..
                  qed
                  done
              next
                case False
                have cnd: "286 \<ge> 257 + hl" "30 \<ge> 1 + hd"
                  using False uNL uND by (simp_all add: word_less_nat_alt)
                show ?thesis
                  unfolding r3
                  apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv3')
                  apply runs_to_vcg
                  apply (rule runs_to_weaken[OF runs_to_partial_add[OF bl_loop1T[OF st3 o3 nb19]
                        wst_frame[where P = "\<lambda>_. True", OF wst_bl_loop]]])
                  subgoal premises p4 for r4 u4
                  proof -
                    define cl where "cl = map (\<lambda>k. pbits cs (i + 14 + 3 * k) 3) [0..<4 + hc]"
                    define i4 where "i4 = i + 14 + 3 * (4 + hc)"
                    obtain b4 k4 where r4: "r4 = Result (b4, 4 + of_nat hc, k4)" and st4: "dec_statel cs obs i4 os b4 k4 w u4"
                      and o4: "outcnt_'' u4 = w \<or> src_eof_'' u4 \<noteq> 0 \<and> outcnt_'' u4 = 0" and l4: "loerase u4 = loerase u3"
                      and a4: "\<forall>k < unat (4 + of_nat hc :: 32 word). aview (ll_'' u4) (Deflate_Spec.border ! k) = cl ! k"
                      and hw4: "\<forall>q. True \<longrightarrow> heap_w32 u4 q = heap_w32 u3 q"
                      using p4 unfolding cl_def i4_def uNB by blast
                    show ?thesis
                      unfolding r4
                      apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result)
                      apply runs_to_vcg
                      apply (rule runs_to_weaken[OF bl_loop2[OF nb19, of u4]])
                      subgoal premises p5 for r5 u5
                      proof -
                        obtain a where u5: "u5 = ll_''_update (\<lambda>_. a) u4" and r5: "r5 = Result 0x13"
                          using p5 by blast
                        have a5: "\<forall>k < 19. aview (ll_'' u5) (Deflate_Spec.border ! k) =
                            (if k < unat (4 + of_nat hc :: 32 word) then aview (ll_'' u4) (Deflate_Spec.border ! k) else 0)"
                          using p5 by blast
                        have lcl: "length cl = unat (4 + of_nat hc :: 32 word)"
                          unfolding cl_def uNB by simp
                        have bt: "\<forall>x < 19. aview (ll_'' u5) x = bl_lens cl ! x"
                        proof (intro allI impI)
                          fix x :: nat assume x: "x < 19"
                          obtain k where k: "k < 19" "x = Deflate_Spec.border ! k"
                            "bl_lens cl ! x = (if k < length cl then cl ! k else 0)"
                            using bl_lens_nth[of cl x] x lcl nb19 by auto
                          show "aview (ll_'' u5) x = bl_lens cl ! x"
                            using a5 a4 k lcl by auto
                        qed
                        have c8: "\<forall>x \<in> set cl. x < 2 ^ 3"
                          unfolding cl_def using pbits_less[of cs _ 3] by auto
                        have le7: "\<forall>x \<in> set (bl_lens cl). x \<le> 7"
                        proof
                          fix x assume "x \<in> set (bl_lens cl)"
                          then obtain s0 where s0: "s0 < 19" "x = bl_lens cl ! s0"
                            by (auto simp: in_set_conv_nth)
                          show "x \<le> 7"
                          proof (cases "find (\<lambda>j. Deflate_Spec.border ! j = s0) [0..<length cl]")
                            case None
                            then show ?thesis
                              using s0 by (simp add: bl_lens_def)
                          next
                            case (Some j)
                            then have "j < length cl"
                              by (auto simp: find_Some_iff)
                            then have "cl ! j < 8"
                              using c8 nth_mem by fastforce
                            then show ?thesis
                              using s0 Some by (simp add: bl_lens_def)
                          qed
                        qed
                        have st5: "dec_statel cs obs i4 os b4 k4 w u5" and o5: "outcnt_'' u5 = w \<or> src_eof_'' u5 \<noteq> 0 \<and> outcnt_'' u5 = 0"
                          using st4 o4 unfolding u5 by simp_all
                        have l5: "loerase u5 = loerase s"
                          using l4 loerase_dec[OF e3s] unfolding u5 by simp
                        have hw5: "heap_w32 u5 = heap_w32 s"
                          using hw4 hw3 unfolding u5 by (simp add: fun_eq_iff)
                        define y1 where "y1 = heap_w32_update (\<lambda>h. h(mptr blp := 7)) u5"
                        have ls: "bl_lens cl = map (\<lambda>i. aview (ll_'' y1) (unat (0 :: 32 word) + i)) [0..<unat (0x13 :: 32 word)]"
                          by (rule nth_equalityI) (simp_all add: bt y1_def)
                        have n: "1 \<le> unat (0x13 :: 32 word)" "unat (0 :: 32 word) + unat (0x13 :: 32 word) \<le> 316"
                          "unat (0x13 :: 32 word) \<le> 288"
                          by simp_all
                        have l15: "\<forall>x \<in> set (bl_lens cl). x \<le> 15"
                          using le7 by auto
                        have m: "slv y1 blp = of_nat 7" "1 \<le> (7::nat)" "(7::nat) \<le> 9"
                          by (simp_all add: y1_def)
                        have ht5: "heap_typing u5 = heap_typing s"
                          by (rule loerase_typing[OF l5])
                        have vy1: "IS_VALID(32 word) y1 tlp" "IS_VALID(32 word) y1 (mptr blp)"
                          using v ht5 by (simp_all add: y1_def)
                        have mm: "8 \<le> (7::nat) \<or> length (bl_lens cl) < 2 ^ Suc 7"
                          by simp
                        have Nl: "length (bl_lens cl) \<le> 19" and Nm: "(19::nat) < 2 ^ Suc 7"
                          by simp_all
                        have sy: "\<forall>k. unat (0x13 :: 32 word) + k < unat (0x13 :: 32 word) \<longrightarrow>
                            IS_VALID(16 word) y1 (NULL +\<^sub>p int k) \<and> IS_VALID(16 word) y1 (NULL +\<^sub>p int k)"
                          by simp
                        have us5: "unat (huft_used_'' u5) = used"
                          using loerase_sel(3)[OF l5] us(1) by simp
                        have us1: "unat (huft_used_'' y1) = used" "used + tb 19 15 7 \<le> 0x3FFFF"
                          using us5 us(2) tb_values(3) by (simp_all add: y1_def)
                        have pv5: "pool_valid u5"
                          using loerase_sel(4)[OF l5] pv by simp
                        have pv1: "pool_valid y1"
                          using pv5 by (simp add: y1_def pool_valid_upd)
                        have okb: "\<forall>v < length (bl_lens cl). bl_lens cl ! v \<noteq> 0 \<longrightarrow>
                            (v < 19 \<longrightarrow> symv (heap_w16 y1) 0x13 NULL NULL v = (16, v)) \<and>
                            (19 \<le> v \<longrightarrow> fst (symv (heap_w16 y1) 0x13 NULL NULL v) = 99)"
                          using symv_bl by simp
                        have vf16: "\<forall>v < 19. fst ((\<lambda>v. (16::nat, v)) v) \<le> 16"
                          by simp
                        have G7: "fold max (bl_lens cl) 0 \<le> 7"
                          using fold_max_in[of "bl_lens cl" 0] le7 by auto
                        note ob = code_buildT[OF ls n l15 m mm Nl Nm vy1 ne(2) sy us1 pv1 okb vf16]
                        show ?thesis
                          unfolding r5
                          apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result)
                          apply runs_to_vcg
                          apply (fold y1_def)
                          apply (rule runs_to_weaken[OF ob])
                          subgoal premises q for r6 t6
                          proof -
                            from res_unit_ex[of r6] obtain v6 where rv6: "r6 = Result v6" ..
                            show ?thesis
                              unfolding rv6
                              apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
                              subgoal
                              proof (cases "v6 = 0")
                                case False
                                show ?thesis
                                  by (rule cond_ret_runs[OF False]) (simp add: False)
                              next
                                case True
                                have q1: "huft_ok (bl_lens cl)" "hbe t6 = hbe y1" "2 \<le> unat (heap_w32 t6 tlp)"
                                  "unat (huft_used_'' t6) \<le> used + tb 19 15 7" "pool_valid t6"
                                  using q rv6 True by simp_all
                                have fr6: "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> heap_w32 t6 p = heap_w32 y1 p"
                                  using q rv6 True by simp
                                obtain L where L: "slv t6 blp = of_nat L" "1 \<le> L" "L \<le> 16"
                                  and TB: "(\<exists>G V. G = fold max (bl_lens cl) 0 \<and>
                                      tab_ok (bl_lens cl) G L V (pool_of t6) (unat (heap_w32 t6 tlp)) (unat (huft_used_'' t6)) \<and>
                                      1 \<le> G \<and> (G \<le> 7 \<longrightarrow> G \<le> L) \<and> vals_ok (bl_lens cl) G V 19 (\<lambda>v. (16, v))) \<or>
                                    ((\<forall>x \<in> set (bl_lens cl). x = 0) \<and> L = 1 \<and> unat (heap_w32 t6 tlp) + 1 \<le> unat (huft_used_'' t6) \<and>
                                      (\<forall>j < 2. \<exists>nn tt. pool_of t6 (unat (heap_w32 t6 tlp) + j) = Some (99, 1, nn, tt)))"
                                  using q rv6 True by blast
                                have tabs: "blT (bl_lens cl) (nat (int L)) (heap_w32 t6 tlp) (pool_of t6)"
                                  using TB
                                proof
                                  assume "\<exists>G V. G = fold max (bl_lens cl) 0 \<and>
                                      tab_ok (bl_lens cl) G L V (pool_of t6) (unat (heap_w32 t6 tlp)) (unat (huft_used_'' t6)) \<and>
                                      1 \<le> G \<and> (G \<le> 7 \<longrightarrow> G \<le> L) \<and> vals_ok (bl_lens cl) G V 19 (\<lambda>v. (16, v))"
                                  then obtain G V where g: "G = fold max (bl_lens cl) 0"
                                    "tab_ok (bl_lens cl) G L V (pool_of t6) (unat (heap_w32 t6 tlp)) (unat (huft_used_'' t6))"
                                    "1 \<le> G" "G \<le> 7 \<longrightarrow> G \<le> L" "vals_ok (bl_lens cl) G V 19 (\<lambda>v. (16, v))"
                                    by blast
                                  have "G \<le> L"
                                    using g(1,4) G7 by simp
                                  then show ?thesis
                                    unfolding blT_def nat_int using g(2,3,5) by blast
                                next
                                  assume "(\<forall>x \<in> set (bl_lens cl). x = 0) \<and> L = 1 \<and> unat (heap_w32 t6 tlp) + 1 \<le> unat (huft_used_'' t6) \<and>
                                      (\<forall>j < 2. \<exists>nn tt. pool_of t6 (unat (heap_w32 t6 tlp) + j) = Some (99, 1, nn, tt))"
                                  then show ?thesis
                                    unfolding blT_def nat_int by blast
                                qed
                                have t0: "heap_w32 t6 tlp \<noteq> 0"
                                  using q1(3) by (auto simp: unat_eq_zero)
                                have hw6: "heap_w32 t6 (mptr blp) = of_nat L"
                                  using L(1) by simp
                                have uL: "unat (of_nat L :: 32 word) = L"
                                  using L(3) by (simp add: unat_of_nat_eq)
                                have sl6: "rl_slots tlp blp tdp (heap_w32 t6 tlp) (int L) t6"
                                  using hw6 ne by (simp add: rl_slots_def)
                                have mm6: "UCAST(16 \<rightarrow> 32) (mask_bits.[unat (heap_w32 t6 (mptr blp))]) = UCAST(16 \<rightarrow> 32) (mask_bits.[nat (int L)])"
                                  using hw6 uL by simp
                                have g6: "UCAST(32 \<rightarrow> 32 signed) (heap_w32 t6 (mptr blp)) <s 0x11"
                                  "uint (heap_w32 t6 (mptr blp)) \<le> INT_MAX"
                                proof -
                                  have "uint (of_nat L :: 32 word) = int L"
                                    using uL by (metis uint_nat)
                                  moreover have "sint (UCAST(32 \<rightarrow> 32 signed) (of_nat L :: 32 word)) = int L"
                                    using L(3) sint_of_nat_small[of L] by simp
                                  ultimately show "UCAST(32 \<rightarrow> 32 signed) (heap_w32 t6 (mptr blp)) <s 0x11"
                                    "uint (heap_w32 t6 (mptr blp)) \<le> INT_MAX"
                                    using hw6 L(3) by (simp_all add: word_sless_alt INT_MAX_def)
                                qed
                                have stt: "dec_statel cs obs i4 os b4 k4 w t6"
                                  using dec_statel_hbe[OF q1(2)] st5 by (simp add: y1_def)
                                have ot: "outcnt_'' t6 = w \<or> src_eof_'' t6 \<noteq> 0 \<and> outcnt_'' t6 = 0"
                                  using hbe_outcnt[OF q1(2)] hbe_src_eof[OF q1(2)] o5 by (simp add: y1_def)
                                have bL: "0 \<le> int L" "int L \<le> 16"
                                  using L(3) by simp_all
                                have un: "unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word) = 257 + hl + (1 + hd)"
                                  using hl32 hd32 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
                                have n316: "unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word) \<le> 316"
                                  using un cnd by simp
                                note RLT = runs_to_partial_add[OF rl_loopT[OF tabs bL stt ot n316 sl6 mm6]
                                  wst_frame[where P = "\<lambda>q. q \<noteq> tdp", OF wst_rl_loop]]
                                show ?thesis
                                  unfolding True
                                  apply runs_to_vcg
                                  subgoal using g6(1) by simp
                                  subgoal using g6(2) by simp
                                  apply (rule runs_to_weaken[OF RLT])
                                  subgoal by simp
                                  subgoal premises p7 for r7 t7
                                  proof -
                                    have hw7: "\<forall>q. q \<noteq> tdp \<longrightarrow> heap_w32 t7 q = heap_w32 t6 q"
                                      using p7 by blast
                                    from p7 consider (e) "r7 = Exn 1 \<or> r7 = Exn 2" | (ok) b7 i7 k7 l7 i5 lens where
                                      "r7 = Result (b7, i7, k7, l7)" "dec_statel cs obs i5 os b7 k7 w t7" "outcnt_'' t7 = w \<or> src_eof_'' t7 \<noteq> 0 \<and> outcnt_'' t7 = 0" "i4 \<le> i5"
                                      "length lens = unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word)"
                                      "\<forall>k < unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word). aview (ll_'' t7) k = lens ! k"
                                      "\<forall>x \<in> set lens. x < 16" "loerase t7 = loerase t6"
                                      "i5 \<le> 8 * length cs \<longrightarrow> read_lens (bl_lens cl) (unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word))
                                         (bytes_bits cs) i4 0 [] = Some (lens, i5)"
                                      by blast
                                    then show ?thesis
                                    proof cases
                                      case e
                                      show ?thesis
                                        by (rule disjE[OF e]) simp_all
                                    next
                                      case ok
                                      have len: "length lens = 257 + hl + (1 + hd)"
                                        using ok(5) un by simp
                                      have av: "\<forall>k < 257 + hl + (1 + hd). aview (ll_'' t7) k = lens ! k"
                                        using ok(6) un by simp
                                      define t8 where "t8 = bk_''_update (\<lambda>old. k7) (bb_''_update (\<lambda>old. b7) t7)"
                                      obtain osr where st8: "dec_state cs obs i5 osr t8" and osl: "length osr \<le> length os"
                                          and ose: "src_eof_'' t7 = 0 \<longrightarrow> osr = os"
                                        using statel_writeback_eof[OF ok(2) ok(3)] unfolding t8_def by blast
                                      have lt8: "take (unat (0x101 + of_nat hl :: 32 word)) lens =
                                          map (\<lambda>i. aview (ll_'' t8) (unat (0 :: 32 word) + i)) [0..<unat (0x101 + of_nat hl :: 32 word)]"
                                        by (rule nth_equalityI) (use len av uNL in \<open>simp_all add: t8_def del: upt_Suc\<close>)
                                      have dt8: "drop (unat (0x101 + of_nat hl :: 32 word)) lens =
                                          map (\<lambda>i. aview (ll_'' t8) (unat (0x101 + of_nat hl :: 32 word) + i)) [0..<unat (1 + of_nat hd :: 32 word)]"
                                        by (rule nth_equalityI) (use len av uNL uND in \<open>simp_all add: t8_def del: upt_Suc\<close>)
                                      have nlb: "257 \<le> unat (0x101 + of_nat hl :: 32 word)" "unat (0x101 + of_nat hl :: 32 word) \<le> 286"
                                        and ndb: "1 \<le> unat (1 + of_nat hd :: 32 word)" "unat (1 + of_nat hd :: 32 word) \<le> 30"
                                        using uNL uND cnd by simp_all
                                      have l15: "\<forall>x \<in> set (take (unat (0x101 + of_nat hl :: 32 word)) lens). x \<le> 15"
                                        "\<forall>x \<in> set (drop (unat (0x101 + of_nat hl :: 32 word)) lens). x \<le> 15"
                                      proof -
                                        have a15: "\<forall>x \<in> set lens. x \<le> 15"
                                          using ok(7) by auto
                                        show "\<forall>x \<in> set (take (unat (0x101 + of_nat hl :: 32 word)) lens). x \<le> 15"
                                          using a15 by (blast dest: in_set_takeD)
                                        show "\<forall>x \<in> set (drop (unat (0x101 + of_nat hl :: 32 word)) lens). x \<le> 15"
                                          using a15 by (blast dest: in_set_dropD)
                                      qed
                                      have c6: "dst_cap_'' t6 = dst_cap_'' s"
                                        using hbe_dst_cap[OF q1(2)] loerase_sel(2)[OF l5] by (simp add: y1_def)
                                      have ct8: "dst_cap_'' t8 = dst_cap_'' s"
                                        using loerase_sel(2)[OF ok(8)] c6 by (simp add: t8_def)
                                      have b6: "ble t6 = ble s"
                                        using ble_hbe[OF q1(2)] ble_lerase[OF l5] by (simp add: y1_def)
                                      have b8: "ble t8 = ble s"
                                        using ble_lerase[OF ok(8)] b6 by (simp add: t8_def ble_def hbe_def doe_def dec_erase_def out_erase_def)
                                      have us8: "unat (huft_used_'' t8) = unat (huft_used_'' t6)" "unat (huft_used_'' t6) \<le> 5317"
                                        using loerase_sel(3)[OF ok(8)] q1(4) us(2) tb_values(3) by (simp_all add: t8_def)
                                      have pv8: "pool_valid t8"
                                        using loerase_sel(4)[OF ok(8)] q1(5) by (simp add: t8_def pool_valid_def)
                                      have ct6: "ctabs_ok t6"
                                        using ctabs_ok_hbe[OF q1(2)] ctabs_ok_lerase[OF l5] ct by (simp add: y1_def)
                                      have ctab8: "ctabs_ok t8"
                                        using ctabs_ok_lerase[OF ok(8)] ct6 by (simp add: t8_def ctabs_ok_def tab16_def)
                                      have ii5: "i < i5"
                                        using ok(4) unfolding i4_def by simp
                                      have bud8: "length obs + length osr + 258 * (R - i5) \<le> out_lim"
                                      proof -
                                        have "258 * (R - i5) \<le> 258 * (R - i)"
                                          using ii5 by simp
                                        then show ?thesis
                                          unfolding ct8 using bud osl by linarith
                                      qed
                                      have ht8: "heap_typing t8 = heap_typing s"
                                        using loerase_typing[OF ok(8)] hbe_typing[OF q1(2)] ht5 by (simp add: t8_def y1_def)
                                      have v8: "IS_VALID(32 word) t8 tlp" "IS_VALID(32 word) t8 tdp" "IS_VALID(32 word) t8 (mptr blp)"
                                        "IS_VALID(32 word) t8 (mptr bdp)"
                                        using v ht8 by simp_all
                                      have hw8: "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow>
                                          heap_w32 t8 p = heap_w32 s p"
                                        using hw7 fr6 hw5 by (simp add: t8_def y1_def)
                                      note DT = eofp_mono[OF eofp_dyn_tail dyn_tailT[OF lt8 dt8 nlb ndb l15 st8 us8 pv8 ctab8 RL bud8 v8 ne]]
                                      have rl5: "i5 \<le> 8 * length cs \<Longrightarrow> read_lens (bl_lens cl) (257 + hl + (1 + hd)) (bytes_bits cs)
                                          (i + 14 + 3 * (4 + hc)) 0 [] = Some (lens, i5)"
                                        using ok(9) un unfolding i4_def by simp
                                      show ?thesis
                                        unfolding ok(1)
                                        apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                                        apply runs_to_vcg
                                        apply (fold t8_def)
                                        apply (rule runs_to_weaken[OF DT])
                                        subgoal premises w for r8 t9
                                        proof -
                                          from w consider (e) e where "r8 = Exn e" "e \<noteq> 0" | (ok2) i' os' toks where "r8 = Exn 0"
                                            "dec_state cs obs i' os' t9" "i5 < i'" "lz_decode toks osr = Some os'"
                                            "length obs + length os' + 258 * (R - i') \<le> out_lim"
                                            "huft_ok (take (unat (0x101 + of_nat hl :: 32 word)) lens)"
                                            "huft_ok (drop (unat (0x101 + of_nat hl :: 32 word)) lens)"
                                            "i' \<le> 8 * length cs \<longrightarrow> inflate_codes (take (unat (0x101 + of_nat hl :: 32 word)) lens)
                                               (drop (unat (0x101 + of_nat hl :: 32 word)) lens) (bytes_bits cs) i5 = Some (toks, i')"
                                            "dst_cap_'' t9 = dst_cap_'' t8" "pool_valid t9" "ble t9 = ble t8"
                                            "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t9 p = heap_w32 t8 p"
                                            by blast
                                          then show ?thesis
                                          proof cases
                                            case e
                                            then show ?thesis
                                              by simp
                                          next
                                            case ok2
                                            have sp: "i' \<le> 8 * length cs \<longrightarrow> inflate_dynamic (bytes_bits cs) i = Some (toks, i')"
                                            proof
                                              assume b: "i' \<le> 8 * length cs"
                                              have b5: "i5 \<le> 8 * length cs"
                                                using b ok2(3) by simp
                                              show "inflate_dynamic (bytes_bits cs) i = Some (toks, i')"
                                                using inflate_dynamic_specT[where cs = cs and i = i and ib = i5 and lens = lens and toks = toks and i' = i'] cnd q1(1) ok(4) rl5[OF b5]
                                                  ok2(6,7) ok2(8) b uNL b5
                                                unfolding hl_def hd_def hc_def cl_def i4_def by simp
                                            qed
                                            have ii: "i < i'"
                                              using ii5 ok2(3) by simp
                                            have mo: "src_eof_'' t9 \<noteq> 0" if "src_eof_'' t7 \<noteq> 0"
                                              using w that by (simp add: t8_def)
                                            have lzg: "src_eof_'' t9 = 0 \<longrightarrow> lz_decode toks os = Some os'"
                                              using mo ose ok2(4) by auto
                                            show ?thesis
                                              unfolding ok2(1)
                                              apply (intro conjI allI impI)
                                              subgoal by simp
                                              apply (rule disjI2)
                                              apply (rule conjI)
                                              apply (rule exI[of _ i'])
                                              apply (rule exI[of _ os'])
                                              apply (rule exI[of _ toks])
                                              using ok2(2,5,9,10) lzg sp ii ct8 apply simp
                                              using ok2(11,12) b8 hw8 by simp
                                          qed
                                        qed
                                        done
                                    qed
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
            qed
            done
        qed
        done
    qed
    done
qed

theorem inflate_dynamic_total:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and RL: "8 * length cs < R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
  shows "inflate_dynamic' \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or>
    ((\<exists>i' os' toks. dec_state cs obs i' os' t \<and> i < i' \<and> (src_eof_'' t = 0 \<longrightarrow> lz_decode toks os = Some os') \<and>
       length obs + length os' + 258 * (R - i') \<le> out_lim \<and>
       (i' \<le> 8 * length cs \<longrightarrow> inflate_dynamic (bytes_bits cs) i = Some (toks, i')) \<and>
       dst_cap_'' t = dst_cap_'' s \<and> pool_valid t) \<and> ble t = ble s \<and>
     (\<forall>p. IS_VALID(32 word) s p \<longrightarrow> heap_w32 t p = heap_w32 s p))\<rbrace>"
  unfolding inflate_dynamic_eq
  apply (rule stack4_wrapT)
  subgoal premises Y for y tlp tdp blp bdp
  proof -
    note TY = stk_transport[OF Y(1) Y(2)]
    have sy: "dec_state cs obs i os y" "unat (huft_used_'' y) = used" "pool_valid y" "ctabs_ok y"
      "dst_cap_'' y = dst_cap_'' s"
      using TY st us pv ct by simp_all
    show ?thesis
      by (rule runs_to_weaken[OF dyn_bodyT[OF sy(1) sy(2) us(2) sy(3,4) RL bud Y(3-12)]])
        (use sy(5) in simp)
  qed
  subgoal premises Q for r u u'
  proof -
    have "src_eof_'' u' = src_eof_'' u"
      using arg_cong[OF Q(3), of src_eof_''] by simp
    then show ?thesis
      using Q(1) stk_transport[OF Q(2) Q(3)] by simp
  qed
  done

end

end
