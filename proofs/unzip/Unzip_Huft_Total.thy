theory Unzip_Huft_Total
  imports Unzip_Huft_Prologue
begin

section \<open>\<open>huft_build\<close> on arbitrary code lengths\<close>

context gzip_all_global_addresses
begin

subsection \<open>Over-subscribed codes\<close>

text \<open>An over-subscribed set of code lengths is rejected (2) before any table is built.\<close>

lemma hb_main_over:
  fixes s :: lifted_globals and ls :: "nat list" and b n :: "32 word"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' s) (unat b + i)) [0..<unat n]"
    and n: "unat n \<le> 288"
    and c: "\<forall>k < 17. aview (hb_c_'' s) k = count_list ls k"
    and G: "1 \<le> G" "G \<le> 15" "\<forall>x \<in> set ls. x \<le> G"
    and j0: "1 \<le> j0" "j0 \<le> G" "\<And>t. 1 \<le> t \<Longrightarrow> t < j0 \<Longrightarrow> count_list ls t = 0"
    and kr: "2 ^ G < kraft G ls"
  shows "hb_main b n (of_nat j0) (of_nat G) \<bullet> s \<lbrace>\<lambda>r t. r = Result 2 \<and> t = s\<rbrace>"
proof -
  have c': "\<forall>k < 17. aview (hb_c_'' s) k = (\<lambda>k. count_list ls k) k"
    using c by simp
  have cb: "\<forall>k < 17. count_list ls k \<le> 2 ^ 16"
  proof (intro allI impI)
    fix k :: nat
    have "length ls \<le> 288"
      using ls n by simp
    then show "count_list ls k \<le> 2 ^ 16"
      using count_le_length[of ls k] by simp
  qed
  have ug: "unat (of_nat G :: 32 word) = G" "unat (of_nat j0 :: 32 word) = j0"
    using G j0 by (simp_all add: unat_of_nat_eq)
  have p2: "sint ((2::32 signed word) ^ unat (of_nat j0 :: 32 word)) = 2 ^ j0"
    using pow_signed[of j0] ug j0 G by simp
  note yl = y_loop[OF c' cb j0(1,2) _ ug(2) ug(1)]
  have cnt: "\<And>t. 1 \<le> t \<Longrightarrow> t \<le> G \<Longrightarrow> count_list ls t = count_list ls t"
    by simp
  have yk: "yv (\<lambda>k. count_list ls k) j0 G - int (count_list ls G) = 2 ^ G - int (kraft G ls)"
    by (rule yv_kraft[OF cnt j0(3) j0(1,2) G(3)])
  have neg: "yv (\<lambda>k. count_list ls k) j0 G - int (count_list ls G) < 0"
    using yk kr by simp
  have cG: "sint (hb_c_'' s.[G]) = int (count_list ls G)"
  proof -
    have "unat (hb_c_'' s.[G]) = count_list ls G"
      using c G by (simp add: aview_def)
    moreover have "count_list ls G < 2 ^ 31"
    proof -
      have "count_list ls G \<le> 2 ^ 16"
        using cb G by simp
      then show ?thesis
        by simp
    qed
    ultimately show ?thesis
      using sint_u32[of "hb_c_'' s.[G]"] by simp
  qed
  show ?thesis
    unfolding hb_main_def
    apply runs_to_vcg
    subgoal
    proof -
      have "(2::nat) ^ j0 \<le> 2 ^ 15"
        using j0 G by (intro power_increasing) simp_all
      then show ?thesis
        using ug by simp
    qed
    apply (simp only: p2)
    apply (rule runs_to_weaken[OF yl])
    subgoal using G by simp
    subgoal premises p for r t
    proof -
      have t: "t = s"
        using p by simp
      consider (e) "r = Exn 2" | (ok) "r = Result (of_nat G, yv (\<lambda>k. count_list ls k) j0 G)"
          "\<forall>k. j0 \<le> k \<and> k < G \<longrightarrow> int (count_list ls k) \<le> yv (\<lambda>k. count_list ls k) j0 k"
        using p by auto
      then show ?thesis
      proof cases
        case e
        then show ?thesis
          using t by simp
      next
        case ok
        have y0: "0 \<le> yv (\<lambda>k. count_list ls k) j0 G"
        proof (cases "G = j0")
          case True
          then show ?thesis by simp
        next
          case False
          then obtain k where k: "G = Suc k" "j0 \<le> k"
            using j0(2) by (metis le_eq_less_or_eq less_imp_Suc_add add_Suc_right le_add1)
          then show ?thesis
            using ok(2) yv_Suc[OF k(2), of "\<lambda>k. count_list ls k"] by simp
        qed
        have y15: "yv (\<lambda>k. count_list ls k) j0 G \<le> 2 ^ 15"
        proof -
          have "(2::int) ^ G \<le> 2 ^ 15"
            using G by (intro power_increasing) simp_all
          then show ?thesis
            using yv_le[of "\<lambda>k. count_list ls k" j0 G] by simp
        qed
        have c16: "int (count_list ls G) \<le> 2 ^ 16"
          using cb G by simp
        have cG': "sint (hb_c_'' s.[unat (of_nat G :: 32 word)]) = int (count_list ls G)"
          using cG ug by simp
        show ?thesis
          unfolding t ok
          apply simp
          apply runs_to_vcg
          using G ug cG' neg y0 y15 c16 by (simp_all add: word_less_nat_alt INT_MAX_def)
      qed
    qed
    done
qed

subsection \<open>A new table of any size\<close>

text \<open>\<open>tables_rest_correct\<close> for any table size \<open>zb \<le> 16\<close> and any parent table that contains the link entry.\<close>

lemma tables_rest_gen:
  fixes s u :: lifted_globals
  assumes pe: "pre_erase u = pre_erase s"
    and hu: "hb_h_'' u = word_of_int (H + 1)" "hb_w_'' u = of_nat d'" "int d' = (H + 1) * int L"
      "-1 \<le> H" "H \<le> 14" "1 \<le> L" "L \<le> 16" "hb_l_'' s = of_nat L" "hb_w_'' s = word_of_int (H * int L)"
    and zb: "zb \<le> 16" and d16: "d' < 16"
    and used: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF"
    and pv: "pool_valid s"
    and pcl0: "0 \<le> H \<Longrightarrow> unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L) < used + 1"
    and fit: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
    and ht: "H = -1 \<Longrightarrow> hb_t_'' s = 0" "0 \<le> H \<Longrightarrow> hb_t_'' s \<noteq> 0 \<and> unat (hb_t_'' s) \<le> used"
    and vr: "IS_VALID(32 word) s (hb_r_'' s)"
  defines "pc \<equiv> unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L)"
  shows "tables_rest (of_nat zb) r \<bullet> u \<lbrace>\<lambda>res t. (\<exists>r'. res = Result r') \<and> newtab s t H L zb used pc\<rbrace>"
proof -
  have sel: "hb_l_'' u = hb_l_'' s" "huft_used_'' u = huft_used_'' s" "hb_u_'' u = hb_u_'' s"
    "hb_x_'' u = hb_x_'' s" "hb_i_'' u = hb_i_'' s" "huft_pool_'' u = huft_pool_'' s"
    "heap_huft_C u = heap_huft_C s" "huft_t u = huft_t s"
    "IS_VALID(huft_C) u = IS_VALID(huft_C) s" "hb_t_'' u = hb_t_'' s"
    "hb_r_'' u = hb_r_'' s" "IS_VALID(32 word) u = IS_VALID(32 word) s"
  proof -
    have "hb_l_'' (pre_erase u) = hb_l_'' (pre_erase s)" "huft_used_'' (pre_erase u) = huft_used_'' (pre_erase s)"
      "hb_u_'' (pre_erase u) = hb_u_'' (pre_erase s)" "hb_x_'' (pre_erase u) = hb_x_'' (pre_erase s)"
      "hb_i_'' (pre_erase u) = hb_i_'' (pre_erase s)" "huft_pool_'' (pre_erase u) = huft_pool_'' (pre_erase s)"
      "heap_huft_C (pre_erase u) = heap_huft_C (pre_erase s)" "huft_t (pre_erase u) = huft_t (pre_erase s)"
      "IS_VALID(huft_C) (pre_erase u) = IS_VALID(huft_C) (pre_erase s)" "hb_t_'' (pre_erase u) = hb_t_'' (pre_erase s)"
      "hb_r_'' (pre_erase u) = hb_r_'' (pre_erase s)" "IS_VALID(32 word) (pre_erase u) = IS_VALID(32 word) (pre_erase s)"
      using pe by simp_all
    then show "hb_l_'' u = hb_l_'' s" "huft_used_'' u = huft_used_'' s" "hb_u_'' u = hb_u_'' s"
      "hb_x_'' u = hb_x_'' s" "hb_i_'' u = hb_i_'' s" "huft_pool_'' u = huft_pool_'' s"
      "heap_huft_C u = heap_huft_C s" "huft_t u = huft_t s"
      "IS_VALID(huft_C) u = IS_VALID(huft_C) s" "hb_t_'' u = hb_t_'' s"
      "hb_r_'' u = hb_r_'' s" "IS_VALID(32 word) u = IS_VALID(32 word) s"
      by (simp_all add: pre_erase_def)
  qed
  have te: "tab_erase u = tab_erase s"
  proof -
    have "tab_erase u = tab_erase (pre_erase u)" "tab_erase s = tab_erase (pre_erase s)"
      by (simp_all add: tab_erase_def pre_erase_def)
    then show ?thesis
      using pe by simp
  qed
  have zb16: "zb \<le> 16"
    by (rule zb)
  have uz: "unat (of_nat zb :: 32 word) = zb"
    using zb16 by (simp add: unat_of_nat_eq)
  have pz: "(2::nat) ^ zb \<le> 2 ^ 16"
    using zb16 by (intro power_increasing) simp_all
  have p31: "(2::nat) ^ zb < 2147483648"
    using pz by simp
  have uzz: "unat ((2::32 word) ^ zb) = 2 ^ zb"
    using zb16 by (simp add: unat_power_lower)
  have us: "huft_used_'' u = of_nat used"
    using sel(2) used(1) by (metis word_unat.Rep_inverse)
  have q1: "unat (1 + huft_used_'' u) = used + 1" "uint (1 + huft_used_'' u) = int (used + 1)"
  proof -
    have "(1 + of_nat used :: 32 word) = of_nat (used + 1)"
      by simp
    moreover have "unat (of_nat (used + 1) :: 32 word) = used + 1"
      by (rule unat_of_nat_eq) (use used(2) in simp)
    ultimately show "unat (1 + huft_used_'' u) = used + 1"
      unfolding us by simp
    then show "uint (1 + huft_used_'' u) = int (used + 1)"
      by (metis uint_nat)
  qed
  have pu: "pool_of u = pool_of s"
    by (rule pool_of_cong) (use sel in simp_all)
  have vq: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint (1 + huft_used_'' u))" if uf: "used < 0x3FFFF"
  proof -
    have "used + 1 < 0x40000"
      using uf by simp
    then have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (used + 1))"
      using pv unfolding pool_valid_def by blast
    then show ?thesis
      unfolding q1(2) by (simp only: sel)
  qed
  show ?thesis
  proof (cases "used < 0x3FFFF")
    case False
    then show ?thesis
      using fit by simp
  next
    case uf: True
  have q1nz: "1 + huft_used_'' u \<noteq> 0"
  proof
    assume "1 + huft_used_'' u = 0"
    then have "unat (1 + huft_used_'' u) = 0"
      by simp
    then show False
      using q1(1) by simp
  qed
  have nofail: "\<not> 0x3FFFF - huft_used_'' u < (2::32 word) ^ zb + 1"
  proof -
    have "unat ((2::32 word) ^ zb + 1) = 2 ^ zb + 1"
      using uzz pz by (simp add: unat_add_lem[THEN iffD1])
    moreover have "unat (0x3FFFF - (of_nat used :: 32 word)) = 0x3FFFF - used"
      using used(2) by (simp add: unat_sub word_le_nat_alt unat_of_nat_eq)
    ultimately show ?thesis
      using fit us by (simp add: word_less_nat_alt)
  qed
  show ?thesis
  proof (cases "H = -1")
    case True
    have hu0: "hb_h_'' u = 0" and d0: "d' = 0"
      using True hu(1,3) by simp_all
    have swu: "sint (hb_w_'' u) = 0" and slu: "sint (hb_l_'' u) = int L"
      using hu(2) d0 sel(1) hu(7,8) sint_of_nat_small[of L] by simp_all
    have ht0: "hb_t_'' u = 0"
      using ht(1)[OF True] sel(10) by simp
    have vr': "IS_VALID(32 word) u (hb_r_'' u)"
      using vr sel by simp
    show ?thesis
      unfolding tables_rest_def huft_alloc'_def
      apply runs_to_vcg
                                             apply (simp_all only: uz hu0 not_True_eq_False simp_thms nofail q1nz ht0 vr')
      subgoal by (rule p31)
      subgoal by (rule vq[OF uf])
      subgoal by simp
      subgoal using swu slu hu(7) by (simp add: INT_MAX_def)
      subgoal using swu slu hu(7) by (simp add: INT_MAX_def)
      subgoal premises nf
      proof -
        have nfu: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
          by (rule fit)
        let ?T = "hb_u_''_update (\<lambda>a. Arrays.update a (unat (0 :: 32 signed word)) (2 + huft_used_'' u))
           (hb_q_''_update ((\<lambda>a. a + 1) \<circ> (\<lambda>old. 1 + huft_used_'' u))
             (heap_huft_C_update
               (\<lambda>a. a(huft_pool_'' u +\<^sub>p uint (1 + huft_used_'' u) :=
                        t_C_update (\<lambda>a. 0) (a (huft_pool_'' u +\<^sub>p uint (1 + huft_used_'' u)))))
               ((heap_w32_update (\<lambda>h. h(hb_r_'' u := 2 + huft_used_'' u))
                 (huft_used_''_update (\<lambda>a. a + (2 ^ zb + 1)) (u\<lparr>hb_z_'' := 2 ^ zb\<rparr>)))
                \<lparr>hb_t_'' := 1 + huft_used_'' u\<rparr>)))"
        have w2: "(2 + of_nat used :: 32 word) = of_nat (used + 2)" "(1 + of_nat used :: 32 word) + 1 = of_nat (used + 2)"
          by simp_all
        have u2: "unat (of_nat (used + 2) :: 32 word) = used + 2"
          by (rule unat_of_nat_eq) (use used(2) in simp)
        have uu: "unat (of_nat used + ((2::32 word) ^ zb + 1)) = used + 1 + 2 ^ zb"
        proof -
          have "(of_nat used :: 32 word) + (2 ^ zb + 1) = of_nat (used + 1 + 2 ^ zb)"
            by simp
          moreover have "unat (of_nat (used + 1 + 2 ^ zb) :: 32 word) = used + 1 + 2 ^ zb"
            by (rule unat_of_nat_eq) (use nfu in simp)
          ultimately show ?thesis
            by (simp only:)
        qed
        have pT: "pool_of ?T = (pool_of s)(used + 1 := Some (ent_of (t_C_update (\<lambda>a. 0)
            (heap_huft_C u (huft_pool_'' u +\<^sub>p int (used + 1))))))"
        proof -
          have "pool_of ?T = pool_of (heap_huft_C_update (\<lambda>a. a(huft_pool_'' u +\<^sub>p int (used + 1) :=
              t_C_update (\<lambda>a. 0) (heap_huft_C u (huft_pool_'' u +\<^sub>p int (used + 1))))) u)"
            by (rule pool_of_cong) (simp_all add: q1(2) fun_eq_iff)
          also have "\<dots> = (pool_of u)(used + 1 := Some (ent_of (t_C_update (\<lambda>a. 0)
              (heap_huft_C u (huft_pool_'' u +\<^sub>p int (used + 1))))))"
            by (rule pool_of_heap_upd) (use uf vq[OF uf] q1(2) in simp_all)
          finally show ?thesis
            using pu by simp
        qed
        have tT: "tab_erase ?T = tab_erase s"
          using te by simp
        have vT: "pool_valid ?T"
          by (rule pool_valid_cong[OF _ _ pv]) (simp_all add: sel)
        show ?thesis
          unfolding newtab_def
          using hu0 d0 True us uzz w2 u2 uu pT tT vT sel hu(2) nfu q1(1)
          by (simp add: fun_eq_iff)
      qed
      done
  next
    case False
    then have H0: "0 \<le> H"
      using hu(4) by simp
    have sint_small: "sint (word_of_int x :: 32 signed word) = x" if "-2147483648 \<le> x" "x < 2147483648" for x
      using sint_of_int_eq[where x = x and 'a = "32 signed"] that by simp
    have shu: "sint (hb_h_'' u) = H + 1"
      unfolding hu(1) by (rule sint_small) (use H0 hu(5) in simp_all)
    have hun0: "hb_h_'' u \<noteq> 0"
    proof
      assume "hb_h_'' u = 0"
      then have "sint (hb_h_'' u) = 0"
        by simp
      then show False
        using shu H0 by simp
    qed
    have unat_small: "unat (word_of_int x :: 32 signed word) = nat x" if "0 \<le> x" "x < 2147483648" for x
    proof -
      have "uint (word_of_int x :: 32 signed word) = x"
        using that by (simp only: uint_word_of_int_eq) (simp add: take_bit_int_eq_self)
      then show ?thesis
        by (metis nat_uint_eq)
    qed
    have hl1: "H * int L + int L = int d'"
      using hu(3) by (simp add: distrib_right)
    have HL0: "0 \<le> H * int L" "H * int L < 16"
      using H0 hl1 d16 by simp_all
    have hx1: "unat (hb_h_'' u) = nat (H + 1)"
      unfolding hu(1) by (rule unat_small) (use H0 hu(5) in simp_all)
    have hm: "hb_h_'' u - 1 = word_of_int H"
      unfolding hu(1) by simp
    have shm: "sint (hb_h_'' u - 1) = H"
      unfolding hm by (rule sint_small) (use H0 hu(5) in simp_all)
    have hx2: "unat (hb_h_'' u - 1) = nat H"
      unfolding hm by (rule unat_small) (use H0 hu(5) in simp_all)
    have htnz: "hb_t_'' u \<noteq> 0"
      using ht(2)[OF H0] sel(10) by simp
    have htu: "unat (hb_t_'' s) \<le> used"
      using ht(2)[OF H0] by simp
    have vht: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint (hb_t_'' u))"
    proof -
      have "unat (hb_t_'' s) < 0x40000"
        using htu used(2) by simp
      then have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s)))"
        using pv unfolding pool_valid_def by blast
      then show ?thesis
        unfolding uint_nat by (simp only: sel(6,9,10))
    qed
    have upd: "(Arrays.update (hb_u_'' u) (nat (H + 1)) X).[nat H] = hb_u_'' s.[nat H]" for X
      using H0 hu(5) sel(3) by simp
    have dl: "d' - L = nat (H * int L)"
      using hl1 by linarith
    have wlw: "hb_w_'' u - hb_l_'' u = of_nat (nat (H * int L))"
    proof -
      have "L \<le> d'"
        using hl1 HL0 by linarith
      then have "(of_nat d' :: 32 signed word) - of_nat L = of_nat (d' - L)"
        by (rule of_nat_sub_signed)
      then show ?thesis
        unfolding hu(2) sel(1) hu(8) dl .
    qed
    have wl1: "unat (hb_w_'' u - hb_l_'' u) = nat (H * int L)"
      unfolding wlw by (rule unat_of_nat_eq) (use HL0 in simp)
    have swl: "sint (hb_w_'' u - hb_l_'' u) = H * int L"
      unfolding wlw using sint_of_nat_small[of "nat (H * int L)"] HL0 by simp
    have HL: "0 \<le> H * int L" "H * int L < 16"
      using HL0 by simp_all
    have swu: "sint (hb_w_'' u) = int d'" and slu: "sint (hb_l_'' u) = int L"
      using hu(2,7,8) sel(1) d16 sint_of_nat_small by simp_all
    have pcl: "pc + 1 \<le> used + 1"
      using pcl0[OF H0] unfolding pc_def by linarith
    have upc: "unat (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))) = pc"
    proof -
      have "unat (hb_i_'' u >> nat (H * int L)) = unat (hb_i_'' s) div 2 ^ nat (H * int L)"
        using sel(5) by (simp add: shiftr_div_2n')
      moreover have "unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L) < 2 ^ 32"
        using pcl used(2) unfolding pc_def by simp
      ultimately show ?thesis
        unfolding pc_def by (simp add: unat_add_lem[THEN iffD1])
    qed
    have upcu: "uint (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))) = int pc"
      using upc by (metis uint_nat)
    have vpc: "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))))"
    proof -
      have "pc < 0x40000"
        using pcl used(2) by simp
      then have "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int pc)"
        using pv unfolding pool_valid_def by blast
      moreover have "uint (hb_u_'' s.[nat H] + (hb_i_'' u >> nat (H * int L))) = int pc"
        using upc by (metis uint_nat)
      ultimately show ?thesis
        by (simp only: sel)
    qed
    show ?thesis
      unfolding tables_rest_def huft_alloc'_def
      apply runs_to_vcg
                                             apply (simp_all only: uz hun0 simp_thms not_False_eq_True hx1 hx2 upd wl1 nofail q1nz htnz)
      subgoal by (rule p31)
      subgoal by (rule vht)
      subgoal by (rule vq[OF uf])
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal using shu shm swl swu slu HL hl1 hu(5) hu(7) H0 vpc by (simp add: word_sless_alt word_sle_eq INT_MAX_def)
      subgoal premises nf
      proof -
        have nfu: "used + 1 + 2 ^ zb \<le> 0x3FFFF"
          by (rule fit)
        have w2: "(2 + of_nat used :: 32 word) = of_nat (used + 2)" "(1 + of_nat used :: 32 word) + 1 = of_nat (used + 2)"
          by simp_all
        have u2: "unat (of_nat (used + 2) :: 32 word) = used + 2"
          by (rule unat_of_nat_eq) (use used(2) in simp)
        have uu: "unat (of_nat used + ((2::32 word) ^ zb + 1)) = used + 1 + 2 ^ zb"
        proof -
          have "(of_nat used :: 32 word) + (2 ^ zb + 1) = of_nat (used + 1 + 2 ^ zb)"
            by simp
          moreover have "unat (of_nat (used + 1 + 2 ^ zb) :: 32 word) = used + 1 + 2 ^ zb"
            by (rule unat_of_nat_eq) (use nfu in simp)
          ultimately show ?thesis
            by (simp only:)
        qed
        have dn: "d' = nat ((H + 1) * int L)"
          by (simp add: hu(3)[symmetric])
        let ?rb = "t_C_update (\<lambda>r. 2 + huft_used_'' u)
            (b_C_update (\<lambda>r. SCAST(32 signed \<rightarrow> 8) (hb_l_'' u)) (e_C_update (\<lambda>v. 0x10 + UCAST(32 \<rightarrow> 8) (of_nat zb :: 32 word)) r))"
        have e2: "fst (ent_of ?rb) = 16 + zb" "fst (snd (ent_of ?rb)) = L" "snd (snd (snd (ent_of ?rb))) = used + 2"
        proof -
          have a: "unat (UCAST(32 \<rightarrow> 8) (of_nat zb :: 32 word)) = zb"
            using zb16 by (simp add: unat_ucast unat_of_nat_eq)
          have ea: "unat (0x10 + UCAST(32 \<rightarrow> 8) (of_nat zb :: 32 word)) = 16 + zb"
            using a zb16 by (simp add: unat_add_lem[THEN iffD1])
          have sc: "SCAST(32 signed \<rightarrow> 8) = UCAST(32 signed \<rightarrow> 8)"
            by (rule scast_ucast_down_same) simp
          have eb: "unat (SCAST(32 signed \<rightarrow> 8) (hb_l_'' u)) = L"
            unfolding sc sel(1) hu(8) using hu(7) by (simp add: unat_ucast unat_of_nat_eq)
          have et: "unat (2 + huft_used_'' u) = used + 2"
            unfolding us w2(1) using u2 by simp
          show "fst (ent_of ?rb) = 16 + zb" "fst (snd (ent_of ?rb)) = L" "snd (snd (snd (ent_of ?rb))) = used + 2"
            using ea eb et by (simp_all add: ent_of_def)
        qed
        have ht1: "unat (hb_t_'' s) \<noteq> used + 1"
          using htu by simp
        have hp: "huft_pool_'' u +\<^sub>p uint (hb_t_'' u) = huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s))"
          unfolding uint_nat by (simp only: sel(6,10))
        have ne: "huft_pool_'' s +\<^sub>p int (used + 1) \<noteq> huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s))"
          using ptr_add_inj_huft[of "huft_pool_'' s" "used + 1" "unat (hb_t_'' s)"] ht1 uf htu used(2) by auto
        show ?thesis
          apply (rule newtab_sub_intro[where rz = "t_C_update (\<lambda>a. 1 + huft_used_'' u + 1)
                  (heap_huft_C s (huft_pool_'' s +\<^sub>p int (unat (hb_t_'' s))))"
                and ra = "t_C_update (\<lambda>a. 0) (heap_huft_C s (huft_pool_'' s +\<^sub>p int (used + 1)))"
                and rb = ?rb])
          subgoal by (rule H0)
          subgoal using hu(1) by simp
          subgoal using hu(2) dn by simp
          subgoal using uzz by simp
          subgoal using us w2(2) u2 by simp
          subgoal using us uu by simp
          subgoal using sel(3) us w2(1) by simp
          subgoal using sel(8) by simp
          subgoal using sel(4,5) by simp
          subgoal using q1(1) by simp
          subgoal using sel(6,7) q1(2) upcu hp ne by (simp add: fun_eq_iff)
          subgoal using sel(6) by simp
          subgoal using sel(9) by simp
          subgoal by (rule e2(1))
          subgoal by (rule e2(2))
          subgoal by (rule e2(3))
          subgoal using uf by simp
          subgoal using pcl by simp
          subgoal using htu used(2) by simp
          subgoal by (rule pv)
          subgoal using te by simp
          subgoal using nfu by simp
          done
      qed
      done
  qed
  qed
qed


text \<open>When the pool has no room for the new table, \<open>huft_tables\<close> returns 3 (Gzip: \<open>malloc\<close> fails).\<close>

lemma tables_rest_fail:
  fixes u :: lifted_globals
  assumes zb: "zb \<le> 16" and used: "unat (huft_used_'' u) = used" "used \<le> 0x3FFFF"
    and nf: "0x3FFFF < used + 1 + 2 ^ zb"
  shows "tables_rest (of_nat zb) r \<bullet> u \<lbrace>\<lambda>res t. res = Exn 3\<rbrace>"
proof -
  have uz: "unat (of_nat zb :: 32 word) = zb"
    using zb by (simp add: unat_of_nat_eq)
  have pz: "(2::nat) ^ zb \<le> 2 ^ 16"
    using zb by (intro power_increasing) simp_all
  have p31: "(2::nat) ^ zb < 2147483648"
    using pz by simp
  have uzz: "unat ((2::32 word) ^ zb) = 2 ^ zb"
    using zb by (simp add: unat_power_lower)
  have fail: "0x3FFFF - huft_used_'' u < (2::32 word) ^ zb + 1"
  proof -
    have "unat ((2::32 word) ^ zb + 1) = 2 ^ zb + 1"
      using uzz pz by (simp add: unat_add_lem[THEN iffD1])
    moreover have "unat (0x3FFFF - huft_used_'' u) = 0x3FFFF - used"
      using used by (simp add: unat_sub word_le_nat_alt)
    ultimately show ?thesis
      using nf by (simp add: word_less_nat_alt)
  qed
  show ?thesis
    unfolding tables_rest_def huft_alloc'_def
    apply runs_to_vcg
    using p31 uz fail by simp_all
qed

subsection \<open>One iteration of the loop of \<open>huft_tables\<close>\<close>

lemma tables_body_gen:
  fixes s :: lifted_globals and a :: "32 word"
  assumes hw: "hb_h_'' s = word_of_int H" "hb_w_'' s = word_of_int (H * int L)" "hb_l_'' s = of_nat L"
      "hb_k_'' s = of_nat k" "-1 \<le> H" "H \<le> 14" "1 \<le> L" "L \<le> 16" "k \<le> 16"
    and g: "hb_g_'' s = of_nat G" "k \<le> G" "G \<le> 16"
    and c: "\<And>k'. k' < 17 \<Longrightarrow> unat (hb_c_'' s.[k']) = cc k'" "\<And>k'. cc k' \<le> 2 ^ 16"
    and used: "unat (huft_used_'' s) = used" "used \<le> 0x3FFFF"
    and pv: "pool_valid s"
    and aa: "unat a < 2 ^ 16"
  defines "d' \<equiv> nat ((H + 1) * int L)"
  defines "zb \<equiv> tsize cc d' (min (G - d') L) k (unat a)"
  defines "pc \<equiv> unat (hb_u_'' s.[nat H]) + unat (hb_i_'' s) div 2 ^ nat (H * int L)"
  assumes dk: "d' < k"
    and pcl0: "0 \<le> H \<Longrightarrow> pc < used + 1"
    and ht: "H = -1 \<Longrightarrow> hb_t_'' s = 0" "0 \<le> H \<Longrightarrow> hb_t_'' s \<noteq> 0 \<and> unat (hb_t_'' s) \<le> used"
    and vr: "IS_VALID(32 word) s (hb_r_'' s)"
  shows "(do { j \<leftarrow> tables_pre; j \<leftarrow> tables_jsel a j; tables_rest j r }) \<bullet> s \<lbrace>\<lambda>res t.
     (res = Exn 3 \<and> 0x3FFFF < used + 1 + 2 ^ zb) \<or>
     ((\<exists>r'. res = Result r') \<and> used + 1 + 2 ^ zb \<le> 0x3FFFF \<and> newtab s t H L zb used pc)\<rbrace>"
proof -
  have dd: "int d' = (H + 1) * int L"
    unfolding d'_def using hw(5) by simp
  have zbb: "zb \<le> 16"
  proof -
    have "zb \<le> max (min (G - d') L) (k - d')"
      unfolding zb_def using tsize_bounds by blast
    then show ?thesis
      using hw(8,9) g by simp
  qed
  show ?thesis
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_weaken[OF tables_pre_correct[OF hw(1-9) g dd dk]])
    apply clarsimp
    subgoal premises q for t1
    proof -
      have pe: "hb_c_'' t1 = hb_c_'' s" "hb_k_'' t1 = hb_k_'' s"
        using arg_cong[OF q(1), of hb_c_''] arg_cong[OF q(1), of hb_k_''] by (simp_all add: pre_erase_def)
      have cz: "unat (hb_c_'' t1.[k']) = cc k'" if "k' < 17" for k'
        using c(1)[OF that] pe by simp
      have Z: "d' + min (G - d') L \<le> 16"
        using g dk by simp
      show ?thesis
        apply (rule runs_to_bind_exception)
        apply (rule runs_to_weaken[OF tables_jsel_correct[OF q(4) Z cz c(2) dk hw(9)]])
        subgoal by assumption
        subgoal using pe(2) hw(4) by (rule trans)
        subgoal by (rule aa)
        apply (clarsimp simp flip: zb_def)
        subgoal
        proof (cases "used + 1 + 2 ^ zb \<le> 0x3FFFF")
          case fit: True
          show ?thesis
            apply (rule runs_to_weaken[OF tables_rest_gen[OF q(1) _ q(3) dd hw(5) hw(6) hw(7) hw(8) hw(3) hw(2) zbb _ used pv _ fit ht]])
            subgoal using q(2) by simp
            subgoal using dk hw(9) by simp
            subgoal using pcl0 unfolding pc_def by simp
            using fit vr by (auto simp: pc_def)
        next
          case nofit: False
          have used1: "unat (huft_used_'' t1) = used"
            using arg_cong[OF q(1), of huft_used_''] used(1) by (simp add: pre_erase_def)
          show ?thesis
            apply (rule runs_to_weaken[OF tables_rest_fail[OF zbb used1 used(2)]])
            using nofit by simp_all
        qed
        done
    qed
    done
qed

end

end
