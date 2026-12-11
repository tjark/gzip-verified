theory Unzip_Inflate_Dynamic
  imports Unzip_Read_Lengths
begin

section \<open>Blocks with dynamic Huffman codes\<close>

subsection \<open>Specification side\<close>

lemma inflate_dynamic_SomeE:
  assumes "inflate_dynamic bs i = Some (ts, i')"
  obtains hl i1 hd i2 hc i3 cl i4 lens i5 where
    "get_bits bs i 5 = Some (hl, i1)" "get_bits bs i1 5 = Some (hd, i2)" "get_bits bs i2 4 = Some (hc, i3)"
    "257 + hl \<le> 286" "1 + hd \<le> 30"
    "get_bits_list bs i3 3 (4 + hc) = Some (cl, i4)" "huft_ok (bl_lens cl)"
    "read_lens (bl_lens cl) (257 + hl + (1 + hd)) bs i4 0 [] = Some (lens, i5)"
    "huft_ok (take (257 + hl) lens)" "huft_ok (drop (257 + hl) lens)"
    "inflate_codes (take (257 + hl) lens) (drop (257 + hl) lens) bs i5 = Some (ts, i')"
proof -
  have "\<exists>hl i1 hd i2 hc i3 cl i4 lens i5.
    get_bits bs i 5 = Some (hl, i1) \<and> get_bits bs i1 5 = Some (hd, i2) \<and> get_bits bs i2 4 = Some (hc, i3) \<and>
    257 + hl \<le> 286 \<and> 1 + hd \<le> 30 \<and>
    get_bits_list bs i3 3 (4 + hc) = Some (cl, i4) \<and> huft_ok (bl_lens cl) \<and>
    read_lens (bl_lens cl) (257 + hl + (1 + hd)) bs i4 0 [] = Some (lens, i5) \<and>
    huft_ok (take (257 + hl) lens) \<and> huft_ok (drop (257 + hl) lens) \<and>
    inflate_codes (take (257 + hl) lens) (drop (257 + hl) lens) bs i5 = Some (ts, i')"
    using assms unfolding inflate_dynamic_def Let_def
    by (simp add: bind_eq_Some_conv split: if_splits)
  then show ?thesis
    using that by blast
qed

lemma get_bits_list_nth:
  "get_bits_list bs i w n = Some (xs, i') \<Longrightarrow>
     length xs = n \<and> i' = i + w * n \<and> (\<forall>k < n. get_bits bs (i + w * k) w = Some (xs ! k, i + w * k + w))"
proof (induction n arbitrary: i xs)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain x i1 xs' where g: "get_bits bs i w = Some (x, i1)" "get_bits_list bs i1 w n = Some (xs', i')"
    "xs = x # xs'"
    using Suc.prems by (auto simp: bind_eq_Some_conv)
  have i1: "i1 = i + w"
    using g(1) by (simp add: get_bits_def split: if_splits)
  note IH = Suc.IH[OF g(2)]
  show ?case
  proof (intro conjI allI impI)
    show "length xs = Suc n" "i' = i + w * Suc n"
      using IH g(3) i1 by simp_all
    fix k assume k: "k < Suc n"
    show "get_bits bs (i + w * k) w = Some (xs ! k, i + w * k + w)"
    proof (cases k)
      case 0
      then show ?thesis
        using g i1 by simp
    next
      case (Suc k')
      then show ?thesis
        using IH k g(3) i1 by (simp add: algebra_simps)
    qed
  qed
qed

text \<open>The position in the bit stream never decreases.\<close>


lemma read_lens_pos:
  assumes "read_lens bt n bs i l acc = Some y"
  shows "i \<le> snd y"
  apply (rule read_lens.raw_induct[where P = "\<lambda>bt n bs i l acc y. i \<le> snd y", OF _ assms])
  subgoal premises p for f bt n bs i l acc y
  proof (cases "n \<le> length acc")
    case True
    then show ?thesis
      using p(2) by auto
  next
    case False
    obtain z where z: "decode_sym bt bs i = Some z" and r: "(case z of (s, i) \<Rightarrow>
        if s < 16 then f bt n bs i s (acc @ [s])
        else if s = 16 then do {
          (r, i) \<leftarrow> get_bits bs i 2;
          if n < length acc + (3 + r) then None else f bt n bs i l (acc @ replicate (3 + r) l)
        } else if s = 17 then do {
          (r, i) \<leftarrow> get_bits bs i 3;
          if n < length acc + (3 + r) then None else f bt n bs i 0 (acc @ replicate (3 + r) 0)
        } else do {
          (r, i) \<leftarrow> get_bits bs i 7;
          if n < length acc + (11 + r) then None else f bt n bs i 0 (acc @ replicate (11 + r) 0)
        }) = Some y"
      using p(2) False by (auto simp: bind_eq_Some_conv)
    obtain sy j where zj: "z = (sy, j)"
      by (cases z)
    have ij: "i \<le> j"
      using decode_sym_pos z zj by blast
    show ?thesis
      using r ij unfolding zj
      by (auto simp: bind_eq_Some_conv split: if_splits dest!: p(1) get_bits_pos)
  qed
  done

lemma inflate_stored_pos: "inflate_stored bs i = Some (ts, i') \<Longrightarrow> i \<le> i'"
proof -
  assume "inflate_stored bs i = Some (ts, i')"
  then obtain n xs where "i' = (i + 7) div 8 * 8 + 32 + 8 * n"
    by (rule inflate_stored_SomeE) blast
  moreover have "i \<le> (i + 7) div 8 * 8"
  proof -
    have "(i + 7) div 8 * 8 + (i + 7) mod 8 = i + 7"
      by simp
    moreover have "(i + 7) mod 8 < 8"
      by simp
    ultimately show ?thesis
      by linarith
  qed
  ultimately show ?thesis
    by simp
qed

lemma inflate_dynamic_pos: "inflate_dynamic bs i = Some (ts, i') \<Longrightarrow> i \<le> i'"
proof -
  assume a: "inflate_dynamic bs i = Some (ts, i')"
  show ?thesis
    using a
  proof (cases rule: inflate_dynamic_SomeE)
    case (1 hl i1 hd i2 hc i3 cl i4 lens i5)
    have "i1 = i + 5" "i2 = i1 + 5" "i3 = i2 + 4"
      using 1(1-3) get_bits_pos by blast+
    moreover have "i4 = i3 + 3 * (4 + hc)"
      using get_bits_list_nth[OF 1(6)] by simp
    moreover have "i4 \<le> i5"
      using read_lens_pos[OF 1(8)] by simp
    moreover have "i5 \<le> i'"
      using inflate_codes_pos[OF 1(11)] by simp
    ultimately show ?thesis
      by simp
  qed
qed


lemma border_set: "set border = {0..<19}"
  by eval

lemma border_facts: "length border = 19" "distinct border" "set border = {0..<19}"
proof -
  show "length border = 19" "distinct border"
    by (simp_all add: Deflate_Spec.border_def)
  show "set border = {0..<19}"
    by (rule border_set)
qed

lemma bl_lens_border:
  assumes "length cl \<le> 19" "k < 19"
  shows "bl_lens cl ! (border ! k) = (if k < length cl then cl ! k else 0)"
proof -
  have bk: "border ! k < 19"
    using border_facts nth_mem[of k border] assms(2) by auto
  have eq: "border ! j = border ! k \<longleftrightarrow> j = k" if "j < 19" for j
    using border_facts(1,2) that assms(2) by (simp add: nth_eq_iff_index_eq)
  have f: "find (\<lambda>j. border ! j = border ! k) [0..<length cl] = (if k < length cl then Some k else None)"
  proof (cases "k < length cl")
    case True
    have "find (\<lambda>j. border ! j = border ! k) [0..<length cl] = Some k"
      unfolding find_Some_iff using True eq assms(1) by (intro exI[of _ k]) auto
    then show ?thesis
      using True by simp
  next
    case False
    have "find (\<lambda>j. border ! j = border ! k) [0..<length cl] = None"
      unfolding find_None_iff using False eq assms(1) by auto
    then show ?thesis
      using False by simp
  qed
  show ?thesis
    unfolding bl_lens_def using bk f by simp
qed

lemma bl_lens_nth:
  assumes "length cl \<le> 19" "x < 19"
  shows "\<exists>k < 19. x = border ! k \<and> bl_lens cl ! x = (if k < length cl then cl ! k else 0)"
proof -
  have "x \<in> set border"
    using assms(2) border_facts(3) by simp
  then obtain k where k: "k < 19" "x = border ! k"
    using border_facts(1) by (auto simp: in_set_conv_nth)
  then show ?thesis
    using bl_lens_border[OF assms(1) k(1)] by blast
qed

lemma length_bl_lens [simp]: "length (bl_lens cl) = 19"
  by (simp add: bl_lens_def)

context gzip_all_global_addresses
begin

lemma upt19: "[0..<19] = ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] :: nat list)"
  by (simp add: upt_rec)

lemma border_list: "map (\<lambda>i. unat (Gzip_C.border.[i])) [0..<19] = Deflate_Spec.border"
  unfolding upt19 by (simp add: Gzip_C.border_def Deflate_Spec.border_def arr_fupdate_same arr_fupdate_other)

lemma border_val: "k < 19 \<Longrightarrow> unat (Gzip_C.border.[k]) = Deflate_Spec.border ! k"
  using arg_cong[OF border_list, of "\<lambda>xs. xs ! k"] by simp

lemma border_lt: "k < 19 \<Longrightarrow> Deflate_Spec.border ! k < 19"
  using border_facts nth_mem[of k Deflate_Spec.border] by auto

subsection \<open>Frames\<close>

lemma dec_statel_hbe:
  assumes "hbe t = hbe y"
  shows "dec_statel cs obs i os b k w t = dec_statel cs obs i os b k w y"
proof -
  have e: "dec_statel cs obs i os b k w (hbe x) = dec_statel cs obs i os b k w x" for x
    by (simp add: hbe_def dec_statel_def dec_okl_def dec_oklr_def la_def out_ok_def out_raw_def out_hist_def mem_ok_def dst_hold_def Let_def
        valid_buf_def src_ok_def bytes_at_def inb_ok_def inb_hist_def eof_ok_def)
  show ?thesis
    using e[of t] e[of y] assms by simp
qed

lemma hbe_typing:
  assumes "hbe t = hbe y"
  shows "heap_typing t = heap_typing y"
  using arg_cong[OF assms, of heap_typing] by (simp add: hbe_def)

lemma loerase_typing:
  assumes "loerase t = loerase y"
  shows "heap_typing t = heap_typing y"
  using arg_cong[OF assms, of heap_typing] by (simp add: loerase_def dec_erase_def oerase_def)

lemma hbe_src_eof:
  assumes "hbe t = hbe y"
  shows "src_eof_'' t = src_eof_'' y"
  using arg_cong[OF assms, of src_eof_''] by (simp add: hbe_def)

lemma hbe_outcnt:
  assumes "hbe t = hbe y"
  shows "outcnt_'' t = outcnt_'' y"
proof -
  have "outcnt_'' (hbe t) = outcnt_'' (hbe y)"
    using assms by simp
  then show ?thesis
    by (simp add: hbe_def)
qed

subsection \<open>Building a table for a code accepted by the specification\<close>

lemma ok_build:
  fixes y :: lifted_globals and b n sa :: "32 word" and d e :: "16 word ptr"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' y) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and hk: "huft_ok ls" and nz: "\<exists>x \<in> set ls. x \<noteq> 0"
    and m: "slv y m = of_nat m0" "1 \<le> m0" "m0 \<le> 9" and mm: "8 \<le> m0 \<or> length ls < 2 ^ Suc m0"
    and m15: "m0 \<le> 15" and Nl: "length ls \<le> Nmax" and Nm: "Nmax < 2 ^ Suc m0"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) y (e +\<^sub>p int k) \<and> IS_VALID(16 word) y (d +\<^sub>p int k)"
    and us: "unat (huft_used_'' y) = u" "u + tb Nmax 15 m0 \<le> 0x3FFFF" and pv: "pool_valid y"
    and vt: "IS_VALID(32 word) y tp" and vm: "IS_VALID(32 word) y (mptr m)" and tm: "tp \<noteq> mptr m"
  defines "G \<equiv> fold max ls 0" and "L \<equiv> min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0)"
  shows "huft_build' b n sa d e tp m \<bullet> y \<lbrace>\<lambda>r t. (r = Result 0 \<and> hbe t = hbe y \<and>
    slv t m = of_nat L \<and> (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p) \<and>
    1 \<le> L \<and> L \<le> 16 \<and> (G \<le> m0 \<longrightarrow> L = G) \<and>
    (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
       (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 y) sa d e v)) \<and>
    unat (huft_used_'' t) \<le> u + tb Nmax 15 m0 \<and> pool_valid t \<and> (\<forall>x \<le> u. pool_of t x = pool_of y x))\<rbrace>"
proof -
  define j0 where "j0 = (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)"
  have LL: "L = min (max m0 j0) G"
    unfolding L_def j0_def G_def ..
  have lsG: "\<forall>x \<in> set ls. x \<le> G"
    unfolding G_def using fold_max_ge by blast
  obtain x where x: "x \<in> set ls" "x \<noteq> 0"
    using nz by blast
  have G0: "0 < G"
    using lsG x by fastforce
  have hk': "G \<le> 15" "kraft G ls = 2 ^ G \<or> (kraft G ls < 2 ^ G \<and> G \<le> 1)"
    using hk unfolding huft_ok_def G_def Let_def by simp_all
  have l15: "\<forall>x \<in> set ls. x \<le> 15"
    using lsG hk'(1) by fastforce
  have kr: "kraft G ls \<le> 2 ^ G"
    using hk'(2) by auto
  have cx: "1 \<le> x \<and> count_list ls x \<noteq> 0"
    using x by (simp add: count_list_0_iff)
  have j0: "1 \<le> j0" "j0 \<le> x"
    unfolding j0_def using LeastI[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0", OF cx] Least_le[of "\<lambda>k. 1 \<le> k \<and> count_list ls k \<noteq> 0" x, OF cx] by simp_all
  have xG: "x \<le> G"
    using lsG x by blast
  have L1: "1 \<le> L" "L \<le> G"
    using LL m(2) G0 by simp_all
  have few: "(kraft G ls = 2 ^ G \<and> length (syms ls G) < 2 ^ Suc L) \<or> G \<le> 2 * L"
  proof (cases "G \<le> max m0 j0")
    case True
    then show ?thesis
      using LL by simp
  next
    case False
    then have LM: "L = max m0 j0"
      using LL by (auto simp: min_def max_def)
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
        using hk'(2) \<open>\<not> G \<le> max m0 j0\<close> m(2) by auto
      ultimately show ?thesis
        by simp
    qed
  qed
  note TV = tb_valid[OF hk nz Nl Nm m(2) m15]
  have tbg: "2 ^ m0 + 1 \<le> tb Nmax 15 m0"
    by (rule tb_ge)
  have us': "unat (huft_used_'' y) = u" "u \<le> 0x3FFFF"
    using us by simp_all
  have b3: "u + 3 \<le> 0x3FFFF"
  proof -
    have "(2::nat) \<le> 2 ^ m0"
      using m(2) by (metis power_one_right power_increasing zero_less_numeral one_le_numeral)
    then show ?thesis using us(2) tbg by linarith
  qed
  have b4: "u + tb (length (hks ls (fold max ls 0) (2 ^ fold max ls 0 - kraft (fold max ls 0) ls))) (fold max ls 0)
      (min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0)) \<le> 0x3FFFF"
    using TV us(2) by linarith
  note hb = huft_build_tab[OF ls n l15 m(1-3) vt vm tm sy us' pv]
  have kr': "kraft (fold max ls 0) ls \<le> 2 ^ fold max ls 0"
    using kr unfolding G_def .
  have few': "(kraft (fold max ls 0) ls = 2 ^ fold max ls 0 \<and>
      length (syms ls (fold max ls 0)) < 2 ^ Suc (min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0))) \<or>
      fold max ls 0 \<le> 2 * min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0)"
    using few unfolding G_def L_def .
  have y0: "2 ^ G - kraft G ls \<noteq> 0 \<and> G \<noteq> 1 \<longleftrightarrow> False"
    using hk'(2) G0 by auto
  have LS: "(LEAST k. Suc 0 \<le> k \<and> 0 < count_list ls k) = j0"
    unfolding j0_def by simp
  have Lm: "G \<le> m0 \<longrightarrow> L = G"
    using LL by simp
  show ?thesis
    apply (rule runs_to_weaken[OF hb])
    subgoal by (rule kr')
    subgoal by (rule few')
    subgoal by (rule b3)
    subgoal by (rule b4)
    subgoal premises p0 for r t
    proof -
      note p1 = p0[folded G_def, folded L_def]
      have frt: "\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p"
        using p1 by blast
      note p = p1[THEN conjunct2, THEN conjunct2]
      have c: "(r = Result 0 \<or> r = Result 1) \<and> (r = Result 1 \<longleftrightarrow> 2 ^ G - kraft G ls \<noteq> 0 \<and> G \<noteq> 1) \<and>
        hbe t = hbe y \<and> slv t m = of_nat L \<and>
        (\<exists>V. tab_ok ls G L V (pool_of t) (unat (heap_w32 t tp)) (unat (huft_used_'' t)) \<and>
          (\<forall>v < length ls. ls ! v \<noteq> 0 \<longrightarrow> V (idx ls v) = symv (heap_w16 y) sa d e v)) \<and>
        unat (huft_used_'' t) \<le> u + tb (length (hks ls G (2 ^ G - kraft G ls))) G L \<and>
        pool_valid t \<and> (\<forall>x \<le> u. pool_of t x = pool_of y x)"
        using p G0 by (elim disjE conjE) (simp_all add: LS LL[symmetric])
      have r0: "r = Result 0"
        using c y0 by blast
      have L16: "L \<le> 16"
        using L1 hk'(1) by simp
      have ub: "unat (huft_used_'' t) \<le> u + tb Nmax 15 m0"
        using c TV unfolding G_def L_def by linarith
      show ?thesis
        using r0 c L1(1) L16 Lm ub frt by blast
    qed
    done
qed

lemma ble_lerase:
  assumes "loerase t = loerase y"
  shows "ble t = ble y"
proof -
  have e: "ble x = (hbe (out_erase (loerase x)))\<lparr>ll_'' := ARRAY _. 0\<rparr>" for x
    by (simp add: ble_def doe_def loerase_def hbe_def out_erase_def dec_erase_def oerase_def)
  show ?thesis
    unfolding e assms ..
qed

lemma ble_dec: "dec_erase (oerase t) = dec_erase (oerase y) \<Longrightarrow> ble t = ble y"
  by (rule ble_doe[OF doe_oerase])

lemma zero_build:
  fixes y :: lifted_globals and b n sa :: "32 word" and d e :: "16 word ptr"
  assumes ls: "ls = map (\<lambda>i. aview (ll_'' y) (unat b + i)) [0..<unat n]"
    and n: "1 \<le> unat n" "unat b + unat n \<le> 316" "unat n \<le> 288"
    and z: "\<forall>x \<in> set ls. x = 0"
    and m: "slv y m = of_nat m0" "1 \<le> m0" "m0 \<le> 9"
    and sy: "\<forall>k. unat sa + k < unat n \<longrightarrow> IS_VALID(16 word) y (e +\<^sub>p int k) \<and> IS_VALID(16 word) y (d +\<^sub>p int k)"
    and us: "unat (huft_used_'' y) = u" "u + 3 \<le> 0x3FFFF" and pv: "pool_valid y"
    and vt: "IS_VALID(32 word) y tp" and vm: "IS_VALID(32 word) y (mptr m)" and tm: "tp \<noteq> mptr m"
  shows "huft_build' b n sa d e tp m \<bullet> y \<lbrace>\<lambda>r t. (r = Result 0 \<and> slv t m = 1 \<and> hbe t = hbe y \<and>
    (\<forall>p. p \<noteq> tp \<longrightarrow> p \<noteq> mptr m \<longrightarrow> heap_w32 t p = heap_w32 y p) \<and>
    unat (huft_used_'' t) \<le> u + 3 \<and> pool_valid t \<and> (\<forall>x \<le> u. pool_of t x = pool_of y x))\<rbrace>"
proof -
  have G0: "fold max ls 0 = 0"
    using fold_max_in[of ls 0] z by auto
  have l15: "\<forall>x \<in> set ls. x \<le> 15"
    using z by auto
  have kr: "kraft (fold max ls 0) ls \<le> 2 ^ fold max ls 0"
  proof -
    have "kraft 0 ls = 0"
      using z unfolding kraft_def by (induction ls) auto
    then show ?thesis
      using G0 by simp
  qed
  have few: "(kraft (fold max ls 0) ls = 2 ^ fold max ls 0 \<and>
      length (syms ls (fold max ls 0)) < 2 ^ Suc (min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0))) \<or>
      fold max ls 0 \<le> 2 * min (max m0 (LEAST k. 1 \<le> k \<and> count_list ls k \<noteq> 0)) (fold max ls 0)"
    using G0 by simp
  have us': "unat (huft_used_'' y) = u" "u \<le> 0x3FFFF"
    using us by simp_all
  have t2: "tb M 0 L' = 2 ^ L' + 1" for M L'
    unfolding tb_def by simp
  note hb = huft_build_tab[OF ls n l15 m vt vm tm sy us' pv]
  show ?thesis
    apply (rule runs_to_weaken[OF hb])
    subgoal by (rule kr)
    subgoal by (rule few)
    subgoal using us by simp
    subgoal using us G0 t2 by simp
    subgoal premises p for r t
      using p G0 by auto
    done
qed

lemma inflate_codes_nz:
  assumes "inflate_codes lt dt bs j = Some (ts, i')"
  shows "\<exists>x \<in> set lt. x \<noteq> 0"
proof -
  obtain sy j1 where d: "decode_sym lt bs j = Some (sy, j1)"
    using assms by (cases rule: inflate_codes_SomeE) blast+
  obtain rest where "sy < length lt" "lt ! sy \<noteq> 0"
    by (rule decode_symE[OF d])
  then show ?thesis
    using nth_mem by blast
qed

lemma read_lens_nz:
  assumes "read_lens bt n bs j l acc = Some (lens, i')" "length acc < n"
  shows "\<exists>x \<in> set bt. x \<noteq> 0"
proof -
  obtain sy j1 where d: "decode_sym bt bs j = Some (sy, j1)"
    using assms by (cases rule: read_lens_SomeE) blast+
  obtain rest where "sy < length bt" "bt ! sy \<noteq> 0"
    by (rule decode_symE[OF d])
  then show ?thesis
    using nth_mem by blast
qed

lemma hbe_ll:
  assumes "hbe t = hbe y"
  shows "ll_'' t = ll_'' y"
  using arg_cong[OF assms, of ll_''] by (simp add: hbe_def)

lemma tab_ok_pos: "tab_ok ls G L V pl t0 u \<Longrightarrow> 2 \<le> t0"
  unfolding tab_ok_def by force

lemma get_bits_list_lt:
  assumes "get_bits_list (bytes_bits cs) i w n = Some (xs, i')"
  shows "\<forall>x \<in> set xs. x < 2 ^ w"
proof
  fix x assume "x \<in> set xs"
  then obtain k where k: "k < length xs" "x = xs ! k"
    by (auto simp: in_set_conv_nth)
  note gn = get_bits_list_nth[OF assms]
  have "get_bits (bytes_bits cs) (i + w * k) w = Some (xs ! k, i + w * k + w)"
    using gn k by simp
  then have "xs ! k = pbits cs (i + w * k) w"
    by (rule get_bits_pbits(1))
  then show "x < 2 ^ w"
    unfolding k(2) pbits_def using bits_nat_less'[of "map (pbit cs) [i + w * k..<i + w * k + w]"] by simp
qed

subsection \<open>The function in folded form\<close>

definition dyn_tail :: "32 word ptr \<Rightarrow> 32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow>
    (int, int, lifted_globals) exn_monad" where
  "dyn_tail tlp tdp blp bdp nl nd = do {
     modify (heap_w32_update (\<lambda>h. h(mptr blp := UCAST(32 signed \<rightarrow> 32) lbits)));
     liftE (do {
       guard (\<lambda>s. Ball (set (array_addrs LBp 31)) (IS_VALID(16 word) s));
       guard (\<lambda>s. Ball (set (array_addrs LEp 31)) (IS_VALID(16 word) s))
     });
     i \<leftarrow> liftE (huft_build' 0 nl 0x101 LBp LEp tlp blp);
     unless (i = 0) (do { liftE (when (i = 1) skip); throw i });
     modify (heap_w32_update (\<lambda>h. h(mptr bdp := UCAST(32 signed \<rightarrow> 32) dbits)));
     liftE (do {
       guard (\<lambda>s. Ball (set (array_addrs DBp 30)) (IS_VALID(16 word) s));
       guard (\<lambda>s. Ball (set (array_addrs DEp 30)) (IS_VALID(16 word) s))
     });
     i \<leftarrow> liftE (huft_build' nl nd 0 DBp DEp tdp bdp);
     unless (i = 0) (do { liftE (when (i = 1) skip); throw i });
     tl \<leftarrow> gets (\<lambda>s. heap_w32 s tlp);
     td \<leftarrow> gets (\<lambda>s. heap_w32 s tdp);
     bl \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (mptr blp)));
     bd \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (mptr bdp)));
     ret \<leftarrow> liftE (inflate_codes' tl td bl bd);
     throw (if ret \<noteq> 0 then 1 else 0)
   }"

definition bl_body :: "32 word \<Rightarrow> ulg \<times> 32 word \<times> 32 word \<Rightarrow> (ulg \<times> 32 word \<times> 32 word, lifted_globals) res_monad" where
  "bl_body w = (\<lambda>(b, j, k). do {
     (b, k) \<leftarrow> NBU 3 w (b, k);
     guard (\<lambda>s. Gzip_C.border.[unat j] < 0x13C);
     guard (\<lambda>s. j < 0x13);
     modify (ll_''_update (\<lambda>a. Arrays.update a (unat (Gzip_C.border.[unat j])) (u32_of_ulg b && 7)));
     return (shiftr b 3, j + 1, k - 3)
   })"

definition dyn_body :: "32 word ptr \<Rightarrow> 32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow>
    (int, lifted_globals) res_monad" where
  "dyn_body tlp tdp blp bdp = do {
     b \<leftarrow> gets bb_'';
     k \<leftarrow> gets bk_'';
     w \<leftarrow> gets outcnt_'';
     (b, k) \<leftarrow> NBU 5 w (b, k);
     nl \<leftarrow> return (0x101 + (u32_of_ulg b && 0x1F));
     (b, k) \<leftarrow> NBU 5 w (shiftr b 5, k - 5);
     nd \<leftarrow> return (1 + (u32_of_ulg b && 0x1F));
     (b, k) \<leftarrow> NBU 4 w (shiftr b 5, k - 5);
     condition (\<lambda>s. 0x11E < nl \<or> 0x1E < nd)
       (return 1)
       (do {
          (b, j, k) \<leftarrow> whileLoop (\<lambda>(ba, j, k) s. j < 4 + (u32_of_ulg b && 0xF)) (bl_body w) (shiftr b 4, 0, k - 4);
          j \<leftarrow> whileLoop (\<lambda>j s. j < 0x13)
            (\<lambda>j. do {
               guard (\<lambda>s. Gzip_C.border.[unat j] < 0x13C);
               modify (ll_''_update (\<lambda>a. Arrays.update a (unat (Gzip_C.border.[unat j])) 0));
               return (j + 1)
             }) j;
          modify (heap_w32_update (\<lambda>h. h(mptr blp := 7)));
          i \<leftarrow> huft_build' 0 0x13 0x13 NULL NULL tlp blp;
          condition (\<lambda>s. i \<noteq> 0)
            (do { when (i = 1) skip; return i })
            (condition (\<lambda>s. heap_w32 s tlp = 0)
               (return 2)
               (do {
                  guard (\<lambda>s. UCAST(32 \<rightarrow> 32 signed) (heap_w32 s (mptr blp)) <s 0x11);
                  guard (\<lambda>s. uint (heap_w32 s (mptr blp)) \<le> INT_MAX);
                  n \<leftarrow> return (nl + nd);
                  m \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (mask_bits.[unat (heap_w32 s (mptr blp))]));
                  finally (do {
                    (b, i, k, l) \<leftarrow> whileLoop (\<lambda>(b, i, k, l) s. word_of_int i < n) (rl_body tlp blp tdp m n w) (b, 0, k, 0);
                    modify (bb_''_update (\<lambda>old. b));
                    modify (bk_''_update (\<lambda>old. k));
                    dyn_tail tlp tdp blp bdp nl nd
                  })
                }))
        })
   }"

lemma inflate_dynamic_eq:
  "inflate_dynamic' = heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>a. UNIV)
     (\<lambda>tlp. heap_w32.assume_with_fresh_stack_ptr 1 (\<lambda>s. UNIV)
       (\<lambda>tdp. heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>sa. UNIV)
         (\<lambda>blp. heap_s32.assume_with_fresh_stack_ptr 1 (\<lambda>sb. UNIV)
           (\<lambda>bdp. dyn_body tlp tdp blp bdp))))"
  unfolding inflate_dynamic'_def dyn_body_def
  apply (simp only: NB_def[symmetric] NBU_def[symmetric] NBs_def[symmetric])
  apply (simp only: RLD_bind)
  apply (simp only: rl_body_def dyn_tail_def bl_body_def)
  done

subsection \<open>The code length code lengths\<close>

lemma wst_bl_loop: "wst q (whileLoop C (bl_body w) x)"
  unfolding bl_body_def NBU_def
  by (intro wst_intros wst_fill_inbuf) simp_all

lemma wst_rl_loop: "q \<noteq> tdp \<Longrightarrow> wst q (whileLoop C (rl_body tlp blp tdp m n w) x)"
  by (intro wst_whileLoop wst_rl_body)

lemma bl_loop1:
  fixes s :: lifted_globals and nb :: "32 word"
  assumes st: "dec_statel cs obs j os b0 k0 w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    and gl: "get_bits_list (bytes_bits cs) j 3 (unat nb) = Some (cl, j')" and nb: "unat nb \<le> 19"
  shows "whileLoop (\<lambda>(ba, j, k) s. j < nb) (bl_body w) (b0, 0, k0) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>b' k'. r = Result (b', nb, k') \<and> dec_statel cs obs j' os b' k' w t \<and> (outcnt_'' t = w \<or> src_eof_'' t \<noteq> 0 \<and> outcnt_'' t = 0) \<and> loerase t = loerase s \<and>
      (\<forall>k < unat nb. aview (ll_'' t) (Deflate_Spec.border ! k) = cl ! k) \<and>
      (\<forall>k. unat nb \<le> k \<longrightarrow> k < 19 \<longrightarrow> aview (ll_'' t) (Deflate_Spec.border ! k) = aview (ll_'' s) (Deflate_Spec.border ! k))\<rbrace>"
proof -
  note gn = get_bits_list_nth[OF gl]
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
        using p gn unfolding I_def B_def v by auto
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
      have g1: "get_bits (bytes_bits cs) (j + 3 * unat jw) (unat (3 :: 32 word)) = Some (cl ! unat jw, j + 3 * unat jw + 3)"
        using gn ujl by (simp add: mult.commute)
      have W3: "unat (3 :: 32 word) \<le> 16" and M7: "(7 :: 32 word) = mask (unat (3 :: 32 word))"
        by (simp_all add: mask_def)
      have ui1: "unat (jw + 1) = Suc (unat jw)"
      proof -
        have "unat (jw + 1) = unat jw + unat (1 :: 32 word)"
          by (rule unat_add_lem[THEN iffD1]) (use j19 in simp)
        then show ?thesis
          by simp
      qed
      show ?thesis
        unfolding v bl_body_def prod.case
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF NBU_field[OF stt ot W3 M7 g1]])
        subgoal premises q for r u
        proof -
          obtain b1 k1 where r: "r = Result (b1, k1)" and mv: "u32_of_ulg b1 AND 7 = of_nat (cl ! unat jw)"
            and st1: "dec_statel cs obs (j + 3 * unat jw + 3) os (b1 >> unat (3 :: 32 word)) (k1 - 3) w u"
            and o1: "outcnt_'' u = w \<or> src_eof_'' u \<noteq> 0 \<and> outcnt_'' u = 0" and e1: "dec_erase (oerase u) = dec_erase (oerase t)"
            using q by blast
          have llu: "ll_'' u = ll_'' t"
            using arg_cong[OF e1, of ll_''] by (simp add: dec_erase_def oerase_def)
          have cl8: "cl ! unat jw < 8"
          proof -
            have "cl ! unat jw = pbits cs (j + 3 * unat jw) 3"
              using get_bits_pbits(1)[OF g1] by simp
            then show ?thesis
              unfolding pbits_def using bits_nat_less'[of "map (pbit cs) [j + 3 * unat jw..<j + 3 * unat jw + 3]"] by simp
          qed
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

lemma bl_loop2:
  fixes s :: lifted_globals and j0 :: "32 word"
  assumes j0: "unat j0 \<le> 19"
  shows "(whileLoop (\<lambda>j s. j < 0x13)
      (\<lambda>j. do {
         guard (\<lambda>s. Gzip_C.border.[unat j] < 0x13C);
         modify (ll_''_update (\<lambda>a. Arrays.update a (unat (Gzip_C.border.[unat j])) 0));
         return (j + 1)
       }) j0 :: (32 word, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. r = Result 0x13 \<and> (\<exists>a. t = ll_''_update (\<lambda>_. a) s) \<and>
      (\<forall>k < 19. aview (ll_'' t) (Deflate_Spec.border ! k) = (if k < unat j0 then aview (ll_'' s) (Deflate_Spec.border ! k) else 0))\<rbrace>"
proof -
  define B where "B = Deflate_Spec.border"
  have Bd: "\<And>a b. a < 19 \<Longrightarrow> b < 19 \<Longrightarrow> B ! a = B ! b \<longleftrightarrow> a = b"
    unfolding B_def using border_facts(1,2) by (simp add: nth_eq_iff_index_eq)
  define I where "I = (\<lambda>(jw :: 32 word) (t :: lifted_globals). unat j0 \<le> unat jw \<and> unat jw \<le> 19 \<and>
    (\<exists>a. t = ll_''_update (\<lambda>_. a) s) \<and>
    (\<forall>k < 19. aview (ll_'' t) (B ! k) = (if k < unat j0 \<or> unat jw \<le> k then aview (ll_'' s) (B ! k) else 0)))"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(jw :: 32 word, t :: lifted_globals). 19 - unat jw)"])
    subgoal by simp
    subgoal
    proof -
      have e0: "\<exists>a. s = ll_''_update (\<lambda>_. a) s"
        by (rule exI[of _ "ll_'' s"]) simp
      show ?thesis
        unfolding I_def using j0 e0 by simp
    qed
    subgoal premises p for jw t
    proof -
      have nl: "\<not> jw < 0x13" and ex: "\<exists>a. t = ll_''_update (\<lambda>_. a) s"
        and av: "\<forall>k < 19. aview (ll_'' t) (B ! k) = (if k < unat j0 \<or> unat jw \<le> k then aview (ll_'' s) (B ! k) else 0)"
        and jl: "unat jw \<le> 19"
        using p unfolding I_def by simp_all
      have u19: "unat jw = 19"
        using nl jl by (simp add: word_less_nat_alt)
      have u13: "unat (0x13 :: 32 word) = 19"
        by simp
      have jw: "jw = 0x13"
        by (rule word_unat_eq_iff[THEN iffD2]) (simp only: u19 u13)
      have av': "\<forall>k < 19. aview (ll_'' t) (Deflate_Spec.border ! k) = (if k < unat j0 then aview (ll_'' s) (Deflate_Spec.border ! k) else 0)"
      proof (intro allI impI)
        fix k :: nat assume k: "k < 19"
        have "aview (ll_'' t) (B ! k) = (if k < unat j0 \<or> unat jw \<le> k then aview (ll_'' s) (B ! k) else 0)"
          using av k by blast
        then show "aview (ll_'' t) (Deflate_Spec.border ! k) = (if k < unat j0 then aview (ll_'' s) (Deflate_Spec.border ! k) else 0)"
          using k u19 unfolding B_def by simp
      qed
      show ?thesis
        using jw ex av' by simp
    qed
    subgoal premises p for jw t
    proof -
      have jl: "jw < 0x13" and i0: "unat j0 \<le> unat jw" and ta: "\<exists>a. t = ll_''_update (\<lambda>_. a) s"
        and av: "\<forall>k < 19. aview (ll_'' t) (B ! k) = (if k < unat j0 \<or> unat jw \<le> k then aview (ll_'' s) (B ! k) else 0)"
        using p unfolding I_def by simp_all
      obtain a where ta': "t = ll_''_update (\<lambda>_. a) s"
        using ta by blast
      have j19: "unat jw < 19"
        using jl by (simp add: word_less_nat_alt)
      have bv: "unat (Gzip_C.border.[unat jw]) = B ! unat jw"
        unfolding B_def by (rule border_val[OF j19])
      have b19: "B ! unat jw < 19"
        unfolding B_def by (rule border_lt[OF j19])
      have ui1: "unat (jw + 1) = Suc (unat jw)"
      proof -
        have "unat (jw + 1) = unat jw + unat (1 :: 32 word)"
          by (rule unat_add_lem[THEN iffD1]) (use j19 in simp)
        then show ?thesis
          by simp
      qed
      define t' where "t' = ll_''_update (\<lambda>a. Arrays.update a (unat (Gzip_C.border.[unat jw])) 0) t"
      have av1: "aview (ll_'' t') = (aview (ll_'' t))(B ! unat jw := 0)"
        unfolding t'_def using aview_update[of "unat (Gzip_C.border.[unat jw])" "ll_'' t" 0] bv b19 by simp
      have ta1: "\<exists>a. t' = ll_''_update (\<lambda>_. a) s"
        unfolding t'_def ta' by (rule exI[of _ "Arrays.update a (unat (Gzip_C.border.[unat jw])) 0"]) simp
      have av2: "\<forall>k < 19. aview (ll_'' t') (B ! k) = (if k < unat j0 \<or> unat (jw + 1) \<le> k then aview (ll_'' s) (B ! k) else 0)"
      proof (intro allI impI)
        fix k :: nat assume k: "k < 19"
        show "aview (ll_'' t') (B ! k) = (if k < unat j0 \<or> unat (jw + 1) \<le> k then aview (ll_'' s) (B ! k) else 0)"
        proof (cases "k = unat jw")
          case True
          then show ?thesis
            using av1 i0 ui1 by simp
        next
          case False
          have ne: "B ! k \<noteq> B ! unat jw"
            using Bd[of k "unat jw"] k j19 False by simp
          have e: "aview (ll_'' t') (B ! k) = aview (ll_'' t) (B ! k)"
            using av1 ne by simp
          have avk: "aview (ll_'' t) (B ! k) = (if k < unat j0 \<or> unat jw \<le> k then aview (ll_'' s) (B ! k) else 0)"
            using av k by blast
          show ?thesis
            unfolding e avk using False ui1 by (cases "unat jw \<le> k") (simp_all add: Suc_le_eq)
        qed
      qed
      have II: "I (jw + 1) t'"
        unfolding I_def using i0 ui1 j19 ta1 av2 by simp
      have MM: "19 - unat (jw + 1) < 19 - unat jw"
        unfolding ui1 using j19 by simp
      show ?thesis
        apply runs_to_vcg
        subgoal using bv b19 by (simp add: word_less_nat_alt)
        apply (fold t'_def)
        subgoal by (rule II)
        subgoal by (rule MM)
        done
    qed
    done
qed

subsection \<open>Building the literal/length and distance tables and decoding\<close>

lemma codes_fin:
  fixes t :: lifted_globals
  assumes tabs: "ic_tabs lt dt Ll Ld tlb tdb (pool_of t)" and st: "dec_state cs obs j os t"
    and sp: "inflate_codes lt dt (bytes_bits cs) j = Some (ts, i')" and lz: "lz_decode ts os = Some os'"
    and room: "length obs + length os' \<le> out_lim" and pv: "pool_valid t" and Ll: "Ll \<le> 16" and Ld: "Ld \<le> 16"
    and eb: "i' + 24 \<le> 8 * length cs"
  shows "(do { ret \<leftarrow> liftE (inflate_codes' tlb tdb (int Ll) (int Ld)); throw (if ret \<noteq> 0 then 1 else 0) }
      :: (int, int, lifted_globals) exn_monad) \<bullet> t
    \<lbrace>\<lambda>r u. r = Exn 0 \<and> dec_state cs obs i' os' u \<and> dst_cap_'' u = dst_cap_'' t \<and> pool_valid u \<and> ble u = ble t \<and>
      heap_w32 u = heap_w32 t\<rbrace>"
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF inflate_codes'_correct[OF tabs st sp lz room Ll Ld eb]])
  subgoal premises p for r u
  proof -
    have r: "r = Result 0" and q: "dec_state cs obs i' os' u" "pool_of u = pool_of t" "dst_cap_'' u = dst_cap_'' t"
      "doe u = doe t"
      using p by simp_all
    have pu: "pool_valid u"
      by (rule pool_valid_pool_of[OF q(2) pv])
    have hw: "heap_w32 u = heap_w32 t"
      using arg_cong[OF q(4), of heap_w32] by (simp add: doe_def dec_erase_def out_erase_def)
    show ?thesis
      unfolding r using q pu ble_doe[OF q(4)] hw by (simp add: runs_to_iff)
  qed
  done

definition dyn_dist :: "32 word ptr \<Rightarrow> 32 word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 signed word ptr \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow>
    (int, int, lifted_globals) exn_monad" where
  "dyn_dist tlp tdp blp bdp nl nd = do {
     modify (heap_w32_update (\<lambda>h. h(mptr bdp := UCAST(32 signed \<rightarrow> 32) dbits)));
     liftE (do {
       guard (\<lambda>s. Ball (set (array_addrs DBp 30)) (IS_VALID(16 word) s));
       guard (\<lambda>s. Ball (set (array_addrs DEp 30)) (IS_VALID(16 word) s))
     });
     i \<leftarrow> liftE (huft_build' nl nd 0 DBp DEp tdp bdp);
     unless (i = 0) (do { liftE (when (i = 1) skip); throw i });
     tl \<leftarrow> gets (\<lambda>s. heap_w32 s tlp);
     td \<leftarrow> gets (\<lambda>s. heap_w32 s tdp);
     bl \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (mptr blp)));
     bd \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (mptr bdp)));
     ret \<leftarrow> liftE (inflate_codes' tl td bl bd);
     throw (if ret \<noteq> 0 then 1 else 0)
   }"

lemma dyn_tail_split:
  "dyn_tail tlp tdp blp bdp nl nd = do {
     modify (heap_w32_update (\<lambda>h. h(mptr blp := UCAST(32 signed \<rightarrow> 32) lbits)));
     liftE (do {
       guard (\<lambda>s. Ball (set (array_addrs LBp 31)) (IS_VALID(16 word) s));
       guard (\<lambda>s. Ball (set (array_addrs LEp 31)) (IS_VALID(16 word) s))
     });
     i \<leftarrow> liftE (huft_build' 0 nl 0x101 LBp LEp tlp blp);
     unless (i = 0) (do { liftE (when (i = 1) skip); throw i });
     dyn_dist tlp tdp blp bdp nl nd
   }"
  unfolding dyn_tail_def dyn_dist_def by (simp add: bind_assoc)

lemma ctabs_valid:
  assumes "ctabs_ok y"
  shows "\<forall>x \<in> set (array_addrs LBp 31). IS_VALID(16 word) y x" "\<forall>x \<in> set (array_addrs LEp 31). IS_VALID(16 word) y x"
    "\<forall>x \<in> set (array_addrs DBp 30). IS_VALID(16 word) y x" "\<forall>x \<in> set (array_addrs DEp 30). IS_VALID(16 word) y x"
  using tab16_valid[of y LBp cplens_v] tab16_valid[of y LEp cplext_v] tab16_valid[of y DBp cpdist_v]
    tab16_valid[of y DEp cpdext_v] assms by (simp_all add: ctabs_ok_def)

lemma ctabs_ok_hm [simp]: "ctabs_ok (heap_w32_update f y) = ctabs_ok y"
  by (simp add: ctabs_ok_def tab16_def)

lemma ctabs_ok_hbe: "hbe t = hbe y \<Longrightarrow> ctabs_ok t = ctabs_ok y"
proof -
  assume h: "hbe t = hbe y"
  have "heap_w16 (hbe t) = heap_w16 (hbe y)" "IS_VALID(16 word) (hbe t) = IS_VALID(16 word) (hbe y)"
    using h by simp_all
  then have "heap_w16 t = heap_w16 y" "IS_VALID(16 word) t = IS_VALID(16 word) y"
    by (simp_all add: hbe_def)
  then show ?thesis
    by (rule ctabs_ok_cong)
qed

lemma dyn_dist_correct:
  fixes y :: lifted_globals and nl nd tlb :: "32 word"
  assumes dt: "dt = map (\<lambda>i. aview (ll_'' y) (unat nl + i)) [0..<unat nd]"
    and nd: "1 \<le> unat nd" "unat nd \<le> 30" "unat nl + unat nd \<le> 316"
    and hk: "huft_ok dt"
    and tl: "tab_ok lt Gl Ll Vl (pool_of y) (unat (heap_w32 y tlp)) (unat (huft_used_'' y))"
    and vl: "\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx lt v) = lit_v v" and Ll: "Ll \<le> 16"
    and st: "dec_state cs obs j os y" and sp: "inflate_codes lt dt (bytes_bits cs) j = Some (ts, i')"
    and lz: "lz_decode ts os = Some os'" and room: "length obs + length os' \<le> out_lim"
    and us: "unat (huft_used_'' y) \<le> 15190" and pv: "pool_valid y" and ct: "ctabs_ok y"
    and eb: "i' + 24 \<le> 8 * length cs"
    and hbl: "slv y blp = of_nat Ll" and vtd: "IS_VALID(32 word) y tdp" and vbd: "IS_VALID(32 word) y (mptr bdp)"
    and ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr bdp" "mptr blp \<noteq> tdp" "mptr blp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp"
  shows "dyn_dist tlp tdp blp bdp nl nd \<bullet> y \<lbrace>\<lambda>r t.
    (r = Exn 0 \<and> dec_state cs obs i' os' t \<and> dst_cap_'' t = dst_cap_'' y \<and> pool_valid t \<and> ble t = ble y \<and>
     (\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 y p))\<rbrace>"
proof -
  define y1 where "y1 = heap_w32_update (\<lambda>h. h(mptr bdp := UCAST(32 signed \<rightarrow> 32) dbits)) y"
  have dt1: "dt = map (\<lambda>i. aview (ll_'' y1) (unat nl + i)) [0..<unat nd]"
    using dt by (simp add: y1_def)
  have n: "1 \<le> unat nd" "unat nl + unat nd \<le> 316" "unat nd \<le> 288"
    using nd by simp_all
  have m: "slv y1 bdp = of_nat 6" "1 \<le> (6::nat)" "(6::nat) \<le> 9"
    by (simp_all add: y1_def dbits_def)
  have vy1: "IS_VALID(32 word) y1 tdp" "IS_VALID(32 word) y1 (mptr bdp)"
    using vtd vbd by (simp_all add: y1_def)
  have ct1: "ctabs_ok y1"
    using ct by (simp add: y1_def)
  have sy: "\<forall>k. unat (0 :: 32 word) + k < unat nd \<longrightarrow> IS_VALID(16 word) y1 (DEp +\<^sub>p int k) \<and> IS_VALID(16 word) y1 (DBp +\<^sub>p int k)"
  proof (intro allI impI)
    fix k assume "unat (0 :: 32 word) + k < unat nd"
    then have k: "k < 30"
      using nd by simp
    have "tab16 y1 DBp cpdist_v" "tab16 y1 DEp cpdext_v"
      using ct1 by (simp_all add: ctabs_ok_def)
    then show "IS_VALID(16 word) y1 (DEp +\<^sub>p int k) \<and> IS_VALID(16 word) y1 (DBp +\<^sub>p int k)"
      using k tab16_at(2) by simp
  qed
  have us1: "unat (huft_used_'' y1) = unat (huft_used_'' y)" "unat (huft_used_'' y) + 3 \<le> 0x3FFFF"
    using us by (simp_all add: y1_def)
  have us1': "unat (huft_used_'' y1) = unat (huft_used_'' y)" "unat (huft_used_'' y) + tb 30 15 6 \<le> 0x3FFFF"
    using us tb_values(2) by (simp_all add: y1_def)
  have pv1: "pool_valid y1"
    using pv by (simp add: y1_def pool_valid_upd)
  have st1: "dec_state cs obs j os y1"
    using st by (simp add: y1_def dec_state_upd)
  have pl1: "pool_of y1 = pool_of y"
    by (simp add: y1_def pool_of_upd)
  have fin: "(do { unless ((0::int) = 0) (do { liftE (when ((0::int) = 1) skip); throw 0 });
        tl \<leftarrow> gets (\<lambda>s. heap_w32 s tlp);
        td \<leftarrow> gets (\<lambda>s. heap_w32 s tdp);
        bl \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (mptr blp)));
        bd \<leftarrow> gets (\<lambda>s. sint (heap_w32 s (mptr bdp)));
        ret \<leftarrow> liftE (inflate_codes' tl td bl bd); throw (if ret \<noteq> 0 then 1 else 0) }
        :: (int, int, lifted_globals) exn_monad) \<bullet> t
      \<lbrace>\<lambda>r t'. (r = Exn 0 \<and> dec_state cs obs i' os' t' \<and> dst_cap_'' t' = dst_cap_'' y \<and> pool_valid t' \<and>
        ble t' = ble y \<and> (\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t' p = heap_w32 y p))\<rbrace>"
    if ht: "hbe t = hbe y1" and fr: "\<forall>x \<le> unat (huft_used_'' y). pool_of t x = pool_of y x" and pvt: "pool_valid t"
      and hmd: "slv t bdp = of_nat Ld" "Ld \<le> 16"
      and frt: "\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 y1 p"
      and dtab: "(\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of t) (unat (heap_w32 t tdp)) ud \<and>
          (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v)) \<or> (\<forall>x \<in> set dt. x = 0)"
    for t Ld
  proof -
    have rt: "heap_w32 t tlp = heap_w32 y tlp" "heap_w32 t (mptr blp) = heap_w32 y (mptr blp)"
      using frt ne by (simp_all add: y1_def)
    have stt: "dec_state cs obs j os t"
      using dec_state_hbe[OF ht] st1 by simp
    have ctt: "dst_cap_'' t = dst_cap_'' y"
      using hbe_dst_cap[OF ht] by (simp add: y1_def)
    have bt: "ble t = ble y"
      using ble_hbe[OF ht] by (simp add: y1_def)
    have tl2: "tab_ok lt Gl Ll Vl (pool_of t) (unat (heap_w32 t tlp)) (unat (huft_used_'' y))"
      using tab_ok_frame[OF tl fr] rt(1) by simp
    have tabs: "ic_tabs lt dt Ll Ld (heap_w32 t tlp) (heap_w32 t tdp) (pool_of t)"
      unfolding ic_tabs_def
    proof (rule conjI)
      show "\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl (pool_of t) (unat (heap_w32 t tlp)) ul \<and>
          (\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx lt v) = lit_v v)"
        using tl2 vl by blast
      show "(\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of t) (unat (heap_w32 t tdp)) ud \<and>
          (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v)) \<or> (\<forall>x \<in> set dt. x = 0)"
        by (rule dtab)
    qed
    have roomt: "length obs + length os' \<le> out_lim"
      using room ctt by simp
    have sd: "sint (heap_w32 t (mptr bdp)) = int Ld" "sint (heap_w32 t (mptr blp)) = int Ll"
      using hm_sint[of t bdp Ld] hm_sint[of y blp Ll] hmd hbl Ll rt(2) by simp_all
    note cf = codes_fin[OF tabs stt sp lz roomt pvt Ll hmd(2) eb]
    show ?thesis
      apply (simp only: simp_thms when_False return_bind)
      apply (rule gets_bind_runs)+
      apply (simp only: sd)
      apply (rule runs_to_weaken[OF cf])
      using ctt bt frt by (simp add: y1_def)
  qed
  show ?thesis
  proof (cases "\<forall>x \<in> set dt. x = 0")
    case True
    note zb = zero_build[OF dt1 n True m sy us1 pv1 vy1 ne(5)]
    show ?thesis
      unfolding dyn_dist_def
      apply runs_to_vcg
        apply (fold y1_def)
      subgoal using ctabs_valid(3)[OF ct] by blast
      subgoal using ctabs_valid(4)[OF ct] by blast
      apply (rule runs_to_weaken[OF zb])
      subgoal premises q for r t
      proof -
        have q1: "r = Result 0" "slv t bdp = 1" "hbe t = hbe y1" "pool_valid t"
          "\<forall>x \<le> unat (huft_used_'' y). pool_of t x = pool_of y1 x"
          "\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 y1 p"
          using q by simp_all
        have slv: "slv t bdp = of_nat 1" "(1::nat) \<le> 16"
          using q1(2) by simp_all
        have fr: "\<forall>x \<le> unat (huft_used_'' y). pool_of t x = pool_of y x"
          using q1(5) pl1 by simp
        show ?thesis
          unfolding q1(1)
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
          using fin[OF q1(3) fr q1(4) slv q1(6)] True by simp
      qed
      done
  next
    case False
    then have nz: "\<exists>x \<in> set dt. x \<noteq> 0"
      by blast
    have mm: "8 \<le> (6::nat) \<or> length dt < 2 ^ Suc 6"
      using dt nd by simp
    have Nl: "length dt \<le> 30"
      using dt nd by simp
    note ob = ok_build[OF dt1 n hk nz m mm _ Nl _ sy us1' pv1 vy1 ne(5), simplified]
    show ?thesis
      unfolding dyn_dist_def
      apply runs_to_vcg
        apply (fold y1_def)
      subgoal using ctabs_valid(3)[OF ct] by blast
      subgoal using ctabs_valid(4)[OF ct] by blast
      apply (rule runs_to_weaken[OF ob]; (assumption)?)
      subgoal premises q for r t
      proof -
        define Ld where "Ld = min (max 6 (LEAST k. 1 \<le> k \<and> count_list dt k \<noteq> 0)) (fold max dt 0)"
        have q1: "r = Result 0" "hbe t = hbe y1" "slv t bdp = of_nat Ld" "Ld \<le> 16"
          "\<exists>V. tab_ok dt (fold max dt 0) Ld V (pool_of t) (unat (heap_w32 t tdp)) (unat (huft_used_'' t)) \<and>
             (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> V (idx dt v) = symv (heap_w16 y1) 0 DBp DEp v)"
          "pool_valid t" "\<forall>x \<le> unat (huft_used_'' y). pool_of t x = pool_of y1 x"
          "\<forall>p. p \<noteq> tdp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 y1 p"
          using q unfolding Ld_def by simp_all
        have fr: "\<forall>x \<le> unat (huft_used_'' y). pool_of t x = pool_of y x"
          using q1(7) pl1 by simp
        obtain Vd where tdab: "tab_ok dt (fold max dt 0) Ld Vd (pool_of t) (unat (heap_w32 t tdp)) (unat (huft_used_'' t))"
          and vd: "\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> Vd (idx dt v) = symv (heap_w16 y1) 0 DBp DEp v"
          using q1(5) by blast
        have vd': "\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v"
          using vd symv_dist_v[OF ct1] by simp
        have dtab: "(\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of t) (unat (heap_w32 t tdp)) ud \<and>
            (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v)) \<or> (\<forall>x \<in> set dt. x = 0)"
          using tdab vd' by blast
        show ?thesis
          unfolding q1(1)
          apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
          using fin[OF q1(2) fr q1(6) q1(3,4) q1(8) dtab] by simp
      qed
      done
  qed
qed

lemma dyn_tail_correct:
  fixes y :: lifted_globals and nl nd :: "32 word"
  assumes lt: "lt = map (\<lambda>i. aview (ll_'' y) (unat (0 :: 32 word) + i)) [0..<unat nl]"
    and dt: "dt = map (\<lambda>i. aview (ll_'' y) (unat nl + i)) [0..<unat nd]"
    and nl: "257 \<le> unat nl" "unat nl \<le> 286" and nd: "1 \<le> unat nd" "unat nd \<le> 30"
    and hl: "huft_ok lt" and hd: "huft_ok dt"
    and st: "dec_state cs obs j os y" and sp: "inflate_codes lt dt (bytes_bits cs) j = Some (ts, i')"
    and lz: "lz_decode ts os = Some os'" and room: "length obs + length os' \<le> out_lim"
    and us: "unat (huft_used_'' y) = u" "u \<le> 5317" and pv: "pool_valid y" and ct: "ctabs_ok y"
    and eb: "i' + 24 \<le> 8 * length cs"
    and v: "IS_VALID(32 word) y tlp" "IS_VALID(32 word) y tdp" "IS_VALID(32 word) y (mptr blp)" "IS_VALID(32 word) y (mptr bdp)"
    and ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr blp" "tdp \<noteq> mptr blp" "tlp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp" "mptr blp \<noteq> mptr bdp"
  shows "dyn_tail tlp tdp blp bdp nl nd \<bullet> y \<lbrace>\<lambda>r t.
    (r = Exn 0 \<and> dec_state cs obs i' os' t \<and> dst_cap_'' t = dst_cap_'' y \<and> pool_valid t \<and> ble t = ble y \<and>
     (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 y p))\<rbrace>"
proof -
  define y1 where "y1 = heap_w32_update (\<lambda>h. h(mptr blp := UCAST(32 signed \<rightarrow> 32) lbits)) y"
  have vy1: "IS_VALID(32 word) y1 tlp" "IS_VALID(32 word) y1 (mptr blp)"
    using v by (simp_all add: y1_def)
  have lt1: "lt = map (\<lambda>i. aview (ll_'' y1) (unat (0 :: 32 word) + i)) [0..<unat nl]"
    using lt by (simp add: y1_def)
  have n: "1 \<le> unat nl" "unat (0 :: 32 word) + unat nl \<le> 316" "unat nl \<le> 288"
    using nl by simp_all
  have nz: "\<exists>x \<in> set lt. x \<noteq> 0"
    by (rule inflate_codes_nz[OF sp])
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
  note ob = ok_build[OF lt1 n hl nz m mm _ Nl _ sy us1 pv1 vy1 ne(2), simplified]
  show ?thesis
    unfolding dyn_tail_split
    apply runs_to_vcg
      apply (fold y1_def)
    subgoal using ctabs_valid(1)[OF ct] by blast
    subgoal using ctabs_valid(2)[OF ct] by blast
    apply (rule runs_to_weaken[OF ob]; (assumption)?)
    subgoal premises q for r t
    proof -
      define Ll where "Ll = min (max 9 (LEAST k. 1 \<le> k \<and> count_list lt k \<noteq> 0)) (fold max lt 0)"
      have q1: "r = Result 0" "hbe t = hbe y1" "slv t blp = of_nat Ll" "Ll \<le> 16"
        "\<exists>V. tab_ok lt (fold max lt 0) Ll V (pool_of t) (unat (heap_w32 t tlp)) (unat (huft_used_'' t)) \<and>
           (\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> V (idx lt v) = symv (heap_w16 y1) 257 LBp LEp v)"
        "unat (huft_used_'' t) \<le> 15190" "pool_valid t"
        "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> heap_w32 t p = heap_w32 y1 p"
        using q tb_values(1) us(2) unfolding Ll_def by simp_all
      have htt: "heap_typing t = heap_typing y"
        using hbe_typing[OF q1(2)] by (simp add: y1_def)
      have vt: "IS_VALID(32 word) t tdp" "IS_VALID(32 word) t (mptr bdp)"
        using v htt by simp_all
      obtain Vl where tl: "tab_ok lt (fold max lt 0) Ll Vl (pool_of t) (unat (heap_w32 t tlp)) (unat (huft_used_'' t))"
        and vl: "\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> Vl (idx lt v) = symv (heap_w16 y1) 257 LBp LEp v"
        using q1(5) by blast
      have vl': "\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx lt v) = lit_v v"
        using vl symv_lit_v[OF ct1] by simp
      have llt: "ll_'' t = ll_'' y"
        using hbe_ll[OF q1(2)] by (simp add: y1_def)
      have dt': "dt = map (\<lambda>i. aview (ll_'' t) (unat nl + i)) [0..<unat nd]"
        using dt llt by simp
      have stt: "dec_state cs obs j os t"
        using dec_state_hbe[OF q1(2)] st by (simp add: y1_def dec_state_upd)
      have ctt: "dst_cap_'' t = dst_cap_'' y"
        using hbe_dst_cap[OF q1(2)] by (simp add: y1_def)
      have bt: "ble t = ble y"
        using ble_hbe[OF q1(2)] by (simp add: y1_def)
      have cto: "ctabs_ok t"
        using ctabs_ok_hbe[OF q1(2)] ct1 by simp
      have roomt: "length obs + length os' \<le> out_lim"
        using room ctt by simp
      have nd': "1 \<le> unat nd" "unat nd \<le> 30" "unat nl + unat nd \<le> 316"
        using nl nd by simp_all
      note dd = dyn_dist_correct[OF dt' nd' hd tl vl' q1(4) stt sp lz roomt q1(6,7) cto eb q1(3) vt ne(1,4) ne(3)[symmetric] ne(6,5)]
      show ?thesis
        unfolding q1(1)
        apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF dd])
        using ctt bt q1(8) by (auto simp: y1_def)
    qed
    done
qed

subsection \<open>\<open>inflate_dynamic\<close>\<close>

lemma ctabs_ok_lerase:
  assumes "loerase t = loerase y"
  shows "ctabs_ok t = ctabs_ok y"
proof -
  have "heap_w16 (loerase t) = heap_w16 (loerase y)" "IS_VALID(16 word) (loerase t) = IS_VALID(16 word) (loerase y)"
    using assms by simp_all
  then have "heap_w16 t = heap_w16 y" "IS_VALID(16 word) t = IS_VALID(16 word) y"
    by (simp_all add: loerase_def dec_erase_def oerase_def)
  then show ?thesis
    by (rule ctabs_ok_cong)
qed

lemma dyn_body_correct:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s" and sp: "inflate_dynamic (bytes_bits cs) i = Some (ts, i')"
    and lz: "lz_decode ts os = Some os'" and room: "length obs + length os' \<le> out_lim"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and eb: "i' + 24 \<le> 8 * length cs"
    and v: "IS_VALID(32 word) s tlp" "IS_VALID(32 word) s tdp" "IS_VALID(32 word) s (mptr blp)" "IS_VALID(32 word) s (mptr bdp)"
    and ne: "tlp \<noteq> tdp" "tlp \<noteq> mptr blp" "tdp \<noteq> mptr blp" "tlp \<noteq> mptr bdp" "tdp \<noteq> mptr bdp" "mptr blp \<noteq> mptr bdp"
  shows "dyn_body tlp tdp blp bdp \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> dec_state cs obs i' os' t \<and> dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> ble t = ble s \<and>
     (\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow> heap_w32 t p = heap_w32 s p))\<rbrace>"
  using sp
proof (cases rule: inflate_dynamic_SomeE)
  case (1 hl i1 hd i2 hc i3 cl i4 lens i5)
  define w where "w = outcnt_'' s"
  have st0: "dec_statel cs obs i os (bb_'' s) (bk_'' s) w s" and oc: "outcnt_'' s = w \<or> src_eof_'' s \<noteq> 0 \<and> outcnt_'' s = 0"
    using st by (simp_all add: dec_state_statel w_def)
  have W5: "unat (5 :: 32 word) \<le> 16" and M5: "(0x1F :: 32 word) = mask (unat (5 :: 32 word))"
    and W4: "unat (4 :: 32 word) \<le> 16" and M4: "(0xF :: 32 word) = mask (unat (4 :: 32 word))"
    by (simp_all add: mask_def)
  have g1: "get_bits (bytes_bits cs) i (unat (5 :: 32 word)) = Some (hl, i1)"
    using 1(1) by simp
  have g2: "get_bits (bytes_bits cs) i1 (unat (5 :: 32 word)) = Some (hd, i2)"
    using 1(2) by simp
  have g3: "get_bits (bytes_bits cs) i2 (unat (4 :: 32 word)) = Some (hc, i3)"
    using 1(3) by simp
  show ?thesis
    unfolding dyn_body_def
    apply runs_to_vcg
    apply (fold w_def)
    apply (rule runs_to_weaken[OF NBU_field[OF st0 oc W5 M5 g1]])
    subgoal premises p for r u1
    proof -
      obtain b1 k1 where r: "r = Result (b1, k1)" and mv1: "u32_of_ulg b1 AND 0x1F = of_nat hl"
        and st1: "dec_statel cs obs i1 os (b1 >> 5) (k1 - 5) w u1" and o1: "outcnt_'' u1 = w \<or> src_eof_'' u1 \<noteq> 0 \<and> outcnt_'' u1 = 0"
        and e1: "dec_erase (oerase u1) = dec_erase (oerase s)" and hl32: "hl < 32"
        using p by auto
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv1)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF NBU_field[OF st1 o1 W5 M5 g2]])
        subgoal premises p2 for r2 u2
        proof -
          obtain b2 k2 where r2: "r2 = Result (b2, k2)" and mv2: "u32_of_ulg b2 AND 0x1F = of_nat hd"
            and st2: "dec_statel cs obs i2 os (b2 >> 5) (k2 - 5) w u2" and o2: "outcnt_'' u2 = w \<or> src_eof_'' u2 \<noteq> 0 \<and> outcnt_'' u2 = 0"
            and e2: "dec_erase (oerase u2) = dec_erase (oerase u1)" and hd32: "hd < 32"
            using p2 by auto
          show ?thesis
            unfolding r2
            apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv2)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF NBU_field[OF st2 o2 W4 M4 g3]])
            subgoal premises p3 for r3 u3
            proof -
              obtain b3 k3 where r3: "r3 = Result (b3, k3)" and mv3: "u32_of_ulg b3 AND 0xF = of_nat hc"
                and st3: "dec_statel cs obs i3 os (b3 >> 4) (k3 - 4) w u3" and o3: "outcnt_'' u3 = w \<or> src_eof_'' u3 \<noteq> 0 \<and> outcnt_'' u3 = 0"
                and e3: "dec_erase (oerase u3) = dec_erase (oerase u2)" and hc16: "hc < 16"
                using p3 by auto
              have uNL: "unat (0x101 + of_nat hl :: 32 word) = 257 + hl"
                using hl32 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              have uND: "unat (1 + of_nat hd :: 32 word) = 1 + hd"
                using hd32 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              have uNB: "unat (4 + of_nat hc :: 32 word) = 4 + hc"
                using hc16 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
              have nb19: "unat (4 + of_nat hc :: 32 word) \<le> 19"
                using uNB hc16 by simp
              have cnd: "\<not> (0x11E < (0x101 + of_nat hl :: 32 word) \<or> 0x1E < (1 + of_nat hd :: 32 word))"
                using uNL uND 1(4,5) by (simp add: word_less_nat_alt)
              have e3s: "dec_erase (oerase u3) = dec_erase (oerase s)"
                using e3 e2 e1 by simp
              have hw3: "heap_w32 u3 = heap_w32 s"
                using arg_cong[OF e3s, of heap_w32] by (simp add: dec_erase_def oerase_def)
              have gl: "get_bits_list (bytes_bits cs) i3 3 (unat (4 + of_nat hc :: 32 word)) = Some (cl, i4)"
                using 1(6) uNB by simp
              show ?thesis
                unfolding r3
                apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result mv3)
                apply runs_to_vcg
                subgoal using cnd by simp
                subgoal using cnd by simp
                apply (rule runs_to_weaken[OF runs_to_partial_add[OF bl_loop1[OF st3 o3 gl nb19]
                      wst_frame[where P = "\<lambda>_. True", OF wst_bl_loop]]])
                subgoal premises p4 for r4 u4
                proof -
                  obtain b4 k4 where r4: "r4 = Result (b4, 4 + of_nat hc, k4)" and st4: "dec_statel cs obs i4 os b4 k4 w u4"
                    and o4: "outcnt_'' u4 = w \<or> src_eof_'' u4 \<noteq> 0 \<and> outcnt_'' u4 = 0" and l4: "loerase u4 = loerase u3"
                    and a4: "\<forall>k < unat (4 + of_nat hc :: 32 word). aview (ll_'' u4) (Deflate_Spec.border ! k) = cl ! k"
                    and hw4: "\<forall>q. True \<longrightarrow> heap_w32 u4 q = heap_w32 u3 q"
                    using p4 by blast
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
                        using get_bits_list_nth[OF gl] by simp
                      have bt: "\<forall>x < 19. aview (ll_'' u5) x = bl_lens cl ! x"
                      proof (intro allI impI)
                        fix x :: nat assume x: "x < 19"
                        obtain k where k: "k < 19" "x = Deflate_Spec.border ! k"
                          "bl_lens cl ! x = (if k < length cl then cl ! k else 0)"
                          using bl_lens_nth[of cl x] x lcl nb19 by auto
                        show "aview (ll_'' u5) x = bl_lens cl ! x"
                          using a5 a4 k lcl by auto
                      qed
                      have le7: "\<forall>x \<in> set (bl_lens cl). x \<le> 7"
                      proof
                        have c8: "\<forall>x \<in> set cl. x < 2 ^ 3"
                          by (rule get_bits_list_lt[OF gl])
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
                      have nlnd: "unat (0x101 + of_nat hl :: 32 word) + unat (1 + of_nat hd :: 32 word) = 257 + hl + (1 + hd)"
                        using uNL uND by simp
                      have rl: "read_lens (bl_lens cl) (257 + hl + (1 + hd)) (bytes_bits cs) i4 0 [] = Some (lens, i5)"
                        using 1(8) .
                      have nz: "\<exists>x \<in> set (bl_lens cl). x \<noteq> 0"
                        by (rule read_lens_nz[OF rl]) simp
                      have m: "slv y1 blp = of_nat 7" "1 \<le> (7::nat)" "(7::nat) \<le> 9"
                        by (simp_all add: y1_def)
                      have ht5: "heap_typing u5 = heap_typing s"
                        by (rule loerase_typing[OF l5])
                      have vy1: "IS_VALID(32 word) y1 tlp" "IS_VALID(32 word) y1 (mptr blp)"
                        using v ht5 by (simp_all add: y1_def)
                      have mm: "8 \<le> (7::nat) \<or> length (bl_lens cl) < 2 ^ Suc 7"
                        by simp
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
                      have Nl: "length (bl_lens cl) \<le> 19"
                        by simp
                      have G7: "fold max (bl_lens cl) 0 \<le> 7"
                        using fold_max_in[of "bl_lens cl" 0] le7 by auto
                      note ob = ok_build[OF ls n 1(7) nz m mm _ Nl _ sy us1 pv1 vy1 ne(2), simplified]
                      show ?thesis
                        unfolding r5
                        apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result)
                        apply runs_to_vcg
                        apply (fold y1_def)
                        apply (rule runs_to_weaken[OF ob])
                        subgoal premises q for r6 t6
                        proof -
                          define L where "L = min (max 7 (LEAST k. 1 \<le> k \<and> count_list (bl_lens cl) k \<noteq> 0)) (fold max (bl_lens cl) 0)"
                          have q1: "r6 = Result 0" "hbe t6 = hbe y1" "slv t6 blp = of_nat L" "L \<le> 16"
                            "fold max (bl_lens cl) 0 \<le> 7 \<longrightarrow> L = fold max (bl_lens cl) 0"
                            "\<exists>V. tab_ok (bl_lens cl) (fold max (bl_lens cl) 0) L V (pool_of t6) (unat (heap_w32 t6 tlp)) (unat (huft_used_'' t6)) \<and>
                               (\<forall>v < length (bl_lens cl). bl_lens cl ! v \<noteq> 0 \<longrightarrow> V (idx (bl_lens cl) v) = symv (heap_w16 y1) 0x13 NULL NULL v)"
                            "unat (huft_used_'' t6) \<le> used + tb 19 15 7" "pool_valid t6"
                            "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> heap_w32 t6 p = heap_w32 y1 p"
                            using q unfolding L_def by simp_all
                          have LG: "L = fold max (bl_lens cl) 0"
                            using q1(5) G7 by simp
                          obtain V where tV: "tab_ok (bl_lens cl) (fold max (bl_lens cl) 0) L V (pool_of t6) (unat (heap_w32 t6 tlp)) (unat (huft_used_'' t6))"
                            and vV: "\<forall>v < length (bl_lens cl). bl_lens cl ! v \<noteq> 0 \<longrightarrow> V (idx (bl_lens cl) v) = symv (heap_w16 y1) 0x13 NULL NULL v"
                            using q1(6) by blast
                          have vv: "\<forall>v < length (bl_lens cl). bl_lens cl ! v \<noteq> 0 \<longrightarrow> V (idx (bl_lens cl) v) = (16, v)"
                            using vV symv_bl by simp
                          have tabs: "bl_tab (bl_lens cl) (nat (int L)) (heap_w32 t6 tlp) (pool_of t6)"
                            unfolding bl_tab_def
                            by (intro exI[of _ "fold max (bl_lens cl) 0"] exI[of _ V] exI[of _ "unat (huft_used_'' t6)"])
                              (use tV LG vv in simp)
                          have t0: "heap_w32 t6 tlp \<noteq> 0"
                          proof -
                            obtain V where "tab_ok (bl_lens cl) (fold max (bl_lens cl) 0) L V (pool_of t6) (unat (heap_w32 t6 tlp)) (unat (huft_used_'' t6))"
                              using q1(6) by blast
                            then have "2 \<le> unat (heap_w32 t6 tlp)"
                              by (rule tab_ok_pos)
                            then show ?thesis
                              by (auto simp: unat_eq_zero)
                          qed
                          have hw6: "heap_w32 t6 (mptr blp) = of_nat L"
                            using q1(3) by simp
                          have uL: "unat (of_nat L :: 32 word) = L"
                            using q1(4) by (simp add: unat_of_nat_eq)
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
                              using q1(4) sint_of_nat_small[of L] by simp
                            ultimately show "UCAST(32 \<rightarrow> 32 signed) (heap_w32 t6 (mptr blp)) <s 0x11"
                              "uint (heap_w32 t6 (mptr blp)) \<le> INT_MAX"
                              using hw6 q1(4) by (simp_all add: word_sless_alt INT_MAX_def)
                          qed
                          have stt: "dec_statel cs obs i4 os b4 k4 w t6"
                            using dec_statel_hbe[OF q1(2)] st5 by (simp add: y1_def)
                          have ot: "outcnt_'' t6 = w \<or> src_eof_'' t6 \<noteq> 0 \<and> outcnt_'' t6 = 0"
                            using hbe_outcnt[OF q1(2)] hbe_src_eof[OF q1(2)] o5 by (simp add: y1_def)
                          have bL: "0 \<le> int L" "int L \<le> 16"
                            using q1(4) by simp_all
                          have un: "unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word) = 257 + hl + (1 + hd)"
                            using hl32 hd32 by (simp add: unat_add_lem[THEN iffD1] unat_of_nat_eq)
                          have rl': "read_lens (bl_lens cl) (unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word)) (bytes_bits cs) i4 0 [] = Some (lens, i5)"
                            using rl un by simp
                          have n316: "unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word) \<le> 316"
                            using un 1(4,5) by simp
                          show ?thesis
                            unfolding q1(1)
                            apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case case_exception_or_result_Result)
                            apply runs_to_vcg
                            subgoal using t0 by simp
                            subgoal using g6 by simp
                            subgoal using g6 by simp
                            apply (rule runs_to_weaken[OF runs_to_partial_add[OF rl_loop[OF tabs length_bl_lens bL stt ot rl' n316 sl6 mm6]
                                  wst_frame[where P = "\<lambda>q. q \<noteq> tdp", OF wst_rl_loop]]])
                            subgoal by simp
                            subgoal premises p7 for r7 t7
                            proof -
                              obtain b7 i7 k7 l7 where r7: "r7 = Result (b7, i7, k7, l7)"
                                and st7: "dec_statel cs obs i5 os b7 k7 w t7" and o7: "outcnt_'' t7 = w \<or> src_eof_'' t7 \<noteq> 0 \<and> outcnt_'' t7 = 0"
                                and len: "length lens = unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word)"
                                and av: "\<forall>k < unat (0x102 + (word_of_nat hl + word_of_nat hd) :: 32 word). aview (ll_'' t7) k = lens ! k"
                                and l7: "loerase t7 = loerase t6"
                                and hw7: "\<forall>q. q \<noteq> tdp \<longrightarrow> heap_w32 t7 q = heap_w32 t6 q"
                                using p7 by blast
                              define t8 where "t8 = bk_''_update (\<lambda>old. k7) (bb_''_update (\<lambda>old. b7) t7)"
                              have e70: "src_eof_'' t7 = 0"
                              proof -
                                have "i5 \<le> i'"
                                  using inflate_codes_pos[OF 1(11)] by simp
                                then show ?thesis
                                  using st7 eb by (intro dec_oklr_eof0[of cs i5 b7 k7 t7]) (auto simp: dec_statel_def dec_okl_def)
                              qed
                              have o7': "outcnt_'' t7 = w"
                                using o7 e70 by simp
                              have e7: "t7\<lparr>outcnt_'' := w\<rparr> = t7"
                                by (simp add: o7'[symmetric])
                              have st8: "dec_state cs obs i5 os t8"
                                using statel_writeback[OF st7] unfolding t8_def by (subst (asm) e7) simp
                              have lt8: "take (unat (0x101 + of_nat hl :: 32 word)) lens =
                                  map (\<lambda>i. aview (ll_'' t8) (unat (0 :: 32 word) + i)) [0..<unat (0x101 + of_nat hl :: 32 word)]"
                                by (rule nth_equalityI) (use len av un uNL in \<open>simp_all add: t8_def del: upt_Suc\<close>)
                              have dt8: "drop (unat (0x101 + of_nat hl :: 32 word)) lens =
                                  map (\<lambda>i. aview (ll_'' t8) (unat (0x101 + of_nat hl :: 32 word) + i)) [0..<unat (1 + of_nat hd :: 32 word)]"
                                by (rule nth_equalityI) (use len av un uNL uND in \<open>simp_all add: t8_def del: upt_Suc\<close>)
                              have nlb: "257 \<le> unat (0x101 + of_nat hl :: 32 word)" "unat (0x101 + of_nat hl :: 32 word) \<le> 286"
                                and ndb: "1 \<le> unat (1 + of_nat hd :: 32 word)" "unat (1 + of_nat hd :: 32 word) \<le> 30"
                                using uNL uND 1(4,5) by simp_all
                              have hl': "huft_ok (take (unat (0x101 + of_nat hl :: 32 word)) lens)"
                                and hd': "huft_ok (drop (unat (0x101 + of_nat hl :: 32 word)) lens)"
                                and sp8: "inflate_codes (take (unat (0x101 + of_nat hl :: 32 word)) lens)
                                   (drop (unat (0x101 + of_nat hl :: 32 word)) lens) (bytes_bits cs) i5 = Some (ts, i')"
                                using 1(9-11) uNL by simp_all
                              have c6: "dst_cap_'' t6 = dst_cap_'' s"
                                using hbe_dst_cap[OF q1(2)] loerase_sel(2)[OF l5] by (simp add: y1_def)
                              have ct8: "dst_cap_'' t8 = dst_cap_'' s"
                                using loerase_sel(2)[OF l7] c6 by (simp add: t8_def)
                              have b6: "ble t6 = ble s"
                                using ble_hbe[OF q1(2)] ble_lerase[OF l5] by (simp add: y1_def)
                              have b8: "ble t8 = ble s"
                                using ble_lerase[OF l7] b6 by (simp add: t8_def ble_def hbe_def doe_def dec_erase_def out_erase_def)
                              have room8: "length obs + length os' \<le> out_lim"
                                using room ct8 by simp
                              have us8: "unat (huft_used_'' t8) = unat (huft_used_'' t6)" "unat (huft_used_'' t6) \<le> 5317"
                                using loerase_sel(3)[OF l7] q1(7) us(2) tb_values(3) by (simp_all add: t8_def)
                              have pv8: "pool_valid t8"
                                using loerase_sel(4)[OF l7] q1(8) by (simp add: t8_def pool_valid_def)
                              have ct6: "ctabs_ok t6"
                                using ctabs_ok_hbe[OF q1(2)] ctabs_ok_lerase[OF l5] ct by (simp add: y1_def)
                              have ctab8: "ctabs_ok t8"
                                using ctabs_ok_lerase[OF l7] ct6 by (simp add: t8_def ctabs_ok_def tab16_def)
                              have ht8: "heap_typing t8 = heap_typing s"
                                using loerase_typing[OF l7] hbe_typing[OF q1(2)] ht5 by (simp add: t8_def y1_def)
                              have v8: "IS_VALID(32 word) t8 tlp" "IS_VALID(32 word) t8 tdp" "IS_VALID(32 word) t8 (mptr blp)"
                                "IS_VALID(32 word) t8 (mptr bdp)"
                                using v ht8 by simp_all
                              note DT = dyn_tail_correct[OF lt8 dt8 nlb ndb hl' hd' st8 sp8 lz room8 us8 pv8 ctab8 eb v8 ne]
                              have hw8: "\<forall>p. p \<noteq> tlp \<longrightarrow> p \<noteq> tdp \<longrightarrow> p \<noteq> mptr blp \<longrightarrow> p \<noteq> mptr bdp \<longrightarrow>
                                  heap_w32 t8 p = heap_w32 s p"
                                using hw7 q1(9) hw5 by (simp add: t8_def y1_def)
                              show ?thesis
                                unfolding r7
                                apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                                apply runs_to_vcg
                                apply (fold t8_def)
                                apply (rule runs_to_weaken[OF DT])
                                using ct8 b8 hw8 by auto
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
        done
    qed
    done
qed

theorem inflate_dynamic'_correct:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i os s" and sp: "inflate_dynamic (bytes_bits cs) i = Some (ts, i')"
    and lz: "lz_decode ts os = Some os'" and room: "length obs + length os' \<le> out_lim"
    and us: "unat (huft_used_'' s) = used" "used \<le> 4000" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and eb: "i' + 24 \<le> 8 * length cs"
  shows "inflate_dynamic' \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> dec_state cs obs i' os' t \<and> dst_cap_'' t = dst_cap_'' s \<and> pool_valid t \<and> ble t = ble s \<and>
     (\<forall>p. IS_VALID(32 word) s p \<longrightarrow> heap_w32 t p = heap_w32 s p))\<rbrace>"
proof -
  have "inflate_dynamic' \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> dec_state cs obs i' os' t \<and> dst_cap_'' t = dst_cap_'' s \<and> pool_valid t) \<and> ble t = ble s \<and>
     (\<forall>p. IS_VALID(32 word) s p \<longrightarrow> heap_w32 t p = heap_w32 s p)\<rbrace>"
    unfolding inflate_dynamic_eq
    apply (rule stack4_wrap)
    subgoal premises Y for y tlp tdp blp bdp
    proof -
      note TY = stk_transport[OF Y(1) Y(2)]
      have sy: "dec_state cs obs i os y" "unat (huft_used_'' y) = used" "pool_valid y" "ctabs_ok y"
        "dst_cap_'' y = dst_cap_'' s"
        using TY st us pv ct by simp_all
      show ?thesis
        by (rule runs_to_weaken[OF dyn_body_correct[OF sy(1) sp lz room sy(2) us(2) sy(3,4) eb Y(3-12)]])
          (use sy(5) in simp)
    qed
    subgoal premises Q for r u u'
      using Q stk_transport[OF Q(2) Q(3)] by simp
    done
  then show ?thesis
    by simp
qed

end

end
