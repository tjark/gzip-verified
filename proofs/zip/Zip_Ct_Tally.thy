theory Zip_Ct_Tally
  imports Zip_Flush_Block
begin

section \<open>\<open>ct_tally\<close>: recording a token\<close>

lemma bit_pow2_8:
  fixes FB :: "8 word"
  assumes "unat FB = 2 ^ j" "j < 8"
  shows "bit FB i \<longleftrightarrow> i = j"
proof -
  have u: "unat (2 ^ j :: 8 word) = 2 ^ j"
    using assms(2) by (simp add: unat_power_lower)
  have "FB = 2 ^ j"
    by (rule word_unat_eq_iff[THEN iffD2]) (use assms(1) u in simp)
  then show ?thesis
    using assms(2) by (auto simp: bit_simps)
qed

lemma flag_view:
  fixes BUF :: "8 word[4096]" and F FB :: "8 word" and m :: bool
  assumes n: "n < 32767" and fb: "unat FB = 2 ^ (n mod 8)" and f3: "\<forall>j. n mod 8 \<le> j \<longrightarrow> \<not> bit F j"
    and k: "k \<le> n"
  defines "F' \<equiv> (if m then F OR FB else F)"
  shows "bit ((if (n + 1) mod 8 = 0 then Arrays.update (Arrays.update BUF (n div 8) F') (n div 8 + 1) 0
      else Arrays.update BUF (n div 8) F').[k div 8]) (k mod 8) =
    (if k < n then bit ((Arrays.update BUF (n div 8) F).[k div 8]) (k mod 8) else m)"
proof -
  have ld: "n div 8 < 4096"
    using n by simp
  have kd: "k div 8 \<le> n div 8"
    using k by (simp add: div_le_mono)
  have nd: "k div 8 \<noteq> n div 8 + 1"
    using kd by simp
  have bF: "bit F' i \<longleftrightarrow> bit F i \<or> (m \<and> i = n mod 8)" for i
    unfolding F'_def using bit_pow2_8[OF fb] by (auto simp: bit_simps)
  have upd: "(if (n + 1) mod 8 = 0 then Arrays.update (Arrays.update BUF (n div 8) F') (n div 8 + 1) 0
      else Arrays.update BUF (n div 8) F').[k div 8] = (Arrays.update BUF (n div 8) F').[k div 8]"
  proof (cases "(n + 1) mod 8 = 0")
    case True
    have "n div 8 + 1 < 4096"
      using n True by presburger
    moreover have "k div 8 < 4096"
      using kd ld by simp
    ultimately show ?thesis
      using True nd by simp
  qed simp
  show ?thesis
  proof (cases "k div 8 = n div 8")
    case True
    then have "(Arrays.update BUF (n div 8) F').[k div 8] = F'" "(Arrays.update BUF (n div 8) F).[k div 8] = F"
      using ld by simp_all
    moreover have "k < n \<longleftrightarrow> k mod 8 < n mod 8"
      using True k by (metis div_mult_mod_eq le_neq_implies_less nat_add_left_cancel_less)
    moreover have "k = n \<longleftrightarrow> k mod 8 = n mod 8"
      using True by (metis div_mult_mod_eq)
    ultimately show ?thesis
      unfolding upd using bF f3 k by auto
  next
    case False
    then have "k < n"
      using k by auto
    then show ?thesis
      unfolding upd using False ld kd by simp
  qed
qed

lemma ptr_add_inj16:
  fixes p :: "16 word ptr"
  assumes "p +\<^sub>p int i = p +\<^sub>p int j" "i < 2 ^ 31" "j < 2 ^ 31"
  shows "i = j"
proof -
  have e: "(of_nat (i * 2) :: addr) = of_nat (j * 2)"
    using assms(1) by (simp add: ptr_add_def)
  have b: "i * 2 < 2 ^ 32" "j * 2 < 2 ^ 32"
    using assms(2,3) by simp_all
  have "take_bit LENGTH(addr_bitsize) (i * 2) = take_bit LENGTH(addr_bitsize) (j * 2)"
    using word_of_nat_eq_iff[THEN iffD1, OF e] .
  then have "i * 2 = j * 2"
    using b by (simp add: take_bit_nat_eq_self)
  then show ?thesis
    by simp
qed

context zip_pre
begin

lemma mod8_step:
  fixes n :: nat
  shows "(n + 1) mod 8 = 0 \<Longrightarrow> (n + 1) div 8 = n div 8 + 1"
    "(n + 1) mod 8 \<noteq> 0 \<Longrightarrow> (n + 1) div 8 = n div 8"
    "(n + 1) mod 8 \<noteq> 0 \<Longrightarrow> (n + 1) mod 8 = n mod 8 + 1"
    "(n + 1) mod 8 \<noteq> 0 \<Longrightarrow> n mod 8 < 7"
  unfolding Suc_eq_plus1[symmetric] by (auto simp: mod_Suc div_Suc split: if_split_asm)

definition buf_mem :: "lifted_globals \<Rightarrow> bool" where
  "buf_mem s \<longleftrightarrow> (\<forall>k < 32768. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int k) \<and>
       \<not> in_buf (outbuf_'' s) 32768 (inbuf_'' s +\<^sub>p int k) \<and>
       \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (inbuf_'' s +\<^sub>p int k)) \<and>
     (\<forall>k < 32768. IS_VALID(16 word) s (d_buf_'' s +\<^sub>p int k))"

definition blk_st :: "lifted_globals \<Rightarrow> bool" where
  "blk_st s \<longleftrightarrow> tables_ok s \<and> static_ok s \<and> descs_ok s \<and> buf_mem s \<and> unat (last_lit_'' s) \<le> 32767 \<and>
     unat (last_flags_'' s) = unat (last_lit_'' s) div 8 \<and> unat (flag_bit_'' s) = 2 ^ (unat (last_lit_'' s) mod 8) \<and>
     (\<forall>j. unat (last_lit_'' s) mod 8 \<le> j \<longrightarrow> \<not> bit (flags_'' s) j) \<and>
     unat (last_dist_'' s) = mc (fl_st s) (unat (last_lit_'' s)) \<and> tok_mem (fl_st s) \<and> freq_ok s \<and> etabs_ok s \<and>
     opt_len_'' s = 0 \<and> static_len_'' s = 0"

definition tl_erase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "tl_erase y = y\<lparr>heap_w8 := (\<lambda>_. 0), heap_w16 := (\<lambda>_. 0),
     trees_'' := ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' y.[i]), last_lit_'' := 0, last_dist_'' := 0,
     last_flags_'' := 0, flags_'' := 0, flag_bit_'' := 0, flag_buf_'' := undefined\<rparr>"

lemma tl_sel:
  assumes "tl_erase t = tl_erase s"
  shows "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s"
    "base_length_'' t = base_length_'' s" "base_dist_'' t = base_dist_'' s" "descs_'' t = descs_'' s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s"
    "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    "\<And>i. i < 991 \<Longrightarrow> Len (trees_'' t.[i]) = Len (trees_'' s.[i])"
proof -
  have "length_code_'' (tl_erase t) = length_code_'' (tl_erase s)" "dist_code_'' (tl_erase t) = dist_code_'' (tl_erase s)"
    "base_length_'' (tl_erase t) = base_length_'' (tl_erase s)" "base_dist_'' (tl_erase t) = base_dist_'' (tl_erase s)"
    "descs_'' (tl_erase t) = descs_'' (tl_erase s)" "inbuf_'' (tl_erase t) = inbuf_'' (tl_erase s)"
    "d_buf_'' (tl_erase t) = d_buf_'' (tl_erase s)" "outbuf_'' (tl_erase t) = outbuf_'' (tl_erase s)"
    "dst_'' (tl_erase t) = dst_'' (tl_erase s)" "dst_cap_'' (tl_erase t) = dst_cap_'' (tl_erase s)"
    "(\<lambda>p. IS_VALID(8 word) (tl_erase t) p) = (\<lambda>p. IS_VALID(8 word) (tl_erase s) p)"
    "(\<lambda>p. IS_VALID(16 word) (tl_erase t) p) = (\<lambda>p. IS_VALID(16 word) (tl_erase s) p)"
    "trees_'' (tl_erase t) = trees_'' (tl_erase s)"
    using assms by simp_all
  then have e: "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s"
    "base_length_'' t = base_length_'' s" "base_dist_'' t = base_dist_'' s" "descs_'' t = descs_'' s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s"
    "dst_cap_'' t = dst_cap_'' s"
    "(\<lambda>p. IS_VALID(8 word) t p) = (\<lambda>p. IS_VALID(8 word) s p)"
    "(\<lambda>p. IS_VALID(16 word) t p) = (\<lambda>p. IS_VALID(16 word) s p)"
    and tr: "(ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' t.[i]) :: ct_data_C[991]) = (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' s.[i]))"
    by (simp_all add: tl_erase_def)
  show "length_code_'' t = length_code_'' s" "dist_code_'' t = dist_code_'' s"
    "base_length_'' t = base_length_'' s" "base_dist_'' t = base_dist_'' s" "descs_'' t = descs_'' s"
    "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s"
    "dst_cap_'' t = dst_cap_'' s"
    using e by simp_all
  show "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p" "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    using e(11,12) by (simp_all add: fun_eq_iff)
  fix i :: nat
  assume i: "i < 991"
  have q: "Freq_update (\<lambda>_. 0) (trees_'' t.[i]) = Freq_update (\<lambda>_. 0) (trees_'' s.[i])"
    using arg_cong[OF tr, of "\<lambda>A. A.[i]"] i by simp
  show "Len (trees_'' t.[i]) = Len (trees_'' s.[i])"
    using arg_cong[OF q, of Len] by simp
qed

lemma length_filter_snoc: "length (filter P (xs @ [x])) = length (filter P xs) + (if P x then 1 else 0)"
  by simp

lemma etabs_tl:
  assumes "tl_erase t = tl_erase s"
  shows "etabs_ok t \<longleftrightarrow> etabs_ok s"
proof (rule etabs_ok_cong)
  show "heap_w32 t = heap_w32 s"
    using arg_cong[OF assms, of heap_w32] by (simp add: tl_erase_def)
  show "IS_VALID(32 word) t = IS_VALID(32 word) s"
    using arg_cong[OF assms, of "\<lambda>y. IS_VALID(32 word) y"] by (simp add: tl_erase_def)
qed

theorem tally_post:
  fixes s t :: lifted_globals and b :: byte and dw :: "16 word" and m :: bool
  assumes bs: "blk_st s" and n: "unat (last_lit_'' s) < 32767"
    and te: "tl_erase t = tl_erase s"
    and ll: "unat (last_lit_'' t) = unat (last_lit_'' s) + 1"
    and h8: "heap_w8 t = (heap_w8 s)(inbuf_'' s +\<^sub>p int (unat (last_lit_'' s)) := b)"
    and h16: "heap_w16 t = (if m then (heap_w16 s)(d_buf_'' s +\<^sub>p int (unat (last_dist_'' s)) := dw) else heap_w16 s)"
    and ld: "unat (last_dist_'' t) = unat (last_dist_'' s) + (if m then 1 else 0)"
    and dw: "m \<longrightarrow> unat dw < 32768"
    and fl: "flag_buf_'' t = (if (unat (last_lit_'' s) + 1) mod 8 = 0
          then Arrays.update (flag_buf_'' s) (unat (last_lit_'' s) div 8) (if m then flags_'' s OR flag_bit_'' s else flags_'' s)
          else flag_buf_'' s)"
      "unat (last_flags_'' t) = (unat (last_lit_'' s) + 1) div 8"
      "flags_'' t = (if (unat (last_lit_'' s) + 1) mod 8 = 0 then 0 else if m then flags_'' s OR flag_bit_'' s else flags_'' s)"
      "unat (flag_bit_'' t) = 2 ^ ((unat (last_lit_'' s) + 1) mod 8)"
    and fqL: "\<forall>i < 286. unat (Freq (trees_'' t.[i])) = unat (Freq (trees_'' s.[i])) +
        (if tk_lsym (if m then Copy (unat b + 3) (unat dw + 1) else Lit b) = i then 1 else 0)"
    and fqD: "\<forall>i < 30. unat (Freq (trees_'' t.[573 + i])) = unat (Freq (trees_'' s.[573 + i])) +
        (if tk_dsym (if m then Copy (unat b + 3) (unat dw + 1) else Lit b) = Some i then 1 else 0)"
    and fqB: "\<forall>i < 19. Freq (trees_'' t.[952 + i]) = Freq (trees_'' s.[952 + i])"
    and fqO: "\<forall>i < 991. \<not> (i < 286 \<or> (573 \<le> i \<and> i < 603)) \<longrightarrow> Freq (trees_'' t.[i]) = Freq (trees_'' s.[i])"
  shows "blk_st t \<and> cur_toks t = cur_toks s @ [if m then Copy (unat b + 3) (unat dw + 1) else Lit b]"
proof -
  define n where "n = unat (last_lit_'' s)"
  define tk where "tk = (if m then Copy (unat b + 3) (unat dw + 1) else Lit b)"
  have tb: "tables_ok s" and st: "static_ok s" and ds: "descs_ok s" and bm: "buf_mem s"
    and lf: "unat (last_flags_'' s) = n div 8" and fb: "unat (flag_bit_'' s) = 2 ^ (n mod 8)"
    and f3: "\<forall>j. n mod 8 \<le> j \<longrightarrow> \<not> bit (flags_'' s) j"
    and ldm: "unat (last_dist_'' s) = mc (fl_st s) n" and tm: "tok_mem (fl_st s)" and fq: "freq_ok s"
    and et: "etabs_ok s"
    using bs unfolding blk_st_def n_def by simp_all
  note sel = tl_sel[OF te]
  have ett: "etabs_ok t"
    using et etabs_tl[OF te] by simp
  have n32: "n < 32767"
    using n unfolding n_def .
  have tbt: "tables_ok t"
    using tb unfolding tables_ok_def sel(1-4) .
  have stt: "static_ok t"
    using st sel(13) fqO unfolding static_ok_def by simp
  have dst: "descs_ok t"
    using ds unfolding descs_ok_def sel(5) .
  have bmt: "buf_mem t"
    using bm unfolding buf_mem_def sel(6-11) sel(12) .
  \<comment> \<open>flag bits of the current block\<close>
  define F' where "F' = (if m then flags_'' s OR flag_bit_'' s else flags_'' s)"
  have lft: "unat (last_flags_'' t) = (n + 1) div 8"
    using fl(2) unfolding n_def .
  have vt: "flag_buf_'' (fl_st t) = (if (n + 1) mod 8 = 0 then Arrays.update (Arrays.update (flag_buf_'' s) (n div 8) F') (n div 8 + 1) 0
      else Arrays.update (flag_buf_'' s) (n div 8) F')"
  proof (cases "(n + 1) mod 8 = 0")
    case True
    have "(n + 1) div 8 = n div 8 + 1"
      using True by (rule mod8_step(1))
    then show ?thesis
      using True fl lft unfolding fl_st_def n_def[symmetric] F'_def by simp
  next
    case False
    have "(n + 1) div 8 = n div 8"
      using False by (rule mod8_step(2))
    then show ?thesis
      using False fl lft unfolding fl_st_def n_def[symmetric] F'_def by simp
  qed
  have vs: "flag_buf_'' (fl_st s) = Arrays.update (flag_buf_'' s) (n div 8) (flags_'' s)"
    unfolding fl_st_def lf by simp
  have fbt: "fbit (fl_st t) k = (if k < n then fbit (fl_st s) k else m)" if "k \<le> n" for k
    unfolding fbit_def vt vs F'_def using flag_view[OF n32 fb f3 that, of "flag_buf_'' s" m] by simp
  have mct: "mc (fl_st t) k = mc (fl_st s) k" if "k \<le> n" for k
    unfolding mc_def using fbt that by (intro arg_cong[where f = length] filter_cong) auto
  have mcn: "mc (fl_st t) (Suc n) = mc (fl_st s) n + (if m then 1 else 0)"
    using mc_Suc[of "fl_st t" n] mct[of n] fbt[of n] by simp
  have mc_mono: "mc X a \<le> mc X (a + d)" for X a d
    by (induction d) (auto simp: mc_Suc)
  have mc_lt: "mc (fl_st s) k < mc (fl_st s) n" if "k < n" "fbit (fl_st s) k" for k
  proof -
    have "mc (fl_st s) (Suc k) \<le> mc (fl_st s) n"
      using mc_mono[of "fl_st s" "Suc k" "n - Suc k"] that(1) by simp
    then show ?thesis
      using mc_Suc[of "fl_st s" k] that(2) by simp
  qed
  have mc_le: "mc X k \<le> k" for X k
    unfolding mc_def using length_filter_le[of _ "[0..<k]"] by simp
  have fs: "inbuf_'' (fl_st t) = inbuf_'' s" "d_buf_'' (fl_st t) = d_buf_'' s" "heap_w8 (fl_st t) = heap_w8 t"
    "heap_w16 (fl_st t) = heap_w16 t" "inbuf_'' (fl_st s) = inbuf_'' s" "d_buf_'' (fl_st s) = d_buf_'' s"
    "heap_w8 (fl_st s) = heap_w8 s" "heap_w16 (fl_st s) = heap_w16 s"
    "last_lit_'' (fl_st t) = last_lit_'' t" "last_lit_'' (fl_st s) = last_lit_'' s"
    using sel(6,7) by (simp_all add: fl_st_def)
  have tm_s: "\<forall>k < n. fbit (fl_st s) k \<longrightarrow> unat (heap_w16 s (d_buf_'' s +\<^sub>p int (mc (fl_st s) k))) < 32768"
    using tm unfolding tok_mem_def fs n_def by simp
  have tkk: "tok (fl_st t) k = tok (fl_st s) k" if k: "k < n" for k
  proof -
    have ne8: "inbuf_'' s +\<^sub>p int k \<noteq> inbuf_'' s +\<^sub>p int n"
      using ptr_add_inj8[of "inbuf_'' s" k n] k n32 by auto
    have h8k: "heap_w8 t (inbuf_'' s +\<^sub>p int k) = heap_w8 s (inbuf_'' s +\<^sub>p int k)"
      using h8 ne8 unfolding n_def by simp
    have h16k: "heap_w16 t (d_buf_'' s +\<^sub>p int (mc (fl_st s) k)) = heap_w16 s (d_buf_'' s +\<^sub>p int (mc (fl_st s) k))"
      if f: "fbit (fl_st s) k"
    proof -
      have lt: "mc (fl_st s) k < unat (last_dist_'' s)"
        using mc_lt[OF k f] ldm by simp
      have "mc (fl_st s) n \<le> n"
        by (rule mc_le)
      then have "d_buf_'' s +\<^sub>p int (mc (fl_st s) k) \<noteq> d_buf_'' s +\<^sub>p int (unat (last_dist_'' s))"
        using ptr_add_inj16[of "d_buf_'' s" "mc (fl_st s) k" "unat (last_dist_'' s)"] lt ldm n32 by auto
      then show ?thesis
        using h16 by simp
    qed
    have fk: "fbit (fl_st t) k = fbit (fl_st s) k" and mk: "mc (fl_st t) k = mc (fl_st s) k"
      using fbt[of k] mct[of k] k by simp_all
    show ?thesis
      unfolding tok_def fs fk mk using k h8k h16k by simp
  qed
  have tkn: "tok (fl_st t) n = tk"
  proof -
    have "heap_w8 t (inbuf_'' s +\<^sub>p int n) = b"
      using h8 unfolding n_def by simp
    moreover have "m \<Longrightarrow> heap_w16 t (d_buf_'' s +\<^sub>p int (mc (fl_st s) n)) = dw"
      using h16 ldm by simp
    moreover have fk: "fbit (fl_st t) n = m" and mk: "mc (fl_st t) n = mc (fl_st s) n"
      using fbt[of n] mct[of n] by simp_all
    ultimately show ?thesis
      unfolding tok_def tk_def fs fk mk by simp
  qed
  have nt: "unat (last_lit_'' t) = Suc n"
    using ll unfolding n_def by simp
  have ct: "cur_toks t = cur_toks s @ [tk]"
    unfolding cur_toks_def buf_toks_def nt n_def[symmetric] using tkk tkn by simp
  have tmt: "tok_mem (fl_st t)"
  proof -
    have "\<forall>k < Suc n. IS_VALID(8 word) (fl_st t) (inbuf_'' (fl_st t) +\<^sub>p int k) \<and>
        \<not> in_buf (outbuf_'' (fl_st t)) 32768 (inbuf_'' (fl_st t) +\<^sub>p int k) \<and>
        \<not> in_buf (dst_'' (fl_st t)) (unat (dst_cap_'' (fl_st t))) (inbuf_'' (fl_st t) +\<^sub>p int k)"
      using bmt n32 unfolding buf_mem_def by (simp add: fl_st_def)
    moreover have "\<forall>k < Suc n. fbit (fl_st t) k \<longrightarrow> IS_VALID(16 word) (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k)) \<and>
        unat (heap_w16 (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k))) < 32768"
    proof (intro allI impI)
      fix k
      assume k: "k < Suc n" and f: "fbit (fl_st t) k"
      have v: "IS_VALID(16 word) (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k))"
        using bmt mc_le[of "fl_st t" k] k n32 unfolding buf_mem_def by (simp add: fl_st_def)
      have "unat (heap_w16 t (d_buf_'' s +\<^sub>p int (mc (fl_st t) k))) < 32768"
      proof (cases "k < n")
        case True
        have fs': "fbit (fl_st s) k"
          using f fbt[of k] True by simp
        have "mc (fl_st t) k = mc (fl_st s) k"
          using mct[of k] True by simp
        moreover have "tok (fl_st t) k = tok (fl_st s) k"
          by (rule tkk[OF True])
        then have "heap_w16 t (d_buf_'' s +\<^sub>p int (mc (fl_st s) k)) = heap_w16 s (d_buf_'' s +\<^sub>p int (mc (fl_st s) k))"
          unfolding tok_def fs using fbt[of k] mct[of k] True fs' by simp
        ultimately show ?thesis
          using tm_s True fs' by simp
      next
        case False
        then have kn: "k = n"
          using k by simp
        have mm: m
          using f fbt[of n] kn by simp
        show ?thesis
          using h16 mm dw mct[of n] ldm kn by simp
      qed
      then show "IS_VALID(16 word) (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k)) \<and>
        unat (heap_w16 (fl_st t) (d_buf_'' (fl_st t) +\<^sub>p int (mc (fl_st t) k))) < 32768"
        using v fs by simp
    qed
    ultimately show ?thesis
      unfolding tok_mem_def fs nt using n32 by simp
  qed
  have fqt: "freq_ok t"
    using fq fqL fqD fqB unfolding freq_ok_def ct length_filter_snoc tk_def[symmetric]
    by (timed 30 \<open>auto\<close>)
  have f3t: "\<forall>j. (n + 1) mod 8 \<le> j \<longrightarrow> \<not> bit (flags_'' t) j"
  proof (cases "(n + 1) mod 8 = 0")
    case True
    then show ?thesis
      using fl(3) unfolding n_def by simp
  next
    case False
    have nm: "(n + 1) mod 8 = n mod 8 + 1"
      using False by (rule mod8_step(3))
    have "j < n mod 8 + 1" if b: "bit F' j" for j
    proof (rule ccontr)
      assume c: "\<not> j < n mod 8 + 1"
      then have "\<not> bit (flags_'' s) j" "\<not> bit (flag_bit_'' s) j"
        using f3 bit_pow2_8[OF fb] by simp_all
      then show False
        using b unfolding F'_def by (simp add: bit_simps split: if_splits)
    qed
    then show ?thesis
      using fl(3) False nm unfolding n_def[symmetric] F'_def by fastforce
  qed
  have olt: "opt_len_'' t = 0" "static_len_'' t = 0"
    using bs arg_cong[OF te, of opt_len_''] arg_cong[OF te, of static_len_'']
    unfolding blk_st_def tl_erase_def by simp_all
  have "blk_st t"
    unfolding blk_st_def using tbt stt dst bmt nt n32 lft fl(4) f3t mcn ld ldm tmt fqt ett olt
    unfolding n_def[symmetric] by simp
  then show ?thesis
    using ct unfolding tk_def by simp
qed

definition tl_A :: "int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "tl_A lc = (do { guard (\<lambda>s::lifted_globals. lc < (991::int)); guard (\<lambda>s::lifted_globals. 0 \<le> lc); guard (\<lambda>s::lifted_globals. uint (Freq (trees_'' s.[nat lc])) < INT_MAX); modify (trees_''_update (fupdate (nat lc) (Freq_update (\<lambda>a::16 word. a + 1)))) })"

definition tl_B :: "int \<Rightarrow> int \<Rightarrow> (unit, lifted_globals) res_monad" where
  "tl_B dist lc = (do { guard (\<lambda>s::lifted_globals. - INT_MAX - 1 < dist); guard (\<lambda>s::lifted_globals. dist \<le> INT_MAX + 1); guard (\<lambda>s::lifted_globals. uint (length_code_'' s.[nat lc]) < (734::int)); guard (\<lambda>s::lifted_globals. - INT_MAX - 1 \<le> uint (length_code_'' s.[nat lc])); guard (\<lambda>s::lifted_globals. lc < (256::int)); guard (\<lambda>s::lifted_globals. 0 \<le> lc); guard (\<lambda>s::lifted_globals. uint (Freq (trees_'' s.[unat ((0x101::32 signed word) + UCAST(8 \<rightarrow> 32 signed) (length_code_'' s.[nat lc]))])) < INT_MAX); dist::int \<leftarrow> return (dist - 1); modify (\<lambda>s::lifted_globals. trees_''_update (fupdate (unat ((0x101::32 signed word) + UCAST(8 \<rightarrow> 32 signed) (length_code_'' s.[nat lc]))) (Freq_update (\<lambda>a::16 word. a + 1))) s); condition (\<lambda>s::lifted_globals. dist < (256::int)) (guard (\<lambda>_. 0 \<le> dist)) (do { guard (\<lambda>_. sint ((word_of_int dist :: 32 signed word) >> (7::nat)) < (256::int)); guard (\<lambda>_. 0 \<le> (256::int) + sint ((word_of_int dist :: 32 signed word) >> (7::nat))) }); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. dist < (256::int)) (do { guard (\<lambda>_. 0 \<le> dist); gets (\<lambda>s::lifted_globals. uint (dist_code_'' s.[nat dist])) }) (do { x::unit \<leftarrow> guard (\<lambda>_. sint ((word_of_int dist :: 32 signed word) >> (7::nat)) < (256::int)); guard (\<lambda>_. 0 \<le> (256::int) + sint ((word_of_int dist :: 32 signed word) >> (7::nat))); gets (\<lambda>s::lifted_globals. uint (dist_code_'' s.[unat ((0x100::32 signed word) + (word_of_int dist >> (7::nat)))])) }); guard (\<lambda>s::lifted_globals. ret < (418::int)); guard (\<lambda>s::lifted_globals. 0 \<le> (573::int) + ret); guard (\<lambda>s::lifted_globals. uint (Freq (trees_'' s.[unat ((0x23D::32 signed word) + word_of_int ret)])) < INT_MAX); modify (trees_''_update (fupdate (unat ((0x23D::32 signed word) + word_of_int ret)) (Freq_update (\<lambda>a::16 word. a + 1)))); guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (d_buf_'' s +\<^sub>p uint (last_dist_'' s))); modify (\<lambda>s::lifted_globals. heap_w16_update (\<lambda>a::16 word ptr \<Rightarrow> 16 word. a(d_buf_'' s +\<^sub>p uint (last_dist_'' s) := SCAST(32 signed \<rightarrow> 16) (word_of_int dist))) s); modify (last_dist_''_update (\<lambda>a::32 word. a + 1)); modify (\<lambda>s::lifted_globals. flags_''_update (\<lambda>a::8 word. SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) a || UCAST(8 \<rightarrow> 32 signed) (flag_bit_'' s))) s) })"

definition tl_F :: "(unit, lifted_globals) res_monad" where
  "tl_F = do { guard (\<lambda>s::lifted_globals. unat (flag_bit_'' s) < (1073741824::nat)); modify (flag_bit_''_update (\<lambda>a::8 word. a * (2::8 word))); condition (\<lambda>s::lifted_globals. last_lit_'' s && (7::32 word) = 0) (do { guard (\<lambda>s::lifted_globals. last_flags_'' s < (0x1000::32 word)); modify (\<lambda>s::lifted_globals. flag_buf_''_update (\<lambda>a::8 word[4096]. Arrays.update a (unat (last_flags_'' s)) (flags_'' s)) s); modify (last_flags_''_update (\<lambda>a::32 word. a + 1)); modify (flags_''_update (\<lambda>old::8 word. 0)); modify (flag_bit_''_update (\<lambda>old::8 word. 1)) }) skip }"

definition tl_G :: "(int, lifted_globals) res_monad" where
  "tl_G = finally (do {
     condition (\<lambda>s. 2 <s level_'' s \<and> last_lit_'' s && 0xFFF = 0)
       (do {
          out_length \<leftarrow> gets (\<lambda>s. ulg_of_u32 (last_lit_'' s) * 8);
          in_length \<leftarrow> gets (\<lambda>s. ulg_of_u32 (strstart_'' s) - SCAST(addr_bitsize signed \<rightarrow> addr_bitsize) (block_start_'' s));
          (dcode, out_length) \<leftarrow> liftE (whileLoop (\<lambda>(dcode, out_length) s. dcode < 30)
            (\<lambda>(dcode, out_length). do {
                x \<leftarrow> guard (\<lambda>s. nat dcode < 30);
                x \<leftarrow> guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1''])));
                x \<leftarrow> guard (\<lambda>s. 0 \<le> long_max_p6 + sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1'']))));
                x \<leftarrow> guard (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1'']))) \<le> long_max_m5);
                x \<leftarrow> guard (\<lambda>s. 0 \<le> dcode);
                guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
                out_length \<leftarrow> gets (\<lambda>s. out_length + UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' s.[unat ((0x23D :: 32 signed word) + word_of_int dcode)])) * (5 + ulg_of_intw (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1''])))));
                return (dcode + 1, out_length)
              }) (0, out_length));
          ret \<leftarrow> gets (\<lambda>s. last_dist_'' s < last_lit_'' s div 2);
          ret \<leftarrow> return (ret \<and> out_length >> 3 < in_length div 2);
          when ret (throw 1)
        })
       skip;
     ret \<leftarrow> gets (\<lambda>s. last_lit_'' s = 0x7FFF \<or> last_dist_'' s = 0x8000);
     throw (if ret then 1 else 0)
   })"

lemma tl_loop:
  fixes s :: lifted_globals and ol :: ulg
  assumes et: "etabs_ok s"
  shows "(whileLoop (\<lambda>(dcode, out_length) s. dcode < 30)
            (\<lambda>(dcode, out_length). do {
                x \<leftarrow> guard (\<lambda>s. nat dcode < 30);
                x \<leftarrow> guard (\<lambda>s. IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1''])));
                x \<leftarrow> guard (\<lambda>s. 0 \<le> long_max_p6 + sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1'']))));
                x \<leftarrow> guard (\<lambda>s. sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1'']))) \<le> long_max_m5);
                x \<leftarrow> guard (\<lambda>s. 0 \<le> dcode);
                guard (\<lambda>s. \<forall>a\<in>set (array_addrs EDP 30). IS_VALID(32 word) s (PTR_COERCE(32 signed word \<rightarrow> 32 word) a));
                out_length \<leftarrow> gets (\<lambda>s. out_length + UCAST(16 \<rightarrow> addr_bitsize) (Freq (trees_'' s.[unat ((0x23D :: 32 signed word) + word_of_int dcode)])) * (5 + ulg_of_intw (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat dcode) CHR ''1''])))));
                return (dcode + 1, out_length)
              }) (0, ol) :: (int \<times> ulg, lifted_globals) res_monad) \<bullet> s
    \<lbrace>\<lambda>r t. t = s \<and> (\<exists>v. r = Result v)\<rbrace>"
proof -
  define I where "I = (\<lambda>(d :: int, ow :: ulg) (t :: lifted_globals). t = s \<and> 0 \<le> d \<and> d \<le> 30)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((d :: int, ow :: ulg), t :: lifted_globals). nat (30 - d))"])
    subgoal by simp
    subgoal unfolding I_def by simp
    subgoal premises p for v t
      using p unfolding I_def by (cases v) simp
    subgoal premises p for v t
    proof -
      obtain d ow where v: "v = (d, ow)"
        by (cases v)
      have q: "t = s" "0 \<le> d" "d < 30"
        using p unfolding v I_def by simp_all
      have c: "nat d < 30"
        using q by simp
      have x: "IS_VALID(32 word) s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat d) CHR ''1'']))"
          "sint (heap_w32 s (PTR(32 word) &(extra_dbits_'\<rightarrow>[replicate (nat d) CHR ''1'']))) = int (dist_extra ! nat d)"
          "dist_extra ! nat d \<le> 13"
        using xd(1)[OF et c] xd_sint[OF et c] dist_extra_le13[OF c] by simp_all
      show ?thesis
        unfolding v prod.case q(1)
        apply runs_to_vcg
        using q x xd_ball[OF et] unfolding I_def by simp_all
    qed
    done
qed

lemma and_fff:
  fixes w :: "32 word"
  assumes "w && 0xFFF = 0" "w \<noteq> 0"
  shows "4096 \<le> unat w"
proof -
  have m: "(0xFFF :: 32 word) = mask 12"
    by (simp add: mask_def)
  have "unat w mod 4096 = 0"
    using unat_and_mask_mod'[of w 12] assms(1) unfolding m by simp
  moreover have "unat w \<noteq> 0"
    using assms(2) by (simp add: unat_eq_zero)
  ultimately show ?thesis
    by (cases "unat w < 4096") auto
qed

lemma tl_G_correct:
  fixes s :: lifted_globals
  assumes et: "etabs_ok s"
  shows "tl_G \<bullet> s \<lbrace>\<lambda>r t. t = s \<and> (r = Result 0 \<or> r = Result 1) \<and>
    ((last_lit_'' s = 0x7FFF \<or> last_dist_'' s = 0x8000) \<longrightarrow> r = Result 1) \<and>
    (r = Result 1 \<longrightarrow> unat (last_lit_'' s) = 0 \<or> 4096 \<le> unat (last_lit_'' s) \<or> last_dist_'' s = 0x8000)\<rbrace>"
  using and_fff[of "last_lit_'' s"] unat_eq_zero[of "last_lit_'' s"]
  unfolding tl_G_def
  apply runs_to_vcg
  apply (rule runs_to_weaken[OF tl_loop[OF et]])
  apply clarsimp
  apply runs_to_vcg
  apply (auto)?
  done

lemma ct_tally'_split: "ct_tally' dist lc = do {
  guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (last_lit_'' s)));
  modify (\<lambda>s::lifted_globals. heap_w8_update (\<lambda>a::8 word ptr \<Rightarrow> 8 word. a(inbuf_'' s +\<^sub>p uint (last_lit_'' s) := SCAST(32 signed \<rightarrow> 8) (word_of_int lc))) s);
  modify (last_lit_''_update (\<lambda>a::32 word. a + 1));
  condition (\<lambda>s::lifted_globals. dist = 0) (tl_A lc) (tl_B dist lc);
  tl_F;
  tl_G
}"
  unfolding ct_tally'_def ct_norm tl_A_def tl_B_def tl_F_def tl_G_def by (simp add: bind_assoc)

definition st_A :: "int \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "st_A lc u = trees_''_update (fupdate (nat lc) (Freq_update (\<lambda>a. a + 1))) u"

lemma uint16_small: "uint (w :: 16 word) < INT_MAX"
  using uint_lt2p[of w] by (simp add: INT_MAX_def)

lemma uint8_small: "uint (w :: 8 word) < 256"
  using uint_lt2p[of w] by simp

lemma tl_A_correct:
  fixes u :: lifted_globals
  assumes "0 \<le> lc" "lc < 256"
  shows "tl_A lc \<bullet> u \<lbrace>\<lambda>r t. r = Result () \<and> t = st_A lc u\<rbrace>"
  unfolding tl_A_def st_A_def
  apply runs_to_vcg
  using assms uint16_small by simp_all

lemma or8: "SCAST(32 signed \<rightarrow> 8) (UCAST(8 \<rightarrow> 32 signed) a || UCAST(8 \<rightarrow> 32 signed) b) = a OR b"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma unat_ucast_8_32s: "unat (UCAST(8 \<rightarrow> 32 signed) x) = unat x"
  by (simp add: unat_ucast_up_simp)

lemma unat_add_32s:
  fixes a b :: "32 signed word"
  assumes "unat a + unat b < 2 ^ 32"
  shows "unat (a + b) = unat a + unat b"
  using assms by (simp add: unat_add_lem[symmetric])

lemma lcode_idx:
  assumes tb: "tables_ok u" and lc: "0 \<le> lc" "lc < 256"
  shows "unat ((0x101::32 signed word) + UCAST(8 \<rightarrow> 32 signed) (length_code_'' u.[nat lc])) = 257 + len_code (nat lc + 3)"
    "uint (length_code_'' u.[nat lc]) < 29"
proof -
  have a: "\<forall>l. 3 \<le> l \<longrightarrow> l \<le> 258 \<longrightarrow> unat (length_code_'' u.[l - 3]) = len_code l"
    using tb unfolding tables_ok_def by blast
  have e: "unat (length_code_'' u.[nat lc]) = len_code (nat lc + 3)"
    using a[rule_format, of "nat lc + 3"] lc by simp
  have v: "valid_token (Copy (nat lc + 3) 1)"
    using lc by (simp add: valid_token_def)
  have l29: "len_code (nat lc + 3) < 29"
    by (rule len_code_lt[OF v])
  show "uint (length_code_'' u.[nat lc]) < 29"
    using e l29 by (simp add: uint_nat)
  show "unat ((0x101::32 signed word) + UCAST(8 \<rightarrow> 32 signed) (length_code_'' u.[nat lc])) = 257 + len_code (nat lc + 3)"
    by (subst unat_add_32s) (use e l29 in \<open>simp_all add: unat_ucast_8_32s\<close>)
qed

lemma shr7:
  fixes x :: int
  assumes "0 \<le> x" "x < 32768"
  shows "unat ((word_of_int x :: 32 signed word) >> 7) = nat x div 128"
    "sint ((word_of_int x :: 32 signed word) >> 7) = x div 128"
proof -
  have u: "unat (word_of_int x :: 32 signed word) = nat x"
    using assms by (simp add: unat_of_int)
  show un: "unat ((word_of_int x :: 32 signed word) >> 7) = nat x div 128"
    using u by (simp add: shiftr_div_2n')
  have "\<not> msb ((word_of_int x :: 32 signed word) >> 7)"
    by (simp add: msb_word_iff_bit bit_simps)
  then have "sint ((word_of_int x :: 32 signed word) >> 7) = uint ((word_of_int x :: 32 signed word) >> 7)"
    by (rule sint_eq_uint)
  also have "\<dots> = int (nat x div 128)"
    using un by (simp add: uint_nat)
  finally show "sint ((word_of_int x :: 32 signed word) >> 7) = x div 128"
    using assms by (simp add: zdiv_int)
qed

lemma dcode_val:
  assumes tb: "tables_ok u" and d: "1 \<le> dist" "dist \<le> 32768"
  shows "dist - 1 < 256 \<Longrightarrow> uint (dist_code_'' u.[nat (dist - 1)]) = int (dist_code (nat dist))"
    "\<not> dist - 1 < 256 \<Longrightarrow> uint (dist_code_'' u.[unat ((0x100::32 signed word) + ((word_of_int (dist - 1) :: 32 signed word) >> 7))]) =
       int (dist_code (nat dist))"
proof -
  have a: "\<forall>d. 1 \<le> d \<longrightarrow> d \<le> 32768 \<longrightarrow>
       unat (if d - 1 < 256 then dist_code_'' u.[d - 1] else dist_code_'' u.[256 + (d - 1) div 128]) = dist_code d"
    using tb unfolding tables_ok_def by blast
  have t: "unat (if nat dist - 1 < 256 then dist_code_'' u.[nat dist - 1] else dist_code_'' u.[256 + (nat dist - 1) div 128]) = dist_code (nat dist)"
    using a[rule_format, of "nat dist"] d by simp
  have nd: "nat (dist - 1) = nat dist - 1"
    using d by simp
  show "dist - 1 < 256 \<Longrightarrow> uint (dist_code_'' u.[nat (dist - 1)]) = int (dist_code (nat dist))"
  proof -
    assume a: "dist - 1 < 256"
    then have "nat dist - 1 < 256"
      by simp
    then show ?thesis
      using t unfolding nd by (simp add: uint_nat)
  qed
  show "\<not> dist - 1 < 256 \<Longrightarrow> uint (dist_code_'' u.[unat ((0x100::32 signed word) + ((word_of_int (dist - 1) :: 32 signed word) >> 7))]) =
       int (dist_code (nat dist))"
  proof -
    assume a: "\<not> dist - 1 < 256"
    have s: "unat ((word_of_int (dist - 1) :: 32 signed word) >> 7) = nat (dist - 1) div 128"
      using shr7(1)[of "dist - 1"] d by simp
    have "unat ((0x100::32 signed word) + ((word_of_int (dist - 1) :: 32 signed word) >> 7)) = 256 + (nat dist - 1) div 128"
      by (subst unat_add_32s) (use s nd d in simp_all)
    moreover have "\<not> nat dist - 1 < 256"
      using a by simp
    ultimately show ?thesis
      using t by (simp add: uint_nat)
  qed
qed

definition st_B :: "int \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "st_B dist lc u = flags_''_update (\<lambda>a. a OR flag_bit_'' u) (last_dist_''_update (\<lambda>a. a + 1)
     (heap_w16_update (\<lambda>h. h(d_buf_'' u +\<^sub>p uint (last_dist_'' u) := SCAST(32 signed \<rightarrow> 16) (word_of_int (dist - 1) :: 32 signed word)))
     (trees_''_update (fupdate (573 + dist_code (nat dist)) (Freq_update (\<lambda>a. a + 1)))
     (trees_''_update (fupdate (257 + len_code (nat lc + 3)) (Freq_update (\<lambda>a. a + 1))) u))))"

lemma dc_idx: "c < 30 \<Longrightarrow> unat ((0x23D::32 signed word) + word_of_nat c) = 573 + c"
  by (subst unat_add_32s) (simp_all add: unat_of_nat)

declare [[goals_limit = 60]]

lemma tl_B_correct:
  fixes u :: lifted_globals
  assumes tb: "tables_ok u" and lc: "0 \<le> lc" "lc < 256" and d: "1 \<le> dist" "dist \<le> 32768"
    and v: "IS_VALID(16 word) u (d_buf_'' u +\<^sub>p uint (last_dist_'' u))"
  shows "tl_B dist lc \<bullet> u \<lbrace>\<lambda>r t. r = Result () \<and> t = st_B dist lc u\<rbrace>"
proof -
  note li = lcode_idx[OF tb lc]
  have dd: "Suc 0 \<le> nat dist \<and> nat dist \<le> 32768"
    using d by (auto simp: nat_le_iff le_nat_iff)
  have dc30: "dist_code (nat dist) < 30"
    using dist_code_lt[of 3 "nat dist"] dd by (simp add: valid_token_def)
  have dv: "dist < 257 \<Longrightarrow> uint (dist_code_'' u.[nat (dist - 1)]) = int (dist_code (nat dist))"
    "\<not> dist < 257 \<Longrightarrow> uint (dist_code_'' u.[unat ((0x100::32 signed word) + ((word_of_int (dist - 1) :: 32 signed word) >> 7))]) =
       int (dist_code (nat dist))"
    using dcode_val[OF tb d] by simp_all
  have s7': "sint ((word_of_int dist - 1 :: 32 signed word) >> 7) = (dist - 1) div 128"
    using shr7(2)[of "dist - 1"] d by simp
  have D1: "dist < 257 \<Longrightarrow> uint (dist_code_'' u.[nat (dist - 1)]) = int (dist_code (nat dist))"
    using dv(1) .
  have D2: "\<not> dist < 257 \<Longrightarrow> uint (dist_code_'' u.[unat (0x100 + ((word_of_int dist - 1 :: 32 signed word) >> 7))]) =
       int (dist_code (nat dist))"
    using dv(2) by simp
  have ix: "unat ((0x23D::32 signed word) + UCAST(8 \<rightarrow> 32 signed) x) = 573 + dist_code (nat dist)"
    if "uint x = int (dist_code (nat dist))" for x :: "8 word"
  proof -
    have "int (unat x) = int (dist_code (nat dist))"
      using that unfolding uint_nat .
    then have "unat x = dist_code (nat dist)"
      by (simp only: of_nat_eq_iff)
    then show ?thesis
      by (subst unat_add_32s) (use dc30 in \<open>simp_all add: unat_ucast_8_32s\<close>)
  qed
  have I1: "dist < 257 \<Longrightarrow> unat ((0x23D::32 signed word) + UCAST(8 \<rightarrow> 32 signed) (dist_code_'' u.[nat (dist - 1)])) = 573 + dist_code (nat dist)"
    using ix D1 by blast
  have I2: "\<not> dist < 257 \<Longrightarrow> unat ((0x23D::32 signed word) + UCAST(8 \<rightarrow> 32 signed)
      (dist_code_'' u.[unat (0x100 + ((word_of_int dist - 1 :: 32 signed word) >> 7))])) = 573 + dist_code (nat dist)"
    using ix D2 by blast
  show ?thesis
    unfolding tl_B_def
    apply runs_to_vcg
    subgoal using d by (simp add: INT_MAX_def)
    subgoal using d by (simp add: INT_MAX_def)
    subgoal using li(2) by simp
    subgoal using uint_ge_0[of "length_code_'' u.[nat lc]"] unfolding INT_MAX_def by linarith
    subgoal using lc by simp
    subgoal using lc by simp
    subgoal by (rule uint16_small)
    subgoal using d by simp
    subgoal using d by simp
    subgoal using D1 dc30 by simp
    subgoal by (rule uint16_small)
    subgoal by (rule v)
    subgoal using I1 li(1) by (simp add: st_B_def or8 comp_def)
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal using s7' d by simp
    subgoal using s7' d by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal by simp
    subgoal using s7' d by simp
    subgoal using s7' d by simp
    subgoal using D2 dc30 by simp
    subgoal by (rule uint16_small)
    subgoal by (rule v)
    subgoal using I2 li(1) by (simp add: st_B_def or8 comp_def)
    done
qed

definition st_F :: "lifted_globals \<Rightarrow> lifted_globals" where
  "st_F u = (if last_lit_'' u && 7 = 0
     then flag_bit_''_update (\<lambda>_. 1) (flags_''_update (\<lambda>_. 0) (last_flags_''_update (\<lambda>a. a + 1)
       (flag_buf_''_update (\<lambda>a. Arrays.update a (unat (last_flags_'' u)) (flags_'' u)) (flag_bit_''_update (\<lambda>a. a * 2) u))))
     else flag_bit_''_update (\<lambda>a. a * 2) u)"

lemma tl_F_correct:
  fixes u :: lifted_globals
  assumes "last_lit_'' u && 7 = 0 \<Longrightarrow> last_flags_'' u < 0x1000"
  shows "tl_F \<bullet> u \<lbrace>\<lambda>r t. r = Result () \<and> t = st_F u\<rbrace>"
  unfolding tl_F_def
  apply runs_to_vcg
  using assms unat_lt2p[of "flag_bit_'' u"] by (simp_all add: st_F_def)

lemma st_F_sel [simp]:
  "last_lit_'' (st_F u) = last_lit_'' u" "last_dist_'' (st_F u) = last_dist_'' u" "heap_w8 (st_F u) = heap_w8 u"
  "heap_w16 (st_F u) = heap_w16 u" "trees_'' (st_F u) = trees_'' u" "inbuf_'' (st_F u) = inbuf_'' u"
  "d_buf_'' (st_F u) = d_buf_'' u"
  by (simp_all add: st_F_def)

lemma tl_erase_upd [simp]:
  "tl_erase (heap_w8_update f1 y) = tl_erase y" "tl_erase (heap_w16_update f2 y) = tl_erase y"
  "tl_erase (last_lit_''_update f3 y) = tl_erase y" "tl_erase (last_dist_''_update f4 y) = tl_erase y"
  "tl_erase (last_flags_''_update f5 y) = tl_erase y" "tl_erase (flags_''_update f6 y) = tl_erase y"
  "tl_erase (flag_bit_''_update f7 y) = tl_erase y" "tl_erase (flag_buf_''_update f8 y) = tl_erase y"
  by (simp_all add: tl_erase_def)

lemma tl_erase_trees [simp]:
  "k < 991 \<Longrightarrow> tl_erase (trees_''_update (fupdate k (Freq_update f)) y) = tl_erase y"
proof -
  assume k: "k < 991"
  have "(ARRAY i. Freq_update (\<lambda>_. 0) ((fupdate k (Freq_update f) (trees_'' y)).[i]) :: ct_data_C[991]) =
      (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' y.[i]))"
  proof (rule cart_eq[THEN iffD2], intro allI impI)
    fix i :: nat
    assume i: "i < CARD(991)"
    show "(ARRAY i. Freq_update (\<lambda>_. 0) ((fupdate k (Freq_update f) (trees_'' y)).[i]) :: ct_data_C[991]).[i] =
      (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' y.[i]) :: ct_data_C[991]).[i]"
      using i k by (cases "i = k") (simp_all add: arr_fupdate_same arr_fupdate_other)
  qed
  then show ?thesis
    by (simp add: tl_erase_def)
qed

lemma tl_erase_trees2 [simp]:
  "k1 < 991 \<Longrightarrow> k2 < 991 \<Longrightarrow>
   tl_erase (trees_''_update (fupdate k1 (Freq_update f1) \<circ> fupdate k2 (Freq_update f2)) y) = tl_erase y"
proof -
  assume k: "k1 < 991" "k2 < 991"
  have "(ARRAY i. Freq_update (\<lambda>_. 0) ((fupdate k1 (Freq_update f1) (fupdate k2 (Freq_update f2) (trees_'' y))).[i]) :: ct_data_C[991]) =
      (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' y.[i]))"
  proof (rule cart_eq[THEN iffD2], intro allI impI)
    fix i :: nat
    assume i: "i < CARD(991)"
    show "(ARRAY i. Freq_update (\<lambda>_. 0) ((fupdate k1 (Freq_update f1) (fupdate k2 (Freq_update f2) (trees_'' y))).[i]) :: ct_data_C[991]).[i] =
      (ARRAY i. Freq_update (\<lambda>_. 0) (trees_'' y.[i]) :: ct_data_C[991]).[i]"
      using i k by (cases "i = k1"; cases "i = k2") (simp_all add: arr_fupdate_same arr_fupdate_other)
  qed
  then show ?thesis
    by (simp add: tl_erase_def)
qed

lemma tl_erase_stF [simp]: "tl_erase (st_F u) = tl_erase u"
  by (simp add: st_F_def)

lemma st_F_flags:
  assumes "unat (last_lit_'' u) = Suc n" "n < 32767" "unat (last_flags_'' u) = n div 8"
    "unat (flag_bit_'' u) = 2 ^ (n mod 8)"
  shows "flag_buf_'' (st_F u) = (if (n + 1) mod 8 = 0 then Arrays.update (flag_buf_'' u) (n div 8) (flags_'' u) else flag_buf_'' u)"
    "unat (last_flags_'' (st_F u)) = (n + 1) div 8"
    "flags_'' (st_F u) = (if (n + 1) mod 8 = 0 then 0 else flags_'' u)"
    "unat (flag_bit_'' (st_F u)) = 2 ^ ((n + 1) mod 8)"
proof -
  have c: "(last_lit_'' u && 7 = 0) \<longleftrightarrow> (n + 1) mod 8 = 0"
  proof -
    have "unat (last_lit_'' u && 7) = (n + 1) mod 8"
      using unat_and7[of "last_lit_'' u"] assms(1) by simp
    then show ?thesis
      by (metis unat_eq_zero)
  qed
  show "flag_buf_'' (st_F u) = (if (n + 1) mod 8 = 0 then Arrays.update (flag_buf_'' u) (n div 8) (flags_'' u) else flag_buf_'' u)"
    "flags_'' (st_F u) = (if (n + 1) mod 8 = 0 then 0 else flags_'' u)"
    unfolding st_F_def c using assms(3) by simp_all
  show "unat (last_flags_'' (st_F u)) = (n + 1) div 8"
  proof (cases "(n + 1) mod 8 = 0")
    case True
    have "(n + 1) div 8 = n div 8 + 1"
      using True by (rule mod8_step(1))
    moreover have "unat (last_flags_'' u + 1) = unat (last_flags_'' u) + 1"
    proof -
      have "last_flags_'' u \<noteq> - 1"
        using assms(2,3) unat_minus_one_word[where 'a = 32] by auto
      then show ?thesis
        using unat_Suc2 by simp
    qed
    ultimately show ?thesis
      unfolding st_F_def c using True assms(3) by simp
  next
    case False
    have "(n + 1) div 8 = n div 8"
      using False by (rule mod8_step(2))
    then show ?thesis
      unfolding st_F_def c using False assms(3) by simp
  qed
  show "unat (flag_bit_'' (st_F u)) = 2 ^ ((n + 1) mod 8)"
  proof (cases "(n + 1) mod 8 = 0")
    case True
    then show ?thesis
      unfolding st_F_def c by simp
  next
    case False
    have nm: "(n + 1) mod 8 = n mod 8 + 1" "n mod 8 < 7"
      using False by (rule mod8_step(3,4))+
    have p64: "(2::nat) ^ (n mod 8) \<le> 2 ^ 6"
      using nm(2) by (intro power_increasing) simp_all
    have "unat (flag_bit_'' u) * unat (2 :: 8 word) < 2 ^ LENGTH(8)"
      using assms(4) p64 by simp
    then have "unat (flag_bit_'' u * 2) = unat (flag_bit_'' u) * unat (2 :: 8 word)"
      by (rule unat_mult_lem[THEN iffD1])
    then have "unat (flag_bit_'' u * 2) = unat (flag_bit_'' u) * 2"
      by simp
    then show ?thesis
      unfolding st_F_def c using False assms(4) nm by simp
  qed
qed

definition tok_of :: "int \<Rightarrow> int \<Rightarrow> token" where
  "tok_of dist lc = (if dist = 0 then Lit (word_of_int lc) else Copy (nat lc + 3) (nat dist))"

theorem ct_tally'_correct:
  fixes s :: lifted_globals
  assumes bs: "blk_st s" and n: "unat (last_lit_'' s) < 32767"
    and lc: "0 \<le> lc" "lc < 256" and dist: "dist = 0 \<or> (1 \<le> dist \<and> dist \<le> 32768)"
  shows "ct_tally' dist lc \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<or> r = Result 1) \<and> (unat (last_lit_'' t) = 32767 \<longrightarrow> r = Result 1) \<and>
    (r = Result 1 \<longrightarrow> 4096 \<le> unat (last_lit_'' t)) \<and> blk_st t \<and>
    cur_toks t = cur_toks s @ [tok_of dist lc] \<and> unat (last_lit_'' t) = unat (last_lit_'' s) + 1 \<and>
    tl_erase t = tl_erase s \<and>
    (\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' s +\<^sub>p int k) \<longrightarrow> heap_w8 t p = heap_w8 s p) \<and>
    (\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' s +\<^sub>p int k) \<longrightarrow> heap_w16 t p = heap_w16 s p)\<rbrace>"
proof -
  define n where "n = unat (last_lit_'' s)"
  define b where "b = (SCAST(32 signed \<rightarrow> 8) (word_of_int lc) :: 8 word)"
  define u0 where "u0 = last_lit_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(inbuf_'' s +\<^sub>p uint (last_lit_'' s) := b)) s)"
  have tb: "tables_ok s" and bm: "buf_mem s" and lf: "unat (last_flags_'' s) = n div 8"
    and fb: "unat (flag_bit_'' s) = 2 ^ (n mod 8)" and ldm: "unat (last_dist_'' s) = mc (fl_st s) n"
    and fq: "freq_ok s"
    using bs unfolding blk_st_def n_def by simp_all
  have n32: "n < 32767"
    using n unfolding n_def .
  have uln: "uint (last_lit_'' s) = int n"
    unfolding n_def by (rule uint_nat)
  have ll1: "unat (last_lit_'' s + 1) = Suc n"
  proof -
    have "last_lit_'' s \<noteq> - 1"
      using n32 unat_minus_one_word[where 'a = 32] unfolding n_def by auto
    then show ?thesis
      unfolding n_def by (rule unat_Suc2)
  qed
  have mcl: "mc (fl_st s) n \<le> n"
    unfolding mc_def using length_filter_le[of _ "[0..<n]"] by simp
  have uld: "uint (last_dist_'' s) = int (unat (last_dist_'' s))"
    by (rule uint_nat)
  have ld1: "unat (last_dist_'' s + 1) = unat (last_dist_'' s) + 1"
  proof -
    have ne: "last_dist_'' s \<noteq> - 1"
      using n32 mcl ldm unat_minus_one_word[where 'a = 32] by auto
    show ?thesis
      using unat_Suc2[OF ne] by simp
  qed
  have v8: "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p uint (last_lit_'' s))"
    using bm n32 unfolding buf_mem_def uln by simp
  have v16: "IS_VALID(16 word) s (d_buf_'' s +\<^sub>p uint (last_dist_'' s))"
    using bm n32 mcl ldm unfolding buf_mem_def uld by simp
  have bw: "b = word_of_int lc"
    unfolding b_def by (rule bit_word_eqI) (auto simp: bit_simps)
  have ub: "unat b = nat lc"
    unfolding bw using lc by (simp add: unat_of_int)
  have lenct: "length (cur_toks s) = n"
    unfolding cur_toks_def buf_toks_def n_def by simp
  have fbL: "\<forall>i < 286. unat (Freq (trees_'' s.[i])) \<le> n + 1"
  proof (intro allI impI)
    fix i :: nat
    assume "i < 286"
    then have "unat (Freq (trees_'' s.[i])) = length (filter (\<lambda>t. tk_lsym t = i) (cur_toks s)) + (if i = 256 then 1 else 0)"
      using fq unfolding freq_ok_def by blast
    then show "unat (Freq (trees_'' s.[i])) \<le> n + 1"
      using length_filter_le[of "\<lambda>t. tk_lsym t = i" "cur_toks s"] lenct by (cases "i = 256") simp_all
  qed
  have fbD: "\<forall>i < 30. unat (Freq (trees_'' s.[573 + i])) \<le> n"
  proof (intro allI impI)
    fix i :: nat
    assume "i < 30"
    then have "unat (Freq (trees_'' s.[573 + i])) = length (filter (\<lambda>t. tk_dsym t = Some i) (cur_toks s))"
      using fq unfolding freq_ok_def by blast
    then show "unat (Freq (trees_'' s.[573 + i])) \<le> n"
      using length_filter_le[of "\<lambda>t. tk_dsym t = Some i" "cur_toks s"] lenct by simp
  qed
  have inc: "unat (x + 1) = unat x + 1" if "unat x \<le> 32768" for x :: "16 word"
  proof -
    have ne: "x \<noteq> - 1"
      using that unat_minus_one_word[where 'a = 16] by auto
    show ?thesis
      using unat_Suc2[OF ne] by simp
  qed
  have u0sel: "unat (last_lit_'' u0) = Suc n" "last_flags_'' u0 = last_flags_'' s" "flag_bit_'' u0 = flag_bit_'' s"
    "flags_'' u0 = flags_'' s" "flag_buf_'' u0 = flag_buf_'' s" "trees_'' u0 = trees_'' s"
    "last_dist_'' u0 = last_dist_'' s" "d_buf_'' u0 = d_buf_'' s" "IS_VALID(16 word) u0 (d_buf_'' u0 +\<^sub>p uint (last_dist_'' u0))"
    "heap_w16 u0 = heap_w16 s" "heap_w8 u0 = (heap_w8 s)(inbuf_'' s +\<^sub>p int n := b)" "inbuf_'' u0 = inbuf_'' s"
    "tl_erase u0 = tl_erase s"
    unfolding u0_def using ll1 v16 uln by simp_all
  have tb0: "tables_ok u0"
  proof -
    have "tables_ok u0 = tables_ok s"
      unfolding tables_ok_def u0_def by simp
    then show ?thesis
      using tb by simp
  qed
  have fF: "last_lit_'' u && 7 = 0 \<Longrightarrow> last_flags_'' u < 0x1000" if "last_flags_'' u = last_flags_'' s" for u
  proof -
    have "unat (last_flags_'' s) < 4096"
      using lf n32 by simp
    then show "last_flags_'' u < 0x1000"
      using that by (simp add: word_less_nat_alt)
  qed
  have fl0: "unat (last_flags_'' (st_A lc u0)) = n div 8" "unat (flag_bit_'' (st_A lc u0)) = 2 ^ (n mod 8)"
    "unat (last_lit_'' (st_A lc u0)) = Suc n"
    using u0sel lf fb by (simp_all add: st_A_def)
  note FA = st_F_flags[OF fl0(3) n32 fl0(1,2)]
  have lcn: "nat lc < 256"
    using lc by simp
  define tA where "tA = st_F (st_A lc u0)"
  have A: "blk_st tA \<and> cur_toks tA = cur_toks s @ [if False then Copy (unat b + 3) (unat (0::16 word) + 1) else Lit b]"
  proof (rule tally_post[OF bs n, where m = False and b = b and dw = 0])
    show "tl_erase tA = tl_erase s"
      unfolding tA_def st_A_def using u0sel lcn by simp
    show "unat (last_lit_'' tA) = unat (last_lit_'' s) + 1"
      unfolding tA_def st_A_def using u0sel n_def by simp
    show "heap_w8 tA = (heap_w8 s)(inbuf_'' s +\<^sub>p int (unat (last_lit_'' s)) := b)"
      unfolding tA_def st_A_def using u0sel n_def by simp
    show "heap_w16 tA = (if False then (heap_w16 s)(d_buf_'' s +\<^sub>p int (unat (last_dist_'' s)) := 0) else heap_w16 s)"
      unfolding tA_def st_A_def using u0sel by simp
    show "unat (last_dist_'' tA) = unat (last_dist_'' s) + (if False then 1 else 0)"
      unfolding tA_def st_A_def using u0sel by simp
    show "False \<longrightarrow> unat (0::16 word) < 32768"
      by simp
    show "flag_buf_'' tA = (if (unat (last_lit_'' s) + 1) mod 8 = 0
          then Arrays.update (flag_buf_'' s) (unat (last_lit_'' s) div 8) (if False then flags_'' s OR flag_bit_'' s else flags_'' s)
          else flag_buf_'' s)"
      "unat (last_flags_'' tA) = (unat (last_lit_'' s) + 1) div 8"
      "flags_'' tA = (if (unat (last_lit_'' s) + 1) mod 8 = 0 then 0 else if False then flags_'' s OR flag_bit_'' s else flags_'' s)"
      "unat (flag_bit_'' tA) = 2 ^ ((unat (last_lit_'' s) + 1) mod 8)"
      unfolding tA_def FA n_def[symmetric] using u0sel by (simp_all add: st_A_def)
    show "\<forall>i < 286. unat (Freq (trees_'' tA.[i])) = unat (Freq (trees_'' s.[i])) +
        (if tk_lsym (if False then Copy (unat b + 3) (unat (0::16 word) + 1) else Lit b) = i then 1 else 0)"
    proof (intro allI impI)
      fix i :: nat
      assume i: "i < 286"
      have "unat (Freq (trees_'' s.[i])) \<le> 32768"
        using fbL i n32 by fastforce
      then show "unat (Freq (trees_'' tA.[i])) = unat (Freq (trees_'' s.[i])) +
        (if tk_lsym (if False then Copy (unat b + 3) (unat (0::16 word) + 1) else Lit b) = i then 1 else 0)"
        unfolding tA_def st_A_def using u0sel ub i lcn inc
        by (cases "i = nat lc") (simp_all add: arr_fupdate_same arr_fupdate_other)
    qed
    show "\<forall>i < 30. unat (Freq (trees_'' tA.[573 + i])) = unat (Freq (trees_'' s.[573 + i])) +
        (if tk_dsym (if False then Copy (unat b + 3) (unat (0::16 word) + 1) else Lit b) = Some i then 1 else 0)"
      unfolding tA_def st_A_def using u0sel lcn by (simp add: arr_fupdate_other)
    show "\<forall>i < 19. Freq (trees_'' tA.[952 + i]) = Freq (trees_'' s.[952 + i])"
      unfolding tA_def st_A_def using u0sel lcn by (simp add: arr_fupdate_other)
    show "\<forall>i < 991. \<not> (i < 286 \<or> (573 \<le> i \<and> i < 603)) \<longrightarrow> Freq (trees_'' tA.[i]) = Freq (trees_'' s.[i])"
      unfolding tA_def st_A_def using u0sel lcn by (auto simp: arr_fupdate_other)
  qed
  define dw where "dw = (SCAST(32 signed \<rightarrow> 16) (word_of_int (dist - 1) :: 32 signed word) :: 16 word)"
  define tB where "tB = st_F (st_B dist lc u0)"
  have B: "blk_st tB \<and> cur_toks tB = cur_toks s @ [if True then Copy (unat b + 3) (unat dw + 1) else Lit b]"
    if dd: "1 \<le> dist" "dist \<le> 32768"
  proof -
    have scw: "SCAST(32 signed \<rightarrow> 16) (word_of_int x :: 32 signed word) = (word_of_int x :: 16 word)" for x
      by (rule bit_word_eqI) (auto simp: bit_simps)
    have dwe: "dw = word_of_int (dist - 1)"
      unfolding dw_def by (rule scw)
    have u1: "unat (word_of_int (dist - 1) :: 16 word) = nat (dist - 1)"
      by (rule unat_of_int) (use dd in simp_all)
    have udw: "unat dw = nat dist - 1"
      unfolding dwe u1 using dd by simp
    have dc30: "dist_code (nat dist) < 30"
      using dist_code_lt[of 3 "nat dist"] dd by (simp add: valid_token_def nat_le_iff le_nat_iff)
    have lc29: "len_code (nat lc + 3) < 29"
      using len_code_lt[of "nat lc + 3" 1] lcn by (simp add: valid_token_def)
    have flB: "unat (last_flags_'' (st_B dist lc u0)) = n div 8" "unat (flag_bit_'' (st_B dist lc u0)) = 2 ^ (n mod 8)"
      "unat (last_lit_'' (st_B dist lc u0)) = Suc n"
      using u0sel lf fb by (simp_all add: st_B_def)
    note FB = st_F_flags[OF flB(3) n32 flB(1,2)]
    have tk: "tk_lsym (Copy (unat b + 3) (unat dw + 1)) = 257 + len_code (nat lc + 3)"
      "tk_dsym (Copy (unat b + 3) (unat dw + 1)) = Some (dist_code (nat dist))"
      using ub udw dd by simp_all
    show ?thesis
    proof (rule tally_post[OF bs n, where m = True and b = b and dw = dw])
      show "tl_erase tB = tl_erase s"
        unfolding tB_def st_B_def using u0sel dc30 lc29 by simp
      show "unat (last_lit_'' tB) = unat (last_lit_'' s) + 1"
        unfolding tB_def st_B_def using u0sel n_def by simp
      show "heap_w8 tB = (heap_w8 s)(inbuf_'' s +\<^sub>p int (unat (last_lit_'' s)) := b)"
        unfolding tB_def st_B_def using u0sel n_def by simp
      show "heap_w16 tB = (if True then (heap_w16 s)(d_buf_'' s +\<^sub>p int (unat (last_dist_'' s)) := dw) else heap_w16 s)"
        unfolding tB_def st_B_def dw_def using u0sel unfolding uld by simp
      show "unat (last_dist_'' tB) = unat (last_dist_'' s) + (if True then 1 else 0)"
        unfolding tB_def st_B_def using u0sel ld1 by simp
      show "True \<longrightarrow> unat dw < 32768"
        using udw dd by simp
      show "flag_buf_'' tB = (if (unat (last_lit_'' s) + 1) mod 8 = 0
          then Arrays.update (flag_buf_'' s) (unat (last_lit_'' s) div 8) (if True then flags_'' s OR flag_bit_'' s else flags_'' s)
          else flag_buf_'' s)"
        "unat (last_flags_'' tB) = (unat (last_lit_'' s) + 1) div 8"
        "flags_'' tB = (if (unat (last_lit_'' s) + 1) mod 8 = 0 then 0 else if True then flags_'' s OR flag_bit_'' s else flags_'' s)"
        "unat (flag_bit_'' tB) = 2 ^ ((unat (last_lit_'' s) + 1) mod 8)"
        unfolding tB_def FB n_def[symmetric] using u0sel by (simp_all add: st_B_def)
      show "\<forall>i < 286. unat (Freq (trees_'' tB.[i])) = unat (Freq (trees_'' s.[i])) +
          (if tk_lsym (if True then Copy (unat b + 3) (unat dw + 1) else Lit b) = i then 1 else 0)"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 286"
        have "unat (Freq (trees_'' s.[i])) \<le> 32768"
          using fbL i n32 by fastforce
        then show "unat (Freq (trees_'' tB.[i])) = unat (Freq (trees_'' s.[i])) +
          (if tk_lsym (if True then Copy (unat b + 3) (unat dw + 1) else Lit b) = i then 1 else 0)"
          unfolding tB_def st_B_def using u0sel i lc29 dc30 inc ub
          by (cases "i = 257 + len_code (nat lc + 3)") (simp_all add: arr_fupdate_same arr_fupdate_other)
      qed
      show "\<forall>i < 30. unat (Freq (trees_'' tB.[573 + i])) = unat (Freq (trees_'' s.[573 + i])) +
          (if tk_dsym (if True then Copy (unat b + 3) (unat dw + 1) else Lit b) = Some i then 1 else 0)"
      proof (intro allI impI)
        fix i :: nat
        assume i: "i < 30"
        have "unat (Freq (trees_'' s.[573 + i])) \<le> 32768"
          using fbD i n32 by fastforce
        then show "unat (Freq (trees_'' tB.[573 + i])) = unat (Freq (trees_'' s.[573 + i])) +
          (if tk_dsym (if True then Copy (unat b + 3) (unat dw + 1) else Lit b) = Some i then 1 else 0)"
          unfolding tB_def st_B_def using u0sel i lc29 dc30 inc udw dd
          by (cases "i = dist_code (nat dist)") (simp_all add: arr_fupdate_same arr_fupdate_other)
      qed
      show "\<forall>i < 19. Freq (trees_'' tB.[952 + i]) = Freq (trees_'' s.[952 + i])"
        unfolding tB_def st_B_def using u0sel lc29 dc30 by (simp add: arr_fupdate_other)
      show "\<forall>i < 991. \<not> (i < 286 \<or> (573 \<le> i \<and> i < 603)) \<longrightarrow> Freq (trees_'' tB.[i]) = Freq (trees_'' s.[i])"
        unfolding tB_def st_B_def using u0sel lc29 dc30 by (auto simp: arr_fupdate_other)
    qed
  qed
  have rl: "(last_lit_'' t = 0x7FFF) \<longleftrightarrow> unat (last_lit_'' t) = 32767" for t
  proof
    assume "last_lit_'' t = 0x7FFF"
    then show "unat (last_lit_'' t) = 32767"
      by simp
  next
    assume "unat (last_lit_'' t) = 32767"
    then have "unat (last_lit_'' t) = unat (0x7FFF :: 32 word)"
      by simp
    then show "last_lit_'' t = 0x7FFF"
      by (rule word_unat_eq_iff[THEN iffD2])
  qed
  have ldn: "last_dist_'' t \<noteq> 0x8000" if "unat (last_dist_'' t) \<le> n + 1" for t
  proof
    assume "last_dist_'' t = 0x8000"
    then have "unat (last_dist_'' t) = 32768"
      by simp
    then show False
      using that n32 by simp
  qed
  have hA8: "\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' s +\<^sub>p int k) \<longrightarrow> ((heap_w8 s)(inbuf_'' s +\<^sub>p int n := b)) p = heap_w8 s p"
    using n32 by auto
  have FA': "blk_st tA \<and> cur_toks tA = cur_toks s @ [tok_of dist lc] \<and> unat (last_lit_'' tA) = unat (last_lit_'' s) + 1 \<and>
      tl_erase tA = tl_erase s \<and>
      (\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' s +\<^sub>p int k) \<longrightarrow> heap_w8 tA p = heap_w8 s p) \<and>
      (\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' s +\<^sub>p int k) \<longrightarrow> heap_w16 tA p = heap_w16 s p) \<and>
      last_dist_'' tA \<noteq> 0x8000"
    if d0: "dist = 0"
  proof -
    have "unat (last_dist_'' tA) \<le> n + 1"
      unfolding tA_def st_A_def using u0sel ldm mcl by simp
    then show ?thesis
      using A ldn hA8 u0sel lcn d0 bw unfolding tA_def st_A_def tok_of_def n_def by simp
  qed
  have FB': "blk_st tB \<and> cur_toks tB = cur_toks s @ [tok_of dist lc] \<and> unat (last_lit_'' tB) = unat (last_lit_'' s) + 1 \<and>
      tl_erase tB = tl_erase s \<and>
      (\<forall>p. (\<forall>k < 32768. p \<noteq> inbuf_'' s +\<^sub>p int k) \<longrightarrow> heap_w8 tB p = heap_w8 s p) \<and>
      (\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' s +\<^sub>p int k) \<longrightarrow> heap_w16 tB p = heap_w16 s p) \<and>
      last_dist_'' tB \<noteq> 0x8000"
    if d1: "dist \<noteq> 0"
  proof -
    have dd: "1 \<le> dist" "dist \<le> 32768"
      using dist d1 by auto
    have u1: "unat (word_of_int (dist - 1) :: 16 word) = nat (dist - 1)"
      by (rule unat_of_int) (use dd in simp_all)
    have scw: "SCAST(32 signed \<rightarrow> 16) (word_of_int x :: 32 signed word) = (word_of_int x :: 16 word)" for x
      by (rule bit_word_eqI) (auto simp: bit_simps)
    have udw: "unat dw = nat dist - 1"
      unfolding dw_def scw u1 using dd by simp
    have tk: "tok_of dist lc = Copy (unat b + 3) (unat dw + 1)"
      unfolding tok_of_def using d1 ub udw dd by simp
    have dc30: "dist_code (nat dist) < 30"
      using dist_code_lt[of 3 "nat dist"] dd by (simp add: valid_token_def nat_le_iff le_nat_iff)
    have lc29: "len_code (nat lc + 3) < 29"
      using len_code_lt[of "nat lc + 3" 1] lcn by (simp add: valid_token_def)
    have ld2: "unat (last_dist_'' tB) \<le> n + 1"
      unfolding tB_def st_B_def using u0sel ldm mcl ld1 by simp
    have hB16: "\<forall>p. (\<forall>k < 32768. p \<noteq> d_buf_'' s +\<^sub>p int k) \<longrightarrow> heap_w16 tB p = heap_w16 s p"
    proof (intro allI impI)
      fix p :: "16 word ptr"
      assume "\<forall>k < 32768. p \<noteq> d_buf_'' s +\<^sub>p int k"
      then have "p \<noteq> d_buf_'' s +\<^sub>p uint (last_dist_'' s)"
        using ldm mcl n32 unfolding uld by simp
      then show "heap_w16 tB p = heap_w16 s p"
        unfolding tB_def st_B_def using u0sel by simp
    qed
    have "tl_erase tB = tl_erase s"
      unfolding tB_def st_B_def using u0sel dc30 lc29 by simp
    then show ?thesis
      using B[OF dd] ldn[OF ld2] hA8 hB16 u0sel tk unfolding tB_def st_B_def n_def by simp
  qed
  show ?thesis
    unfolding ct_tally'_split
    apply runs_to_vcg
    subgoal by (rule v8)
    apply (fold b_def)
    apply (fold u0_def)
    subgoal premises pA
      apply (rule runs_to_weaken[OF tl_A_correct[OF lc]])
      apply (timed 20 \<open>clarsimp\<close>)
      apply (rule runs_to_bind, rule runs_to_weaken[OF tl_F_correct])
      subgoal using fF[of "st_A lc u0"] u0sel by (simp add: st_A_def)
      apply (timed 20 \<open>clarsimp\<close>)
      apply (insert FA'[OF pA] rl rl[of "st_A lc u0"])
      apply (unfold tA_def)
      apply (elim conjE)
      apply (rule runs_to_weaken[OF tl_G_correct])
       apply (simp add: blk_st_def)
      apply simp_all
      done
    subgoal premises pB
      apply (rule runs_to_weaken[OF tl_B_correct[OF tb0 lc]])
      subgoal using dist pB by auto
      subgoal using dist pB by auto
      subgoal using u0sel(9) .
      apply (timed 20 \<open>clarsimp\<close>)
      apply (rule runs_to_bind, rule runs_to_weaken[OF tl_F_correct])
      subgoal using fF[of "st_B dist lc u0"] u0sel by (simp add: st_B_def)
      apply (timed 20 \<open>clarsimp\<close>)
      apply (insert FB'[OF pB] rl rl[of "st_B dist lc u0"])
      apply (unfold tB_def)
      apply (elim conjE)
      apply (rule runs_to_weaken[OF tl_G_correct])
       apply (simp add: blk_st_def)
      apply simp_all
      done
    done
qed

lemma blk_st_fb_pre: "blk_st s \<Longrightarrow> fb_pre s"
proof -
  assume b: "blk_st s"
  have "unat (last_lit_'' s) \<le> 32767" "unat (last_flags_'' s) = unat (last_lit_'' s) div 8"
    using b unfolding blk_st_def by simp_all
  then have "unat (last_flags_'' s) < 4096"
    by linarith
  then have "last_flags_'' s < 0x1000"
    by (simp add: word_less_nat_alt)
  then show "fb_pre s"
    using b unfolding blk_st_def fb_pre_def by simp
qed

lemma buf_mem_dframe: "dframe s t \<Longrightarrow> buf_mem t = buf_mem s"
proof -
  assume "dframe s t"
  then have q: "lz_sel t = lz_sel s"
    unfolding dframe_def by blast
  have "inbuf_'' t = inbuf_'' s" "d_buf_'' t = d_buf_'' s" "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s"
    "dst_cap_'' t = dst_cap_'' s" "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
    "\<And>p. IS_VALID(16 word) t p = IS_VALID(16 word) s p"
    using q by (simp_all add: lz_sel_def fun_eq_iff)
  then show ?thesis
    unfolding buf_mem_def by simp
qed

lemma blk_st_init:
  assumes "blk_init t" "tables_ok t" "static_ok t" "descs_ok t" "buf_mem t" "etabs_ok t"
  shows "blk_st t \<and> cur_toks t = []"
proof -
  have z: "last_lit_'' t = 0" "last_dist_'' t = 0" "last_flags_'' t = 0" "flags_'' t = 0" "flag_bit_'' t = 1"
      "opt_len_'' t = 0" "static_len_'' t = 0"
    and fr: "\<forall>i < 991. dyn_sym i \<longrightarrow> Freq (trees_'' t.[i]) = (if i = 256 then 1 else 0)"
    using assms(1) unfolding blk_init_def by simp_all
  have ct: "cur_toks t = []"
    unfolding cur_toks_def buf_toks_def z by simp
  have mc0: "mc X 0 = 0" for X
    by (simp add: mc_def)
  have fq: "freq_ok t"
    unfolding freq_ok_def ct using fr by (simp add: dyn_sym_def)
  have tm: "tok_mem (fl_st t)"
    unfolding tok_mem_def by (simp add: fl_st_def z)
  show ?thesis
    using assms(2-6) fq tm ct unfolding blk_st_def by (simp add: z mc0 fl_st_def)
qed

end

end
