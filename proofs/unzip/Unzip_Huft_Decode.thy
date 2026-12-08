theory Unzip_Huft_Decode
  imports Unzip_Stored Huft_Walk
begin

section \<open>Decoding one symbol: the table pool and table lookups\<close>

context gzip_all_global_addresses
begin

subsection \<open>The table pool\<close>

definition ent_of :: "huft_C \<Rightarrow> ent" where
  "ent_of h = (unat (e_C h), unat (b_C h), unat (n_C h), unat (t_C h))"

text \<open>Entries \<open>huft_pool[0..HUFT_POOL)\<close> with \<open>HUFT_POOL = 0x40000\<close>.\<close>

definition pool_of :: "lifted_globals \<Rightarrow> nat \<Rightarrow> ent option" where
  "pool_of s j = (if j < 0x40000 \<and> IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int j)
     then Some (ent_of (heap_huft_C s (huft_pool_'' s +\<^sub>p int j))) else None)"

lemma pool_of_erase:
  assumes "dec_erase t = dec_erase s"
  shows "pool_of t = pool_of s"
proof -
  have "heap_huft_C (dec_erase t) = heap_huft_C (dec_erase s)" "huft_pool_'' (dec_erase t) = huft_pool_'' (dec_erase s)"
    "\<And>p. IS_VALID(huft_C) (dec_erase t) p = IS_VALID(huft_C) (dec_erase s) p"
    using assms by simp_all
  then have "heap_huft_C t = heap_huft_C s" "huft_pool_'' t = huft_pool_'' s"
    "\<And>p. IS_VALID(huft_C) t p = IS_VALID(huft_C) s p"
    by (simp_all add: dec_erase_def)
  then show ?thesis
    by (simp add: pool_of_def fun_eq_iff)
qed

lemma pool_of_oerase:
  assumes "dec_erase (oerase t) = dec_erase (oerase s)"
  shows "pool_of t = pool_of s"
proof -
  have "heap_huft_C t = heap_huft_C s" "huft_pool_'' t = huft_pool_'' s"
    "\<And>p. IS_VALID(huft_C) t p = IS_VALID(huft_C) s p"
    using arg_cong[OF assms, of heap_huft_C] arg_cong[OF assms, of huft_pool_'']
      arg_cong[OF assms, of "\<lambda>x. IS_VALID(huft_C) x p" for p]
    by (simp_all add: dec_erase_def oerase_def)
  then show ?thesis
    by (simp add: pool_of_def fun_eq_iff)
qed

lemma pool_ofD:
  assumes "pool_of s j = Some (e, b, n, t)"
  shows "j < 0x40000" "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p int j)"
    "unat (e_C (heap_huft_C s (huft_pool_'' s +\<^sub>p int j))) = e"
    "unat (b_C (heap_huft_C s (huft_pool_'' s +\<^sub>p int j))) = b"
    "unat (n_C (heap_huft_C s (huft_pool_'' s +\<^sub>p int j))) = n"
    "unat (t_C (heap_huft_C s (huft_pool_'' s +\<^sub>p int j))) = t"
  using assms by (simp_all add: pool_of_def ent_of_def split: if_splits)

subsection \<open>Reading table indices from the bit buffer\<close>

lemma mask_bits_mask:
  assumes "k \<le> 16"
  shows "UCAST(16 \<rightarrow> 32) (mask_bits.[k]) = mask k"
proof -
  have "k = 0 \<or> k = 1 \<or> k = 2 \<or> k = 3 \<or> k = 4 \<or> k = 5 \<or> k = 6 \<or> k = 7 \<or> k = 8 \<or>
      k = 9 \<or> k = 10 \<or> k = 11 \<or> k = 12 \<or> k = 13 \<or> k = 14 \<or> k = 15 \<or> k = 16"
    using assms by presburger
  then show ?thesis
    by (elim disjE) (simp_all add: mask_bits_def fupdate_def mask_def)
qed

lemma read_bits:
  assumes "dec_state cs obs j os u" "k \<le> unat (bk_'' u)" "k \<le> 16"
  shows "unat (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[k])) = sbits (pbit cs) j k"
proof -
  have "buf_ok cs j (unat (bk_'' u)) (unat (bb_'' u))"
    using assms(1) by (simp add: dec_state_def dec_ok_def la_def)
  then have "unat (bb_'' u) mod 2 ^ k = pbits cs j k"
    using pbits_mod[OF assms(2)] by (simp add: buf_ok_def)
  then show ?thesis
    using unat_and_mask_mod[of "u32_of_ulg (bb_'' u) :: 32 word" k] unat_u32_of_ulg_mod[of k "bb_'' u"] assms(3)
    by (simp add: mask_bits_mask[OF assms(3)] pbits_sbits)
qed

subsection \<open>\<open>huft_decode\<close>\<close>

text \<open>The table lookup of one level: the new index and its entry.\<close>

lemma lookup_idx:
  assumes "dec_state cs obs j os u" "L \<le> unat (bk_'' u)" "L \<le> 16"
    and "pool_of u (tb + sbits (pbit cs) j L) = Some x"
    and "unat (t0 :: 32 word) = tb"
  shows "t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = of_nat (tb + sbits (pbit cs) j L)"
    "uint (t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))) = int (tb + sbits (pbit cs) j L)"
proof -
  have r: "unat (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = sbits (pbit cs) j L"
    by (rule read_bits[OF assms(1-3)])
  have lt: "tb + sbits (pbit cs) j L < 0x40000"
    using assms(4) by (cases x) (auto dest: pool_ofD(1))
  have u: "unat (t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))) = tb + sbits (pbit cs) j L"
    using lt r assms(5) by (simp add: unat_add_lem[THEN iffD1])
  then show "t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L])) = of_nat (tb + sbits (pbit cs) j L)"
    by (metis word_unat.Rep_inverse)
  have "uint (t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))) =
      int (unat (t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))))"
    by (rule uint_nat)
  then show "uint (t0 + (u32_of_ulg (bb_'' u) AND UCAST(16 \<rightarrow> 32) (mask_bits.[L]))) = int (tb + sbits (pbit cs) j L)"
    using u by simp
qed

lemma unat_word_of_int_small:
  assumes "0 \<le> l" "l \<le> 16"
  shows "unat (word_of_int l :: 32 word) = nat l"
proof -
  have "nat l < 2 ^ 32"
    using assms by simp
  moreover have "word_of_int l = (word_of_nat (nat l) :: 32 word)"
    using assms(1) by simp
  ultimately show ?thesis
    by (simp add: unat_of_nat_eq)
qed

lemma unat_ucast8: "unat (UCAST(8 \<rightarrow> 32) x) = unat x"
  by (simp add: unat_ucast_up_simp)

lemma unat_ucast16: "unat (UCAST(16 \<rightarrow> 32) x) = unat x"
  by (simp add: unat_ucast_up_simp)

lemma word_of_unat: "unat (w :: 32 word) = n \<Longrightarrow> w = of_nat n"
  by auto

text \<open>The invariant of the decoding loop: the entry at \<open>tt\<close> has been looked up.\<close>

definition dec_inv :: "byte list \<Rightarrow> byte list \<Rightarrow> byte list \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    32 word \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "dec_inv obs cs os s idx i' fu e tt u \<longleftrightarrow> (\<exists>j b n t1 L. dec_state cs obs j os u \<and> dec_erase u = dec_erase s \<and>
     pool_of s (unat tt) = Some (unat e, b, n, t1) \<and> b \<le> L \<and> L \<le> unat (bk_'' u) \<and>
     (unat e \<le> 16 \<longrightarrow> idx = unat tt \<and> i' = j + b) \<and>
     (16 < unat e \<longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + b) = Some (idx, i')))"

lemma dec_invE:
  assumes "dec_inv obs cs os s idx i' fu e tt u"
  obtains j b n t1 L where "dec_state cs obs j os u" "dec_erase u = dec_erase s"
    "pool_of s (unat tt) = Some (unat e, b, n, t1)" "b \<le> L" "L \<le> unat (bk_'' u)"
    "unat e \<le> 16 \<Longrightarrow> idx = unat tt \<and> i' = j + b"
    "16 < unat e \<Longrightarrow> unat e \<noteq> 99 \<and> unat e \<le> 32 \<and>
        walk fu (pool_of s) t1 (unat e - 16) (pbit cs) (j + b) = Some (idx, i')"
  using assms unfolding dec_inv_def by blast

text \<open>
  One pointer step: after \<open>dumpbits(b)\<close> and \<open>needbits(e - 16)\<close> at a pointer entry, the next
  index and its entry.
\<close>

lemma ptr_step:
  assumes stc: "dec_state cs obs (j + b) os uc" and erc: "dec_erase uc = dec_erase s"
    and bkc: "e - 16 \<le> unat (bk_'' uc)" and e: "16 < e" "e \<le> 32"
    and wk: "walk fu (pool_of s) t1 (e - 16) (pbit cs) (j + b) = Some (idx, i')"
    and tt: "unat (tw :: 32 word) = t1"
  obtains fu' I1 e1 b1 n1 t2 where "fu = Suc fu'"
    "tw + (u32_of_ulg (bb_'' uc) AND UCAST(16 \<rightarrow> 32) (mask_bits.[e - 16])) = of_nat I1"
    "uint (of_nat I1 :: 32 word) = int I1" "unat (of_nat I1 :: 32 word) = I1"
    "pool_of uc I1 = Some (e1, b1, n1, t2)" "pool_of s I1 = Some (e1, b1, n1, t2)"
    "b1 \<le> e - 16"
    "e1 \<le> 16 \<Longrightarrow> idx = I1 \<and> i' = j + b + b1"
    "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk fu' (pool_of s) t2 (e1 - 16) (pbit cs) (j + b + b1) = Some (idx, i')"
proof -
  obtain fu' e1 b1 n1 t2 where f: "fu = Suc fu'" and le: "e - 16 \<le> 16"
    and p1: "pool_of s (t1 + sbits (pbit cs) (j + b) (e - 16)) = Some (e1, b1, n1, t2)"
    and b1: "b1 \<le> e - 16"
    and lf: "e1 \<le> 16 \<Longrightarrow> idx = t1 + sbits (pbit cs) (j + b) (e - 16) \<and> i' = j + b + b1"
    and nd: "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk fu' (pool_of s) t2 (e1 - 16) (pbit cs) (j + b + b1) = Some (idx, i')"
    by (rule walk_SomeE[OF wk]) blast
  define I1 where "I1 = t1 + sbits (pbit cs) (j + b) (e - 16)"
  have pc: "pool_of uc I1 = Some (e1, b1, n1, t2)"
    using p1 pool_of_erase[OF erc] by (simp add: I1_def)
  have L: "tw + (u32_of_ulg (bb_'' uc) AND UCAST(16 \<rightarrow> 32) (mask_bits.[e - 16])) = of_nat I1"
    "uint (tw + (u32_of_ulg (bb_'' uc) AND UCAST(16 \<rightarrow> 32) (mask_bits.[e - 16]))) = int I1"
    using lookup_idx[OF stc bkc le pc[unfolded I1_def] tt] by (simp_all add: I1_def)
  have lt: "I1 < 0x40000"
    using pool_ofD(1)[OF pc] .
  show ?thesis
  proof (rule that[OF f L(1) _ _ pc _ b1])
    show "uint (of_nat I1 :: 32 word) = int I1"
      using L by simp
    show "unat (of_nat I1 :: 32 word) = I1"
      using lt by (simp add: unat_of_nat_eq)
    show "pool_of s I1 = Some (e1, b1, n1, t2)"
      using p1 by (simp add: I1_def)
    show "e1 \<le> 16 \<Longrightarrow> idx = I1 \<and> i' = j + b + b1"
      using lf by (simp add: I1_def)
    show "16 < e1 \<Longrightarrow> e1 \<noteq> 99 \<and> e1 \<le> 32 \<and> walk fu' (pool_of s) t2 (e1 - 16) (pbit cs) (j + b + b1) = Some (idx, i')"
      by (rule nd)
  qed
qed

lemma unat_sub16:
  assumes "16 < unat (e :: 32 word)"
  shows "unat (e - 0x10) = unat e - 16"
proof -
  have "0x10 \<le> e"
    using assms by (simp add: word_le_nat_alt)
  then show ?thesis
    by (simp add: unat_sub)
qed

text \<open>The decoding loop itself is inline in \<open>inflate_codes\<close>; see \<open>Unzip_Inflate_Codes\<close>.\<close>

end

end
