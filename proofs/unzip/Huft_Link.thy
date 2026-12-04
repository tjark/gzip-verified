theory Huft_Link
  imports Huft_Table Huft_Sort
begin

section \<open>Decoding with the tables of \<open>huft_build\<close> agrees with \<open>decode_sym\<close>\<close>

lemma length_bytes_bits [simp]: "length (bytes_bits cs) = 8 * length cs"
  by (induction cs) (simp_all add: bytes_bits_def byte_bits_def)

lemma decode_symE:
  assumes "decode_sym ls bs i = Some (s, i')"
  obtains rest where "s < length ls" "ls ! s \<noteq> 0" "drop i bs = code_bits ls s @ rest" "i' = i + ls ! s"
proof -
  obtain s0 where f: "find (\<lambda>s. ls ! s \<noteq> 0 \<and> prefix (code_bits ls s) (drop i bs)) [0..<length ls] = Some s0"
    and e: "s = s0" "i' = i + ls ! s0"
    using assms by (auto simp: decode_sym_def split: option.splits)
  have "s0 < length ls" "ls ! s0 \<noteq> 0" "prefix (code_bits ls s0) (drop i bs)"
    using f by (auto simp: find_Some_iff)
  then show ?thesis
    using e that by (auto simp: prefix_def)
qed

theorem tables_decode_sym:
  fixes ls :: "nat list" and cs :: "byte list"
  assumes ht: "huft_tables (hks ls G y) G L"
    and ok: "huft_tables.tabs_ok (hks ls G y) G L V pl TBL (length (hks ls G y))"
    and sh: "huft_tables.shape_ok (hks ls G y) G L TBL"
    and pa: "huft_tables.paths_ok (hks ls G y) G L TBL (length (hks ls G y))"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0"
    and lsG: "\<forall>x \<in> set ls. x \<le> G" and G16: "G \<le> 16"
    and dec: "decode_sym ls (bytes_bits cs) i = Some (s, i')"
    and e: "fst (V (idx ls s)) \<le> 16"
  shows "\<exists>idx' b t. walk 17 pl (tu T0) (tz T0) (pbit cs) i = Some (idx', i') \<and>
    pl idx' = Some (fst (V (idx ls s)), b, snd (V (idx ls s)), t) \<and> (\<exists>T'\<in>TBL. tu T' \<le> idx')"
proof -
  interpret hb: huft_tables "hks ls G y" G L V
    by (rule ht)
  obtain rest where s: "s < length ls" "ls ! s \<noteq> 0" and dr: "drop i (bytes_bits cs) = code_bits ls s @ rest"
    and i': "i' = i + ls ! s"
    by (rule decode_symE[OF dec])
  have G1: "1 \<le> G"
    using hb.l_pos hb.l16 hb.hb_k_bounds by (metis hb.code_seq_axioms code_seq.ks_pos le_trans
      lsG nth_mem s(1) s(2) less_one not_le)
  have s1: "1 \<le> ls ! s" "ls ! s \<le> G"
    using s lsG by auto
  note hc = hks_code[OF G1 s(1) s1, of y]
  let ?m = "idx ls s"
  have m: "?m < hb.hb_c_sum"
    using hc(1) .
  have S: "\<forall>k < hb.hb_k ?m. pbit cs (i + k) = hb.cv_bits ?m ! k"
  proof (intro allI impI)
    fix k assume k: "k < hb.hb_k ?m"
    have kl: "k < length (code_bits ls s)"
      using k hc(2) by (simp add: code_bits_def)
    have "drop i (bytes_bits cs) ! k = code_bits ls s ! k"
      using dr kl by (simp add: nth_append)
    moreover have "k < length (drop i (bytes_bits cs))"
      using dr kl by simp
    moreover have "i + k < 8 * length cs"
      using \<open>k < length (drop i (bytes_bits cs))\<close> by simp
    ultimately show "pbit cs (i + k) = hb.cv_bits ?m ! k"
      using hc(4) by (simp add: pbit_def)
  qed
  have Q: "hb.inQ (td T0) (tq T0) ?m"
    using hb.inQ_0[OF m] T0 by simp
  have f: "hb.hb_k ?m - td T0 < 17"
    using hc(2) s1 G16 T0 by simp
  obtain idx' b t where w: "walk 17 pl (tu T0) (tz T0) (pbit cs) (i + td T0) = Some (idx', i + hb.hb_k ?m)"
    and p: "pl idx' = Some (fst (V ?m), b, snd (V ?m), t)" and q: "\<exists>T'\<in>TBL. tu T' \<le> idx'"
    using hb.tables_decode[OF ok sh pa S e T0(1) Q f] by blast
  show ?thesis
    using w p q T0 hc(2) i' by auto
qed

lemma (in huft_tables) tabs_ok_cong:
  assumes "tabs_ok pl TBL m" "\<forall>T\<in>TBL. \<forall>j < 2 ^ tz T. pl' (tu T + j) = pl (tu T + j)"
  shows "tabs_ok pl' TBL m"
proof -
  have "(\<forall>m' < m. leaf_ok pl' T j m') \<and> (\<forall>T'\<in>TBL. ptr_ok pl' T j T')" if T: "T \<in> TBL" and j: "j < 2 ^ tz T" for T j
  proof -
    have eq: "pl' (tu T + j) = pl (tu T + j)"
      using assms(2) T j by blast
    have h: "(\<forall>m' < m. leaf_ok pl T j m') \<and> (\<forall>T'\<in>TBL. ptr_ok pl T j T')"
      using assms(1) T j unfolding tabs_ok_def by blast
    show ?thesis
      using h unfolding leaf_ok_def ptr_ok_def eq .
  qed
  then show ?thesis
    unfolding tabs_ok_def by blast
qed

text \<open>The root table is at most 8 bits wider than any code.\<close>

lemma tables_root_la:
  fixes ls :: "nat list" and cs :: "byte list"
  assumes ht: "huft_tables (hks ls G y) G L"
    and sh: "huft_tables.shape_ok (hks ls G y) G L TBL"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L"
    and lsG: "\<forall>x \<in> set ls. x \<le> G"
    and dec: "decode_sym ls (bytes_bits cs) i = Some (s, i')"
  shows "L \<le> ls ! s + 8"
proof -
  interpret hb: huft_tables "hks ls G y" G L V
    by (rule ht)
  obtain rest where s: "s < length ls" "ls ! s \<noteq> 0"
    by (rule decode_symE[OF dec])
  have G1: "1 \<le> G"
    using hb.l_pos hb.l16 hb.hb_k_bounds by (metis hb.code_seq_axioms code_seq.ks_pos le_trans
      lsG nth_mem s(1) s(2) less_one not_le)
  have s1: "1 \<le> ls ! s" "ls ! s \<le> G"
    using s lsG by auto
  note hc = hks_code[OF G1 s(1) s1, of y]
  let ?m = "idx ls s"
  have Q: "hb.inQ (td T0) (tq T0) ?m"
    using hb.inQ_0[OF hc(1)] T0 by simp
  then have "tz T0 \<le> hb.hb_k ?m - td T0 + 8"
    using sh T0(1) unfolding hb.shape_ok_def by blast
  then show ?thesis
    using hc(2) T0 by simp
qed

text \<open>If all codes fit into the root table, a symbol is decoded by one lookup.\<close>

theorem tables_decode_root:
  fixes ls :: "nat list" and cs :: "byte list"
  assumes ht: "huft_tables (hks ls G y) G L"
    and ok: "huft_tables.tabs_ok (hks ls G y) G L V pl TBL (length (hks ls G y))"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L"
    and lsG: "\<forall>x \<in> set ls. x \<le> G" and GL: "G \<le> L"
    and dec: "decode_sym ls (bytes_bits cs) i = Some (s, i')" and e: "fst (V (idx ls s)) \<le> 16"
  shows "\<exists>t. pl (tu T0 + sbits (pbit cs) i L) = Some (fst (V (idx ls s)), ls ! s, snd (V (idx ls s)), t)"
proof -
  interpret hb: huft_tables "hks ls G y" G L V
    by (rule ht)
  obtain rest where s: "s < length ls" "ls ! s \<noteq> 0" and dr: "drop i (bytes_bits cs) = code_bits ls s @ rest"
    by (rule decode_symE[OF dec])
  have G1: "1 \<le> G"
    using hb.l_pos hb.l16 hb.hb_k_bounds by (metis hb.code_seq_axioms code_seq.ks_pos le_trans
      lsG nth_mem s(1) s(2) less_one not_le)
  have s1: "1 \<le> ls ! s" "ls ! s \<le> G"
    using s lsG by auto
  note hc = hks_code[OF G1 s(1) s1, of y]
  let ?m = "idx ls s"
  have m: "?m < hb.hb_c_sum"
    using hc(1) .
  have S: "\<forall>k < hb.hb_k ?m. pbit cs (i + k) = hb.cv_bits ?m ! k"
  proof (intro allI impI)
    fix k assume k: "k < hb.hb_k ?m"
    have kl: "k < length (code_bits ls s)"
      using k hc(2) by (simp add: code_bits_def)
    have "drop i (bytes_bits cs) ! k = code_bits ls s ! k"
      using dr kl by (simp add: nth_append)
    moreover have "k < length (drop i (bytes_bits cs))"
      using dr kl by simp
    moreover have "i + k < 8 * length cs"
      using \<open>k < length (drop i (bytes_bits cs))\<close> by simp
    ultimately show "pbit cs (i + k) = hb.cv_bits ?m ! k"
      using hc(4) by (simp add: pbit_def)
  qed
  have Q: "hb.inQ (td T0) (tq T0) ?m"
    using hb.inQ_0[OF m] T0 by simp
  define j where "j = sbits (pbit cs) i L"
  have jl: "j < 2 ^ tz T0"
    using bits_nat_less'[of "map (pbit cs) [i..<i + L]"] T0(4) by (simp add: j_def sbits_def)
  have Km: "hb.hb_k ?m = ls ! s"
    using hc(2) by simp
  have KL: "hb.hb_k ?m \<le> td T0 + tz T0"
    using Km s1 GL T0 by simp
  have am: "\<forall>k < min (hb.hb_k ?m) (td T0 + tz T0). addr T0 (sbits (pbit cs) (i + td T0) (tz T0)) ! k = hb.cv_bits ?m ! k"
    by (rule hb.addr_match[OF Q S])
  have pre: "prefix (hb.cv_bits ?m) (addr T0 j)"
    using am KL T0 by (intro hb.prefix_by_nth) (simp_all add: j_def)
  have lk: "hb.leaf_ok pl T0 j ?m"
    using ok T0(1) jl m unfolding hb.tabs_ok_def by blast
  have dk: "td T0 < hb.hb_k ?m"
    using Km s1 T0 by simp
  obtain t where "pl (tu T0 + j) = Some (fst (V ?m), hb.hb_k ?m - td T0, snd (V ?m), t)"
    using lk pre dk e unfolding hb.leaf_ok_def by blast
  then show ?thesis
    using Km T0 by (auto simp: j_def)
qed

end
