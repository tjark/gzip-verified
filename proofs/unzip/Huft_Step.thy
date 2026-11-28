theory Huft_Step
  imports Huft_Table
begin

section \<open>Facts for one step of the main loop of \<open>huft_build\<close>\<close>

lemma rv_inj:
  assumes "rv n a = rv n b" "a < 2 ^ n" "b < 2 ^ n"
  shows "a = b"
proof -
  have "lsb_bits n (rv n a) = msb_bits n a" "lsb_bits n (rv n b) = msb_bits n b"
    using lsb_bits_bits_nat'[of "msb_bits n a"] lsb_bits_bits_nat'[of "msb_bits n b"] by (simp_all add: rv_def)
  then have "msb_bits n a = msb_bits n b"
    using assms(1) by simp
  then show ?thesis
    using msb_bits_inj assms(2,3) by blast
qed

lemma prefix_take_iff:
  assumes "length xs \<le> length ys"
  shows "prefix xs ys \<longleftrightarrow> take (length xs) ys = xs"
  unfolding prefix_def by (metis append_eq_conv_conj append_take_drop_id)

lemma drop_msb_bits:
  assumes "w \<le> k"
  shows "drop w (msb_bits k c) = msb_bits (k - w) c"
  using msb_bits_add[of w "k - w" c] assms by simp

lemma lsb_bits_eq_iff:
  assumes "length xs = n"
  shows "lsb_bits n j = xs \<longleftrightarrow> j mod 2 ^ n = bits_nat xs"
proof
  assume "lsb_bits n j = xs"
  then show "j mod 2 ^ n = bits_nat xs"
    using bits_nat_lsb_bits[of n j] by simp
next
  assume "j mod 2 ^ n = bits_nat xs"
  then have "lsb_bits n (j mod 2 ^ n) = lsb_bits (length xs) (bits_nat xs)"
    using assms by simp
  then show "lsb_bits n j = xs"
    by (simp add: lsb_bits_mod lsb_bits_bits_nat')
qed

lemma fl_cong:
  assumes "\<And>k'. w < k' \<Longrightarrow> k' < w + z \<Longrightarrow> c k' = c' k'"
  shows "fl c w z f j = fl c' w z f j"
proof (induction "z - j" arbitrary: f j rule: less_induct)
  case less
  show ?case
  proof (cases "Suc j < z")
    case True
    have "fl c w z f' (Suc j) = fl c' w z f' (Suc j)" for f'
      using less True by simp
    then show ?thesis
      using True assms[of "w + Suc j"] by (simp add: fl.simps[of c w z f j] fl.simps[of c' w z f j])
  next
    case False
    then show ?thesis
      by (simp add: fl.simps[of c w z f j] fl.simps[of c' w z f j])
  qed
qed

lemma tsize_cong:
  assumes "\<And>k'. w < k' \<Longrightarrow> k' < w + z \<Longrightarrow> c k' = c' k'"
  shows "tsize c w z k a = tsize c' w z k a"
  unfolding tsize_def using fl_cong[OF assms] by simp

context huft_tables
begin

text \<open>The entries of a table that a code fills.\<close>

lemma fill_match:
  assumes Q: "inQ (td T) (tq T) m" and cov: "hb_k m \<le> td T + tz T"
  shows "prefix (cv_bits m) (addr T j) \<longleftrightarrow> j mod 2 ^ (hb_k m - td T) = rv (hb_k m) (cv m) div 2 ^ td T"
proof -
  let ?w = "td T" and ?k = "hb_k m"
  have wk: "?w < ?k"
    using Q by (simp add: inQ_def)
  have cv_bits: "cv_bits m = msb_bits ?w (tq T) @ msb_bits (?k - ?w) (cv m)"
  proof -
    have "cv_bits m = take ?w (cv_bits m) @ drop ?w (cv_bits m)"
      by simp
    moreover have "take ?w (cv_bits m) = msb_bits ?w (tq T)"
      by (rule inQ_prefix[OF Q])
    moreover have "drop ?w (cv_bits m) = msb_bits (?k - ?w) (cv m)"
      unfolding cv_bits_def using wk by (simp add: drop_msb_bits)
    ultimately show ?thesis
      by simp
  qed
  have "prefix (cv_bits m) (addr T j) \<longleftrightarrow> prefix (msb_bits (?k - ?w) (cv m)) (lsb_bits (tz T) j)"
    unfolding cv_bits addr_def by simp
  also have "\<dots> \<longleftrightarrow> lsb_bits (?k - ?w) j = msb_bits (?k - ?w) (cv m)"
    using cov by (simp add: prefix_take_iff lsb_bits_take)
  also have "\<dots> \<longleftrightarrow> j mod 2 ^ (?k - ?w) = rv (?k - ?w) (cv m)"
    by (simp add: lsb_bits_eq_iff rv_def)
  also have "rv (?k - ?w) (cv m) = rv ?k (cv m) div 2 ^ ?w"
    using wk by (simp add: rv_div)
  finally show ?thesis .
qed

text \<open>The first code below a new node.\<close>

lemma newtab_first:
  assumes pa: "paths_ok TBL m" and po: "path_ok pth TBL m" and co: "closed_ok pth TBL m"
    and m: "m < hb_c_sum" and deep: "td (last pth) + l < hb_k m"
    and d': "d' = td (last pth) + l" and q': "q' = cv_pos m div 2 ^ (G - d')"
  shows "inQ d' q' m" "cv_pos m = q' * 2 ^ (G - d')" "cv m = q' * 2 ^ (hb_k m - d')"
    "rv (hb_k m) (cv m) = rv d' q'" "rv (hb_k m) (cv m) < 2 ^ d'"
proof -
  have L: "td (last pth) = (length pth - 1) * l"
    using td_last[OF po] by simp
  have dK: "d' < hb_k m"
    using deep d' by simp
  show Qn: "inQ d' q' m"
    using m dK q' by (simp add: inQ_def)
  have ldvd: "l dvd d'"
    using L d' by simp
  have nofin: "\<not> inQ d' q' m0" if "m0 < m" for m0
  proof
    assume "inQ d' q' m0"
    then show False
      using fresh_node[OF pa po co m _ ldvd dK that] d' q' l_pos by simp
  qed
  show first: "cv_pos m = q' * 2 ^ (G - d')"
    by (rule inQ_first[OF fits Qn]) (use nofin in blast)
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp
  have "(2::nat) ^ (G - d') = 2 ^ (hb_k m - d') * 2 ^ (G - hb_k m)"
    using dK km by (simp flip: power_add)
  then have "cv m * 2 ^ (G - hb_k m) = (q' * 2 ^ (hb_k m - d')) * 2 ^ (G - hb_k m)"
    using first cv_pos_cv[OF m] by (simp add: mult.assoc)
  then show cv: "cv m = q' * 2 ^ (hb_k m - d')"
    by simp
  have "rv (d' + (hb_k m - d')) (q' * 2 ^ (hb_k m - d')) = rv d' q'"
    by (rule rv_shift)
  then show rvq: "rv (hb_k m) (cv m) = rv d' q'"
    using dK cv by simp
  show "rv (hb_k m) (cv m) < 2 ^ d'"
    unfolding rvq by (rule rv_less)
qed

text \<open>The index of the pointer to a new table in its parent table.\<close>

lemma newtab_ptr:
  assumes pa: "paths_ok TBL m" and po: "path_ok pth TBL m" and co: "closed_ok pth TBL m"
    and sh: "shape_ok TBL" and bd: "bounded TBL" and m: "m < hb_c_sum" and deep: "td (last pth) + l < hb_k m"
    and d': "d' = td (last pth) + l"
  defines "jp \<equiv> rv (hb_k m) (cv m) div 2 ^ td (last pth)"
  shows "jp < 2 ^ l" "addr (last pth) jp = take d' (cv_bits m)"
proof -
  let ?L = "last pth" and ?q' = "cv_pos m div 2 ^ (G - d')"
  note f = newtab_first[OF pa po co m deep d' refl]
  have pne: "pth \<noteq> []"
    using po by (simp add: path_ok_def)
  have Lin: "inQ (td ?L) (tq ?L) m"
    using po m pne by (simp add: path_ok_def last_conv_nth td_last[OF po])
  have Lt: "?L \<in> TBL"
    using td_last[OF po] by simp
  have tzL: "tz ?L = l"
  proof -
    have "hb_k m \<le> td ?L + tz ?L \<or> tz ?L = l"
      using sh Lt Lin unfolding shape_ok_def by blast
    moreover have "tz ?L \<le> l"
      using bd Lt unfolding bounded_def by blast
    ultimately show ?thesis
      using deep by auto
  qed
  have rvd: "rv (hb_k m) (cv m) div 2 ^ td ?L = rv l ?q'"
    using f(4) d' by (simp add: rv_div)
  show "jp < 2 ^ l"
    unfolding jp_def rvd by (rule rv_less)
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp
  have dK: "d' < hb_k m"
    using deep d' by simp
  have tW: "take d' (cv_bits m) = msb_bits d' ?q'"
    using take_cv_bits[of d' m] cv_pos_div[OF m, of d'] dK by simp
  have tqL: "tq ?L = ?q' div 2 ^ l"
  proof -
    have "tq ?L = cv_pos m div 2 ^ (G - td ?L)"
      using Lin by (simp add: inQ_def)
    also have "(2::nat) ^ (G - td ?L) = 2 ^ (G - d') * 2 ^ l"
      using d' dK km by (simp flip: power_add)
    finally show ?thesis
      by (simp add: div_mult2_eq)
  qed
  have "msb_bits d' ?q' = msb_bits (td ?L) (?q' div 2 ^ l) @ msb_bits l ?q'"
    using msb_bits_add[of "td ?L" l ?q'] d' by simp
  moreover have "lsb_bits l jp = msb_bits l ?q'"
    unfolding jp_def rvd unfolding rv_def using lsb_bits_bits_nat'[of "msb_bits l ?q'"] by simp
  ultimately show "addr ?L jp = take d' (cv_bits m)"
    unfolding addr_def tW tqL tzL by simp
qed

text \<open>The next code, bit-reversed.\<close>

lemma next_rv:
  assumes "Suc m < hb_c_sum"
  shows "cv m + 1 < 2 ^ hb_k m" "rv (hb_k m) (cv m + 1) = rv (hb_k (Suc m)) (cv (Suc m))"
proof -
  have m: "m < hb_c_sum"
    using assms by simp
  have km: "hb_k m \<le> hb_k (Suc m)"
    using hb_k_mono[of m "Suc m"] assms by simp
  have A: "(cv m + 1) * 2 ^ (hb_k (Suc m) - hb_k m) < 2 ^ hb_k (Suc m)"
    using cv_Suc[OF assms] cv_less[OF fits assms] by simp
  have eq: "(2::nat) ^ hb_k (Suc m) = 2 ^ hb_k m * 2 ^ (hb_k (Suc m) - hb_k m)"
    using km by (simp flip: power_add)
  from A have "(cv m + 1) * 2 ^ (hb_k (Suc m) - hb_k m) < 2 ^ hb_k m * 2 ^ (hb_k (Suc m) - hb_k m)"
    unfolding eq .
  then show "cv m + 1 < 2 ^ hb_k m"
    by (rule mult_less_cancel2[THEN iffD1, THEN conjunct2])
  have "rv (hb_k m + (hb_k (Suc m) - hb_k m)) ((cv m + 1) * 2 ^ (hb_k (Suc m) - hb_k m)) = rv (hb_k m) (cv m + 1)"
    by (rule rv_shift)
  then show "rv (hb_k m) (cv m + 1) = rv (hb_k (Suc m)) (cv (Suc m))"
    using km cv_Suc[OF assms] by simp
qed

text \<open>A code is below a node iff its bit-reversed value matches the node's.\<close>

lemma rv_match:
  assumes m: "m < hb_c_sum" and hk: "d < hb_k m" and q: "q < 2 ^ d"
  shows "rv (hb_k m) (cv m) mod 2 ^ d = rv d q \<longleftrightarrow> inQ d q m"
proof -
  have km: "hb_k m \<le> G"
    using hb_k_bounds[OF m] by simp
  have e: "rv (hb_k m) (cv m) mod 2 ^ d = rv d (cv_pos m div 2 ^ (G - d))"
    using rv_mod[of d "hb_k m" "cv m"] cv_pos_div[OF m, of d] hk by simp
  have Q: "inQ d (cv_pos m div 2 ^ (G - d)) m"
    using m hk by (simp add: inQ_def)
  have l1: "cv_pos m div 2 ^ (G - d) < 2 ^ d"
    by (rule inQ_q_less[OF Q])
  show ?thesis
    unfolding e using rv_inj[OF _ l1 q] q m hk by (auto simp: inQ_def)
qed

end

end
