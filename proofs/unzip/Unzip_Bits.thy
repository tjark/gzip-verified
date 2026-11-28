theory Unzip_Bits
  imports Gzip.Gzip_C Bit_Buffer
begin

section \<open>Bit-level functions of \<^file>\<open>../../code/gzip_core.c\<close>\<close>

lemma lsb_bits_bits_nat: "lsb_bits (length xs) (bits_nat xs) = xs"
proof (induction xs)
  case Nil
  show ?case by (simp add: lsb_bits_def)
next
  case (Cons b xs)
  then show ?case by (simp add: lsb_bits_Suc)
qed

lemma rev_lsb_bits_msb: "rev (lsb_bits n v) = msb_bits n v"
  by (intro nth_equalityI) (simp_all add: lsb_bits_def msb_bits_def rev_nth)

context gzip_core_global_addresses
begin

subsection \<open>\<open>bi_reverse\<close>\<close>

text \<open>
  \<open>bi_reverse code len\<close> reverses the low \<open>len\<close> bits of \<open>code\<close>, so sending its result with
  \<open>send_bits\<close> (least significant bit first) sends \<open>code\<close> most significant bit first.
\<close>

theorem bi_reverse'_correct:
  assumes len: "1 \<le> len" "len \<le> 16"
  shows "\<exists>r. bi_reverse' code len s = Some r \<and>
             lsb_bits (nat len) (unat r) = msb_bits (nat len) (unat code) \<and> unat r < 2 ^ nat len"
proof -
  define L where "L = nat len"
  define xs where "xs = lsb_bits L (unat code)"
  define R where "R k = bits_nat (rev (take k xs))" for k
  have L: "1 \<le> L" "L \<le> 16"
    using len by (auto simp: L_def)
  have R_less: "R k < 2 ^ k" for k
  proof -
    have "R k < 2 ^ min (length xs) k"
      using bits_nat_less[of "rev (take k xs)"] by (simp add: R_def)
    also have "(2::nat) ^ min (length xs) k \<le> 2 ^ k"
      by (simp add: power_increasing)
    finally show ?thesis .
  qed
  have R_Suc: "k < L \<Longrightarrow> R (Suc k) = of_bool (bit (unat code) k) + 2 * R k" for k
    by (simp add: R_def xs_def take_Suc_conv_app_nth lsb_bits_def)
  have bit_code: "(code >> k) && 1 = of_bool (bit (unat code) k)" for k
    by (rule word_eqI) (auto simp: word_size bit_simps nth_shiftr bit_unsigned_iff)
  text \<open>Invariant: after \<open>k\<close> steps, \<open>res = 2 * R k\<close>.\<close>
  define I :: "32 word \<times> int \<times> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool"
    where "I = (\<lambda>(c, l, res) _. \<exists>k. 1 \<le> k \<and> k \<le> L \<and>
      c = code >> k \<and> l = len - int k \<and> res = 2 * of_nat (R k))"
  have "\<exists>r. owhile (\<lambda>(code, len, res) s. 0 < len)
          (\<lambda>(code, len, res). oguard (\<lambda>_. len \<le> INT_MAX + 1) |>> (\<lambda>_. oreturn (code >> 1, len - 1, (res || code && 1) * 2)))
          (code >> 1, len - 1, (code && 1) * 2) s = Some r \<and> I r s \<and> \<not> 0 < fst (snd r)"
  proof (rule owhile_rule[where I = I and M = "measure (\<lambda>(c, l, res). nat l)"], goal_cases)
    case 1
    have t: "take (Suc 0) xs = [bit (unat code) 0]"
      using L by (simp add: xs_def lsb_bits_def take_map take_upt)
    have "R 1 = of_bool (bit (unat code) 0)"
      by (simp add: R_def t)
    moreover have "code && 1 = of_bool (bit (unat code) 0)"
      using bit_code[of 0] by simp
    ultimately show ?case
      unfolding I_def using L by (auto intro!: exI[of _ 1] simp: L_def)
  next
    case 2
    show ?case by (simp add: wf_measure)
  next
    case (3 r r')
    then show ?case
      by (auto simp: I_def obind_def oguard_def oreturn_def K_def split: if_splits prod.splits)
  next
    case (4 r r')
    note I = 4(1) and c = 4(2) and b = 4(3)
    obtain cd l res k where r: "r = (cd, l, res)" and k: "1 \<le> k" "k \<le> L"
      and inv: "cd = code >> k" "l = len - int k" "res = 2 * of_nat (R k)"
      using I unfolding I_def by auto
    have kL: "k < L"
      using c r inv L by (auto simp: L_def split: prod.splits)
    have r': "r' = (cd >> 1, l - 1, (res || cd && 1) * 2)"
      using b r by (auto simp: obind_def oguard_def oreturn_def K_def split: if_splits prod.splits)
    have small: "2 * R k + 1 < 2 ^ 32"
    proof -
      have "R k < 2 ^ 16"
        using R_less[of k] kL L by (meson le_less_trans less_imp_le_nat power_strict_increasing_iff
            order_less_le_trans one_less_numeral_iff semiring_norm(76) power_increasing)
      then show ?thesis by simp
    qed
    have "(res || cd && 1) = res + (cd && 1)"
    proof -
      have "res && (cd && 1) = 0"
        by (rule word_eqI) (use inv(3) in \<open>auto simp: bit_simps\<close>)
      then show ?thesis
        by (simp add: word_plus_and_or_coroll)
    qed
    then have "(res || cd && 1) * 2 = 2 * of_nat (R (Suc k))"
      using inv bit_code[of k] kL by (simp add: R_Suc shiftr_shiftr algebra_simps)
    moreover have "cd >> 1 = code >> Suc k"
      using inv by (simp add: shiftr_shiftr)
    ultimately show ?case
      unfolding I_def using r' inv kL by (auto intro!: exI[of _ "Suc k"])
  next
    case (5 r)
    then show ?case
      using len by (auto simp: I_def obind_def oguard_def oreturn_def K_def INT_MAX_def
          split: if_splits prod.splits)
  next
    case (6 r)
    then show ?case
      by (auto split: prod.splits)
  qed
  then obtain cd l res where loop:
      "owhile (\<lambda>(code, len, res) s. 0 < len)
          (\<lambda>(code, len, res). oguard (\<lambda>_. len \<le> INT_MAX + 1) |>> (\<lambda>_. oreturn (code >> 1, len - 1, (res || code && 1) * 2)))
          (code >> 1, len - 1, (code && 1) * 2) s = Some (cd, l, res)"
      and I: "I (cd, l, res) s" and stop: "\<not> 0 < l"
    by auto
  from I obtain k where k0: "k \<le> L" "l = len - int k" "res = 2 * of_nat (R k)"
    unfolding I_def by auto
  have "k = L"
    using k0 stop len by (simp add: L_def)
  with k0 have k: "k = L" "res = 2 * of_nat (R k)"
    by simp_all
  have "R L < 2 ^ 31"
    using R_less[of L] L by (meson order_less_le_trans power_increasing one_le_numeral
        le_trans numeral_le_iff semiring_norm(68) semiring_norm(72) semiring_norm(69))
  then have unat_res: "unat (res >> 1) = R L"
    using k by (simp add: shiftr_div_2n' unat_mult_lem[THEN iffD1] unat_of_nat)
  have "lsb_bits L (R L) = rev xs"
    using lsb_bits_bits_nat[of "rev xs"] by (simp add: R_def xs_def)
  then have "lsb_bits L (unat (res >> 1)) = msb_bits L (unat code)"
    using unat_res by (simp add: xs_def rev_lsb_bits_msb)
  moreover have "unat (res >> 1) < 2 ^ L"
    using unat_res R_less[of L] by simp
  moreover have "bi_reverse' code len s = Some (res >> 1)"
    using loop len unfolding bi_reverse'_def
    by (simp add: obind_def oguard_def oreturn_def K_def INT_MAX_def)
  ultimately show ?thesis
    by (auto simp: L_def)
qed

subsection \<open>\<open>DUMPBITS\<close>\<close>

text \<open>
  \<open>DUMPBITS(n)\<close> is the statement macro \<open>b >>= n; k -= n\<close> on the local copies \<open>b\<close>, \<open>k\<close> of the
  bit buffer, so its effect is pure.
\<close>

theorem DUMPBITS_buf_ok:
  fixes b k n :: "32 word"
  assumes "n \<le> k" "k < 32" and "buf_ok cs i (unat k) (unat b)"
  shows "buf_ok cs (i + unat n) (unat (k - n)) (unat (b >> unat n))"
proof -
  have n32: "n < 32"
    using assms(1,2) by (rule order.strict_trans1)
  show ?thesis
    using assms n32
    by (auto simp: shiftr_div_2n' unat_sub word_le_nat_alt intro: buf_ok_dump
        elim: buf_ok_dump[where n = "unat n", simplified])
qed

end

end
