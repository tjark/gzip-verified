theory Unzip_Bits
  imports Gzip.Gzip_C Bit_Buffer
begin

section \<open>Bit-level functions of \<^file>\<open>../../code/gzip_core.c\<close>\<close>

text \<open>
  C's \<open>unsigned long\<close> (\<open>ulg\<close> in Gzip) is as wide as a pointer on all target architectures of
  AutoCorres2: 32 bits on \<open>ARM\<close> and \<open>ARM_HYP\<close>, 64 bits on \<open>ARM64\<close>, \<open>RISCV64\<close> and \<open>X64\<close>.
\<close>

type_synonym ulg = "addr_bitsize word"

text \<open>
  The width of \<open>ulg\<close> as a numeral: AutoCorres2 guards a shift \<open>x << n\<close> or \<open>x >> n\<close> of a
  \<open>ulg\<close> value \<open>x\<close> with \<open>n < ulg_width\<close>.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) ulg_width :: "'a::numeral" where "ulg_width \<equiv> 0x20"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) ulg_width :: "'a::numeral" where "ulg_width \<equiv> 0x40"
end

text \<open>
  The decoder casts the bit buffer to \<open>unsigned\<close> before masking it (\<open>(unsigned)b & mask_bits[e]\<close>).
  Where \<open>ulg\<close> has 32 bits, AutoCorres2 omits the cast.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) u32_of_ulg where "u32_of_ulg b \<equiv> b"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) u32_of_ulg :: "ulg \<Rightarrow> 32 word" where "u32_of_ulg b \<equiv> UCAST(addr_bitsize \<rightarrow> 32) b"
end

text \<open>
  Converting a C \<open>int\<close> to \<open>ulg\<close>. Where \<open>ulg\<close> has 32 bits, AutoCorres2 computes in \<open>ulg\<close>
  directly and omits the cast.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) ulg_scast where "ulg_scast x \<equiv> x"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) ulg_scast :: "32 signed word \<Rightarrow> ulg" where "ulg_scast x \<equiv> SCAST(32 signed \<rightarrow> addr_bitsize) x"
end

text \<open>The largest C \<open>long\<close>, as AutoCorres2 writes it in overflow guards.\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) long_max where "long_max \<equiv> INT_MAX"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) long_max where "long_max \<equiv> LONG_MAX"
end

text \<open>
  Adding a \<open>ulg\<close> value \<open>x\<close> (or \<open>3 + x\<close>) to an \<open>off_t\<close> (\<open>long long\<close>), and passing a \<open>long\<close> to an
  \<open>unsigned\<close> parameter, as AutoCorres2 writes them: \<open>ll_val x\<close> is the value in overflow guards,
  \<open>ll3 x\<close> the \<open>off_t\<close> value of \<open>3 + x\<close> and \<open>ll3_val x\<close> its value in guards.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) ll_val :: "ulg \<Rightarrow> int" where "ll_val x \<equiv> uint x"
abbreviation (input) ll3 :: "ulg \<Rightarrow> 64 signed word" where "ll3 x \<equiv> UCAST(addr_bitsize \<rightarrow> 64 signed) (3 + x)"
abbreviation (input) ll3_val :: "ulg \<Rightarrow> int" where "ll3_val x \<equiv> uint (3 + x)"
abbreviation (input) u32_of_long where "u32_of_long x \<equiv> x"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) ll_val :: "ulg \<Rightarrow> int" where "ll_val x \<equiv> sint x"
abbreviation (input) ll3 :: "ulg \<Rightarrow> 64 signed word" where "ll3 x \<equiv> 3 + UCAST(addr_bitsize \<rightarrow> 64 signed) x"
abbreviation (input) ll3_val :: "ulg \<Rightarrow> int" where "ll3_val x \<equiv> sint (3 + UCAST(addr_bitsize \<rightarrow> 64 signed) x)"
abbreviation (input) u32_of_long :: "64 signed word \<Rightarrow> 32 word" where "u32_of_long x \<equiv> SCAST(64 signed \<rightarrow> 32) x"
end

lemma unat_u32_of_ulg:
  fixes x :: ulg
  assumes "unat x < 2 ^ 32"
  shows "unat (u32_of_ulg x :: 32 word) = unat x"
  using assms by (simp add: unat_ucast)

lemma unat_u32_of_long:
  assumes "0 \<le> b" "b < 2 ^ 32"
  shows "unat (u32_of_long (word_of_int b) :: 32 word) = nat b"
proof -
  have e: "(u32_of_long (word_of_int b) :: 32 word) = word_of_int b"
    by (rule word_eqI) (auto simp: bit_simps)
  show ?thesis
    using e assms by (simp add: unat_of_int)
qed

lemma ll_val_eq:
  fixes x :: ulg
  assumes "uint x < 2 ^ 62"
  shows "ll_val x = uint x"
  using assms by (cases "msb x") (simp_all add: sint_eq_uint msb_big word_le_def)

lemma sint_ll3_32:
  fixes x :: "32 word" assumes "uint x < 2 ^ 30"
  shows "sint (UCAST(32 \<rightarrow> 64 signed) (3 + x)) = uint x + 3"
  by (use assms in \<open>simp add: sint_ucast_eq_uint is_down uint_add_lem[THEN iffD1]\<close>)

lemma uint_3_plus_32:
  fixes x :: "32 word" assumes "uint x < 2 ^ 30"
  shows "uint (3 + x) = uint x + 3"
  by (use assms in \<open>simp add: uint_add_lem[THEN iffD1]\<close>)

lemma sint_ll3_64:
  fixes x :: "64 word" assumes "uint x < 2 ^ 30"
  shows "sint (3 + UCAST(64 \<rightarrow> 64 signed) x) = uint x + 3"
proof -
  have e: "UCAST(64 \<rightarrow> 64 signed) x = word_of_int (uint x)"
    by (rule ucast_eq)
  have "3 + UCAST(64 \<rightarrow> 64 signed) x = word_of_int (uint x + 3)"
    unfolding e by (simp only: of_int_add of_int_numeral add.commute)
  moreover have "sint (word_of_int (uint x + 3) :: 64 signed word) = uint x + 3"
    using assms by (intro sint_of_int_eq) (simp_all add: uint_ge_0[THEN order_trans[rotated]])
  ultimately show ?thesis
    by (simp only:)
qed

lemma sint_ll3:
  fixes x :: ulg assumes "uint x < 2 ^ 30"
  shows "sint (ll3 x) = uint x + 3"
  if_architecture_by (ARM, ARM_HYP) (rule sint_ll3_32[OF assms])

lemma sint_ll3:
  fixes x :: ulg assumes "uint x < 2 ^ 30"
  shows "sint (ll3 x) = uint x + 3"
  if_architecture_by (ARM64, RISCV64, X64) (rule sint_ll3_64[OF assms])

lemma ll3_val_eq:
  fixes x :: ulg assumes "uint x < 2 ^ 30"
  shows "ll3_val x = uint x + 3"
  if_architecture_by (ARM, ARM_HYP) (rule uint_3_plus_32[OF assms])

lemma ll3_val_eq:
  fixes x :: ulg assumes "uint x < 2 ^ 30"
  shows "ll3_val x = uint x + 3"
  if_architecture_by (ARM64, RISCV64, X64) (rule sint_ll3_64[OF assms])

lemma ll3_eq:
  fixes x :: ulg assumes "uint x < 2 ^ 30"
  shows "ll3 x = word_of_int (uint x + 3)" "ll3_val x = uint x + 3"
proof -
  have "word_of_int (sint (ll3 x)) = ll3 x"
    by (rule word_sint.Rep_inverse)
  then show "ll3 x = word_of_int (uint x + 3)"
    using sint_ll3[OF assms] by simp
  show "ll3_val x = uint x + 3"
    by (rule ll3_val_eq[OF assms])
qed

text \<open>
  Widening an \<open>unsigned\<close> (\<open>ulg_of_u32\<close>) or an \<open>int\<close> read as \<open>unsigned\<close> (\<open>ulg_of_intw\<close>) to
  \<open>ulg\<close>, and the bounds of the overflow guards of \<open>5 + x\<close> and \<open>block_start - 0x8000\<close> in
  \<open>long\<close> arithmetic, and the value of \<open>(long)x\<close> for an \<open>unsigned x\<close>.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) ulg_of_u32 where "ulg_of_u32 x \<equiv> x"
abbreviation (input) ulg_of_intw where "ulg_of_intw x \<equiv> x"
abbreviation (input) long_max_p6 :: int where "long_max_p6 \<equiv> 2147483653"
abbreviation (input) long_max_m5 :: int where "long_max_m5 \<equiv> 2147483642"
abbreviation (input) slide_lo :: int where "slide_lo \<equiv> 2147450880"
abbreviation (input) slide_hi :: int where "slide_hi \<equiv> 2147516415"
abbreviation (input) long_val_u32 :: "32 word \<Rightarrow> int" where "long_val_u32 x \<equiv> sint x"
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) ulg_of_u32 :: "32 word \<Rightarrow> ulg" where "ulg_of_u32 x \<equiv> UCAST(32 \<rightarrow> addr_bitsize) x"
abbreviation (input) ulg_of_intw :: "32 word \<Rightarrow> ulg" where
  "ulg_of_intw x \<equiv> SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(32 \<rightarrow> 32 signed) x)"
abbreviation (input) long_max_p6 :: int where "long_max_p6 \<equiv> 9223372036854775813"
abbreviation (input) long_max_m5 :: int where "long_max_m5 \<equiv> 9223372036854775802"
abbreviation (input) slide_lo :: int where "slide_lo \<equiv> 9223372036854743040"
abbreviation (input) slide_hi :: int where "slide_hi \<equiv> 9223372036854808575"
abbreviation (input) long_val_u32 :: "32 word \<Rightarrow> int" where "long_val_u32 x \<equiv> uint x"
end

lemma unat_ulg_of_u32: "unat (ulg_of_u32 x :: ulg) = unat (x :: 32 word)"
  using unat_lt2p[of x] by (simp add: unat_ucast)

lemma ulg_of_u32_le_FEFA: "(ulg_of_u32 x \<le> (0xFEFA :: ulg)) = (x \<le> (0xFEFA :: 32 word))"
  using unat_ulg_of_u32[of x] by (simp add: word_le_nat_alt)

text \<open>On 32-bit targets both lemmas are reflexive equations, which would make the simplifier loop.\<close>

if_architecture_context (ARM64, RISCV64, X64)
begin
declare unat_ulg_of_u32 [simp] ulg_of_u32_le_FEFA [simp]
end

lemma scast_wi_64:
  fixes a :: int
  assumes "- 2147483648 \<le> a" "a < 2147483648"
  shows "SCAST(32 signed \<rightarrow> 64) (word_of_int a :: 32 signed word) = (word_of_int a :: 64 word)"
proof -
  have "sint (word_of_int a :: 32 signed word) = a"
    using assms by (intro sint_of_int_eq) simp_all
  then show ?thesis
    by (simp add: scast_eq)
qed

lemma ulg_scast_wi:
  fixes a :: int
  assumes "- 2147483648 \<le> a" "a < 2147483648"
  shows "ulg_scast (word_of_int a) = (word_of_int a :: ulg)"
  if_architecture_by (ARM, ARM_HYP) (rule refl)

lemma ulg_scast_wi:
  fixes a :: int
  assumes "- 2147483648 \<le> a" "a < 2147483648"
  shows "ulg_scast (word_of_int a) = (word_of_int a :: ulg)"
  if_architecture_by (ARM64, RISCV64, X64) (rule scast_wi_64[OF assms])

lemma ulg_scast_wi2:
  fixes a b :: int
  assumes "- 2147483648 \<le> a + b" "a + b < 2147483648"
  shows "ulg_scast (word_of_int a + word_of_int b) = (word_of_int a + word_of_int b :: ulg)"
  using ulg_scast_wi[OF assms] by (simp only: of_int_add)

lemma unat_u32_of_ulg_mod:
  fixes b :: ulg
  assumes "k \<le> 32"
  shows "unat (u32_of_ulg b :: 32 word) mod 2 ^ k = unat b mod 2 ^ k"
proof -
  have d: "(2::nat) ^ k dvd 2 ^ LENGTH(32)"
    by (rule le_imp_power_dvd) (use assms in simp)
  show ?thesis
    by (simp only: unat_ucast mod_mod_cancel[OF d])
qed

lemma ulg_width_LENGTH: "ulg_width = LENGTH(addr_bitsize)"
  by simp

lemma ulg_2p32: "(2::nat) ^ 32 \<le> 2 ^ LENGTH(addr_bitsize)"
  by simp

lemma unat_ucast_ulg [simp]: "unat (UCAST(32 \<rightarrow> addr_bitsize) n) = unat n"
  by (rule unat_ucast_upcast) (simp add: is_up)

lemma ucast_ulg_Suc:
  fixes n :: "32 word"
  assumes "unat n < 2 ^ 32 - 1"
  shows "UCAST(32 \<rightarrow> addr_bitsize) (n + 1) = UCAST(32 \<rightarrow> addr_bitsize) n + 1"
proof -
  have n1: "unat (n + 1) = unat n + 1"
    using assms by (subst unat_add_lem[THEN iffD1]) simp_all
  have "unat (UCAST(32 \<rightarrow> addr_bitsize) n) + unat (1 :: ulg) < 2 ^ LENGTH(addr_bitsize)"
    using assms by simp
  then have "unat (UCAST(32 \<rightarrow> addr_bitsize) n + 1) = unat n + 1"
    by (subst unat_add_lem[THEN iffD1]) simp_all
  with n1 show ?thesis
    by (simp add: word_unat_eq_iff)
qed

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
