theory Bit_Buffer
  imports Gzip.Deflate_Encode
begin

section \<open>The decoder's bit buffer\<close>

text \<open>
  Gzip's decoder keeps the next \<open>bk\<close> unread bits of the compressed stream in \<open>bb\<close>.
  Past the end of the data it reads zero bytes (see (T7) in \<^file>\<open>../../code/gzip_core.c\<close>).
  \<open>pbit cs j\<close> is bit \<open>j\<close> of the bytes \<open>cs\<close> padded with zeros.
\<close>

definition pbit :: "byte list \<Rightarrow> nat \<Rightarrow> bool" where
  "pbit cs j \<longleftrightarrow> j < 8 * length cs \<and> bytes_bits cs ! j"

definition pbits :: "byte list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "pbits cs i n = bits_nat (map (pbit cs) [i..<i + n])"

text \<open>The buffer holds the \<open>k\<close> bits at position \<open>i\<close>.\<close>

definition buf_ok :: "byte list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "buf_ok cs i k v \<longleftrightarrow> v = pbits cs i k"

lemma bits_nat_append: "bits_nat (xs @ ys) = bits_nat xs + 2 ^ length xs * bits_nat ys"
  by (induction xs) (simp_all add: algebra_simps)

lemma bits_nat_less: "bits_nat xs < 2 ^ length xs"
  by (induction xs) auto

lemma pbits_less: "pbits cs i n < 2 ^ n"
  using bits_nat_less[of "map (pbit cs) [i..<i + n]"] by (simp add: pbits_def)

lemma pbits_split: "pbits cs i (m + n) = pbits cs i m + 2 ^ m * pbits cs (i + m) n"
proof -
  have "[i..<i + (m + n)] = [i..<i + m] @ [i + m..<i + m + n]"
    by (metis add.assoc le_add1 upt_add_eq_append)
  then show ?thesis
    by (simp add: pbits_def bits_nat_append)
qed

text \<open>\<open>DUMPBITS(n)\<close>: dropping \<open>n\<close> bits moves the position.\<close>

lemma pbits_div:
  assumes "n \<le> k"
  shows "pbits cs i k div 2 ^ n = pbits cs (i + n) (k - n)"
proof -
  have "pbits cs i k = pbits cs i n + 2 ^ n * pbits cs (i + n) (k - n)"
    using pbits_split[of cs i n "k - n"] assms by simp
  then show ?thesis
    using pbits_less[of cs i n] by simp
qed

text \<open>\<open>b & mask_bits[n]\<close>: the low \<open>n\<close> bits are the next \<open>n\<close> bits.\<close>

lemma pbits_mod:
  assumes "n \<le> k"
  shows "pbits cs i k mod 2 ^ n = pbits cs i n"
proof -
  have "pbits cs i k = pbits cs i n + 2 ^ n * pbits cs (i + n) (k - n)"
    using pbits_split[of cs i n "k - n"] assms by simp
  then show ?thesis
    using pbits_less[of cs i n] by simp
qed

text \<open>\<open>NEEDBITS\<close>: appending the byte at a byte-aligned position \<open>i + k\<close>.\<close>

definition pbyte :: "byte list \<Rightarrow> nat \<Rightarrow> nat" where
  "pbyte cs q = (if q < length cs then unat (cs ! q) else 0)"

lemma bytes_bits_nth:
  "j < 8 * length cs \<Longrightarrow> bytes_bits cs ! j = bit (cs ! (j div 8)) (j mod 8)"
proof (induction cs arbitrary: j)
  case (Cons c cs)
  show ?case
  proof (cases "j < 8")
    case True
    then show ?thesis
      by (simp add: bytes_bits_def byte_bits_def nth_append)
  next
    case False
    then have "bytes_bits (c # cs) ! j = bytes_bits cs ! (j - 8)"
      by (simp add: bytes_bits_def byte_bits_def nth_append)
    moreover have "j div 8 = Suc ((j - 8) div 8)" "j mod 8 = (j - 8) mod 8"
      using False by (simp_all add: le_div_geq le_mod_geq)
    ultimately show ?thesis
      using Cons False by simp
  qed
qed simp

lemma pbits_byte:
  "pbits cs (8 * q) 8 = pbyte cs q"
proof (cases "q < length cs")
  case True
  have "map (pbit cs) [8 * q..<8 * q + 8] = byte_bits (cs ! q)"
  proof (rule nth_equalityI)
    show "length (map (pbit cs) [8 * q..<8 * q + 8]) = length (byte_bits (cs ! q))"
      by (simp add: byte_bits_def)
  next
    fix j assume "j < length (map (pbit cs) [8 * q..<8 * q + 8])"
    then have j8: "j < 8" by simp
    have lt: "8 * q + j < 8 * length cs"
      using True j8 by linarith
    have "(8 * q + j) div 8 = q" "(8 * q + j) mod 8 = j"
      using j8 by simp_all
    then show "map (pbit cs) [8 * q..<8 * q + 8] ! j = byte_bits (cs ! q) ! j"
      using j8 lt bytes_bits_nth[OF lt] by (simp add: pbit_def byte_bits_def)
  qed
  then show ?thesis
    using True by (simp add: pbits_def pbyte_def byte_bits_lsb bits_nat_lsb_bits unat_byte_less)
next
  case False
  then have "map (pbit cs) [8 * q..<8 * q + 8] = replicate 8 False"
    by (intro nth_equalityI) (auto simp: pbit_def)
  moreover have "bits_nat (replicate n False) = 0" for n
    by (induction n) auto
  ultimately show ?thesis
    using False by (simp add: pbits_def pbyte_def)
qed

lemma buf_ok_needbyte:
  assumes "buf_ok cs i k v" "(i + k) mod 8 = 0"
  shows "buf_ok cs i (k + 8) (v + pbyte cs ((i + k) div 8) * 2 ^ k)"
proof -
  have "i + k = 8 * ((i + k) div 8)"
    using div_mult_mod_eq[of "i + k" 8] assms(2) by (simp add: mult.commute)
  then have "pbits cs (i + k) 8 = pbyte cs ((i + k) div 8)"
    by (metis pbits_byte)
  then show ?thesis
    using assms(1) pbits_split[of cs i k 8] by (simp add: buf_ok_def mult.commute)
qed

lemma buf_ok_dump:
  assumes "buf_ok cs i k v" "n \<le> k"
  shows "buf_ok cs (i + n) (k - n) (v div 2 ^ n)"
  using assms pbits_div by (simp add: buf_ok_def)

text \<open>Inside the data, the buffer agrees with the specification's \<open>get_bits\<close>.\<close>

lemma pbits_get_bits:
  assumes "i + n \<le> 8 * length cs"
  shows "get_bits (bytes_bits cs) i n = Some (pbits cs i n, i + n)"
proof -
  have "map (pbit cs) [i..<i + n] = take n (drop i (bytes_bits cs))"
    using assms by (intro nth_equalityI) (auto simp: pbit_def)
  then show ?thesis
    using assms by (simp add: get_bits_def pbits_def)
qed

lemma buf_ok_get_bits:
  assumes "buf_ok cs i k v" "n \<le> k" "i + n \<le> 8 * length cs"
  shows "get_bits (bytes_bits cs) i n = Some (v mod 2 ^ n, i + n)"
  using assms pbits_mod pbits_get_bits by (simp add: buf_ok_def)

section \<open>The encoder's bit buffer\<close>

text \<open>
  \<open>send_bits\<close> keeps \<open>bi_valid\<close> pending bits in \<open>bi_buf\<close>; the bit stream written so far is
  the bits of the output bytes followed by \<open>lsb_bits bi_valid bi_buf\<close>.
\<close>

lemma lsb_bits_add:
  assumes "x < 2 ^ a"
  shows "lsb_bits (a + b) (x + 2 ^ a * y) = lsb_bits a x @ lsb_bits b y"
proof (rule nth_equalityI)
  fix j assume j: "j < length (lsb_bits (a + b) (x + 2 ^ a * y))"
  show "lsb_bits (a + b) (x + 2 ^ a * y) ! j = (lsb_bits a x @ lsb_bits b y) ! j"
  proof (cases "j < a")
    case True
    have "bit (x + 2 ^ a * y) j = bit ((x + 2 ^ a * y) mod 2 ^ a) j"
      using True by (metis bit_take_bit_iff take_bit_eq_mod)
    also have "(x + 2 ^ a * y) mod 2 ^ a = x"
      using assms by simp
    finally show ?thesis
      using True j by (simp add: lsb_bits_def nth_append)
  next
    case False
    have "(x + 2 ^ a * y) div 2 ^ j = (x + 2 ^ a * y) div 2 ^ a div 2 ^ (j - a)"
      using False by (metis div_mult2_eq le_add_diff_inverse not_less power_add)
    also have "(x + 2 ^ a * y) div 2 ^ a = y"
      using assms by simp
    finally have "bit (x + 2 ^ a * y) j = bit y (j - a)"
      by (simp add: bit_iff_odd_drop_bit drop_bit_eq_div)
    then show ?thesis
      using False j by (simp add: lsb_bits_def nth_append)
  qed
qed simp

lemma lsb_bits_mod: "lsb_bits n (v mod 2 ^ n) = lsb_bits n v"
  by (auto simp: lsb_bits_def bit_take_bit_iff simp flip: take_bit_eq_mod)

lemma lsb_bits_take: "m \<le> n \<Longrightarrow> take m (lsb_bits n v) = lsb_bits m v"
  by (simp add: lsb_bits_def take_map)

lemma lsb_bits_drop: "m \<le> n \<Longrightarrow> drop m (lsb_bits n v) = lsb_bits (n - m) (v div 2 ^ m)"
  by (intro nth_equalityI)
    (simp_all add: lsb_bits_def bit_drop_bit_eq ac_simps flip: drop_bit_eq_div)

text \<open>\<open>put_short w\<close> writes the 16 bits of \<open>w\<close>, low byte first.\<close>

lemma bytes_bits_short:
  assumes "w < 2 ^ 16"
  shows "bytes_bits [of_nat (w mod 256), of_nat (w div 256)] = lsb_bits 16 w"
proof -
  have lo: "unat (of_nat (w mod 256) :: byte) = w mod 256"
    by (simp add: unat_of_nat)
  have hi: "unat (of_nat (w div 256) :: byte) = w div 256"
    using assms by (simp add: unat_of_nat less_mult_imp_div_less)
  have "lsb_bits 16 w = lsb_bits (8 + 8) (w mod 2 ^ 8 + 2 ^ 8 * (w div 2 ^ 8))"
    by simp
  also have "\<dots> = lsb_bits 8 (w mod 256) @ lsb_bits 8 (w div 256)"
    by (subst lsb_bits_add) simp_all
  finally show ?thesis
    by (simp add: bytes_bits_def byte_bits_lsb lo hi)
qed

text \<open>The two cases of \<open>send_bits value length\<close>, for \<open>value < 2 ^ length\<close>.\<close>

lemma send_bits_fits:
  assumes "buf < 2 ^ valid" "v < 2 ^ len"
  shows "lsb_bits valid buf @ lsb_bits len v = lsb_bits (valid + len) (buf + 2 ^ valid * v)"
  using lsb_bits_add[OF assms(1)] by simp

lemma send_bits_flush:
  assumes "buf < 2 ^ valid" "v < 2 ^ len" "valid \<le> 16" "16 \<le> valid + len"
  shows "lsb_bits valid buf @ lsb_bits len v =
         lsb_bits 16 ((buf + 2 ^ valid * v) mod 2 ^ 16) @
         lsb_bits (valid + len - 16) (v div 2 ^ (16 - valid))"
proof -
  have "lsb_bits valid buf @ lsb_bits len v = lsb_bits (valid + len) (buf + 2 ^ valid * v)"
    by (rule send_bits_fits[OF assms(1,2)])
  also have "\<dots> = take 16 \<dots> @ drop 16 \<dots>"
    by simp
  also have "take 16 (lsb_bits (valid + len) (buf + 2 ^ valid * v)) =
             lsb_bits 16 ((buf + 2 ^ valid * v) mod 2 ^ 16)"
    using assms(4) lsb_bits_take[of 16 "valid + len"] lsb_bits_mod[of 16 "buf + 2 ^ valid * v"]
    by simp
  also have "drop 16 (lsb_bits (valid + len) (buf + 2 ^ valid * v)) =
             lsb_bits (valid + len - 16) ((buf + 2 ^ valid * v) div 2 ^ 16)"
    using assms(4) by (simp add: lsb_bits_drop)
  also have "(buf + 2 ^ valid * v) div 2 ^ 16 = v div 2 ^ (16 - valid)"
  proof -
    have "(buf + 2 ^ valid * v) div 2 ^ (valid + (16 - valid)) = v div 2 ^ (16 - valid)"
      using assms(1) by (simp add: power_add div_mult2_eq)
    with assms(3) show ?thesis
      by simp
  qed
  finally show ?thesis .
qed

end
