theory Deflate_Encode
  imports Deflate_Huffman
begin

section \<open>Encoding DEFLATE blocks\<close>

text \<open>
  Bit-level encoding of LZ77 tokens with given Huffman codes, and the fact that the
  specification decodes it. This is the abstract counterpart of \<open>compress_block\<close>.
\<close>

subsection \<open>Numbers, least significant bit first\<close>

definition lsb_bits :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "lsb_bits n v = map (bit v) [0..<n]"

lemma length_lsb_bits [simp]: "length (lsb_bits n v) = n"
  by (simp add: lsb_bits_def)

lemma lsb_bits_Suc: "lsb_bits (Suc n) v = odd v # lsb_bits n (v div 2)"
  by (simp add: lsb_bits_def upt_conv_Cons map_Suc_upt[symmetric] bit_Suc bit_0 del: upt_Suc)

lemma bits_nat_lsb_bits: "bits_nat (lsb_bits n v) = v mod 2 ^ n"
proof (induction n arbitrary: v)
  case (Suc n)
  then show ?case
    by (simp add: lsb_bits_Suc mod_mult2_eq) (simp add: mod2_eq_if)
qed (simp add: lsb_bits_def)

lemma get_bits_append:
  assumes "drop i bs = lsb_bits n v @ rest" "v < 2 ^ n" "i \<le> length bs"
  shows "get_bits bs i n = Some (v, i + n)"
proof -
  have "length bs - i = n + length rest"
    using arg_cong[OF assms(1), of length] by simp
  then have "i + n \<le> length bs"
    using assms(3) by linarith
  moreover have "take n (drop i bs) = lsb_bits n v"
    using assms(1) by simp
  ultimately show ?thesis
    using assms(2) by (simp add: get_bits_def bits_nat_lsb_bits)
qed

lemma unat_byte_less: "unat (b :: byte) < 256"
proof -
  have "unat b < 2 ^ LENGTH(8)"
    by (rule unsigned_less)
  then show ?thesis
    by simp
qed

subsection \<open>Length and distance codes\<close>

text \<open>The length code of a match length is the last code whose base does not exceed it.\<close>

definition len_code :: "nat \<Rightarrow> nat" where
  "len_code l = last (filter (\<lambda>c. len_base ! c \<le> l) [0..<29])"

definition dist_code :: "nat \<Rightarrow> nat" where
  "dist_code d = last (filter (\<lambda>c. dist_base ! c \<le> d) [0..<30])"

definition valid_token :: "token \<Rightarrow> bool" where
  "valid_token t = (case t of Lit b \<Rightarrow> True | Copy l d \<Rightarrow> 3 \<le> l \<and> l \<le> 258 \<and> 1 \<le> d \<and> d \<le> 32768)"

text \<open>Facts about the tables, checked by evaluation.\<close>

lemma len_code_table:
  "\<forall>l\<in>set [3..<259]. len_code l < 29 \<and> len_base ! len_code l \<le> l \<and>
     l - len_base ! len_code l < 2 ^ (len_extra ! len_code l)"
  by eval

text \<open>The distances are checked in four ranges, to keep each evaluation short.\<close>

lemma dist_code_table:
  "\<forall>d\<in>set [1..<32769]. dist_code d < 30 \<and> dist_base ! dist_code d \<le> d \<and>
     d - dist_base ! dist_code d < 2 ^ (dist_extra ! dist_code d)"
proof -
  have s: "set [1..<32769] = set [1..<8193] \<union> set [8193..<16385] \<union> set [16385..<24577] \<union> set [24577..<32769]"
    unfolding set_upt by auto
  show ?thesis
    unfolding s ball_Un
    apply (intro conjI)
    subgoal by eval
    subgoal by eval
    subgoal by eval
    subgoal by eval
    done
qed

lemma len_code_props:
  assumes "3 \<le> l" "l \<le> 258"
  shows "len_code l < 29" "len_base ! len_code l \<le> l"
    "l - len_base ! len_code l < 2 ^ (len_extra ! len_code l)"
proof -
  have "l \<in> set [3..<259]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  from bspec[OF len_code_table this]
  show "len_code l < 29" "len_base ! len_code l \<le> l"
    "l - len_base ! len_code l < 2 ^ (len_extra ! len_code l)"
    by auto
qed

lemma dist_code_props:
  assumes "1 \<le> d" "d \<le> 32768"
  shows "dist_code d < 30" "dist_base ! dist_code d \<le> d"
    "d - dist_base ! dist_code d < 2 ^ (dist_extra ! dist_code d)"
proof -
  have "d \<in> set [1..<32769]"
    by (simp only: set_upt atLeastLessThan_iff) (use assms in linarith)
  from bspec[OF dist_code_table this]
  show "dist_code d < 30" "dist_base ! dist_code d \<le> d"
    "d - dist_base ! dist_code d < 2 ^ (dist_extra ! dist_code d)"
    by auto
qed

subsection \<open>Encoding of tokens and blocks\<close>

definition enc_token :: "nat list \<Rightarrow> nat list \<Rightarrow> token \<Rightarrow> bool list" where
  "enc_token lt dt t = (case t of
     Lit b \<Rightarrow> code_bits lt (unat b)
   | Copy l d \<Rightarrow>
       code_bits lt (257 + len_code l) @ lsb_bits (len_extra ! len_code l) (l - len_base ! len_code l) @
       code_bits dt (dist_code d) @ lsb_bits (dist_extra ! dist_code d) (d - dist_base ! dist_code d))"

definition enc_codes :: "nat list \<Rightarrow> nat list \<Rightarrow> token list \<Rightarrow> bool list" where
  "enc_codes lt dt ts = concat (map (enc_token lt dt) ts) @ code_bits lt 256"

text \<open>The codes can encode a token if all symbols it needs have a code.\<close>

definition codes_cover :: "nat list \<Rightarrow> nat list \<Rightarrow> token \<Rightarrow> bool" where
  "codes_cover lt dt t = (case t of
     Lit b \<Rightarrow> lt ! unat b \<noteq> 0
   | Copy l d \<Rightarrow> 257 + len_code l < length lt \<and> lt ! (257 + len_code l) \<noteq> 0 \<and>
       dist_code d < length dt \<and> dt ! dist_code d \<noteq> 0)"

lemma drop_nonempty_le: "drop i bs = xs \<Longrightarrow> xs \<noteq> [] \<Longrightarrow> i \<le> length bs"
  by (metis drop_all nat_le_linear)

lemma drop_append_split: "drop i bs = xs @ ys \<Longrightarrow> drop (i + length xs) bs = ys"
  by (metis add.commute append_eq_conv_conj drop_drop)

theorem inflate_codes_enc:
  assumes "kraft_ok lt" "kraft_ok dt" "257 \<le> length lt" "lt ! 256 \<noteq> 0"
    and "\<forall>t\<in>set ts. valid_token t \<and> codes_cover lt dt t"
    and "drop i bs = enc_codes lt dt ts @ rest"
  shows "inflate_codes lt dt bs i = Some (ts, i + length (enc_codes lt dt ts))"
  using assms(5,6)
proof (induction ts arbitrary: i)
  case Nil
  then have "drop i bs = code_bits lt 256 @ rest"
    by (simp add: enc_codes_def)
  then have "decode_sym lt bs i = Some (256, i + lt ! 256)"
    using decode_sym_code_bits[OF assms(1)] assms(3,4) by simp
  then show ?case
    by (subst inflate_codes.simps) (simp add: enc_codes_def code_bits_def)
next
  case (Cons t ts)
  have t: "valid_token t" "codes_cover lt dt t"
    using Cons.prems(1) by auto
  have IH: "inflate_codes lt dt bs (i + length (enc_token lt dt t)) =
            Some (ts, i + length (enc_token lt dt t) + length (enc_codes lt dt ts))"
  proof (rule Cons.IH)
    show "drop (i + length (enc_token lt dt t)) bs = enc_codes lt dt ts @ rest"
      using drop_append_split[of i bs "enc_token lt dt t"] Cons.prems(2) by (simp add: enc_codes_def)
  qed (use Cons.prems in auto)
  show ?case
  proof (cases t)
    case (Lit b)
    have lt_b: "unat b < length lt"
      using assms(3) unat_byte_less[of b] by linarith
    have "drop i bs = code_bits lt (unat b) @ (enc_codes lt dt ts @ rest)"
      using Cons.prems(2) Lit by (simp add: enc_codes_def enc_token_def)
    then have "decode_sym lt bs i = Some (unat b, i + lt ! unat b)"
      using decode_sym_code_bits[OF assms(1) lt_b] t Lit by (simp add: codes_cover_def)
    moreover have "unat b < 256"
      by (rule unat_byte_less)
    ultimately show ?thesis
      using IH Lit
      by (subst inflate_codes.simps) (simp add: enc_codes_def enc_token_def code_bits_def)
  next
    case (Copy l d)
    let ?lc = "len_code l" and ?dc = "dist_code d"
    have l: "3 \<le> l" "l \<le> 258" and d: "1 \<le> d" "d \<le> 32768"
      using t Copy by (auto simp: valid_token_def)
    note lp = len_code_props[OF l] and dp = dist_code_props[OF d]
    have cov: "257 + ?lc < length lt" "lt ! (257 + ?lc) \<noteq> 0" "?dc < length dt" "dt ! ?dc \<noteq> 0"
      using t Copy by (auto simp: codes_cover_def)
    define A where "A = code_bits lt (257 + ?lc)"
    define B where "B = lsb_bits (len_extra ! ?lc) (l - len_base ! ?lc)"
    define C where "C = code_bits dt ?dc"
    define D where "D = lsb_bits (dist_extra ! ?dc) (d - dist_base ! ?dc)"
    define R where "R = enc_codes lt dt ts @ rest"
    have enc: "enc_token lt dt t = A @ B @ C @ D"
      by (simp add: Copy enc_token_def A_def B_def C_def D_def)
    have s0: "drop i bs = A @ B @ C @ D @ R"
      using Cons.prems(2) enc by (simp add: enc_codes_def R_def)
    have lA: "length A = lt ! (257 + ?lc)" and lC: "length C = dt ! ?dc"
      by (simp_all add: A_def C_def code_bits_def)
    have s1: "drop (i + length A) bs = B @ C @ D @ R"
      using drop_append_split[OF s0] .
    have s2: "drop (i + length A + length B) bs = C @ D @ R"
      using drop_append_split[OF s1] by simp
    have s3: "drop (i + length A + length B + length C) bs = D @ R"
      using drop_append_split[OF s2] by simp
    have dA: "decode_sym lt bs i = Some (257 + ?lc, i + length A)"
      using decode_sym_code_bits[OF assms(1) cov(1,2)] s0 lA by (simp add: A_def)
    have gB: "get_bits bs (i + length A) (len_extra ! ?lc) = Some (l - len_base ! ?lc, i + length A + length B)"
    proof -
      have "C \<noteq> []" using cov(4) lC by auto
      then have "i + length A \<le> length bs" using drop_nonempty_le[OF s1] by simp
      then show ?thesis using get_bits_append[OF s1[unfolded B_def]] lp(3) by (simp add: B_def)
    qed
    have dC: "decode_sym dt bs (i + length A + length B) = Some (?dc, i + length A + length B + length C)"
      using decode_sym_code_bits[OF assms(2) cov(3,4)] s2 lC by (simp add: C_def)
    have gD: "get_bits bs (i + length A + length B + length C) (dist_extra ! ?dc) =
              Some (d - dist_base ! ?dc, i + length A + length B + length C + length D)"
    proof -
      have "R \<noteq> []" by (simp add: R_def enc_codes_def code_bits_def assms(4))
      then have "i + length A + length B + length C \<le> length bs" using drop_nonempty_le[OF s3] by simp
      then show ?thesis using get_bits_append[OF s3[unfolded D_def]] dp(3) by (simp add: D_def)
    qed
    have IH': "inflate_codes lt dt bs (i + length A + length B + length C + length D) =
               Some (ts, i + length A + length B + length C + length D + length (enc_codes lt dt ts))"
      using IH enc by (simp add: add.assoc)
    show ?thesis
      using dA gB dC gD IH' lp(1,2) dp(1,2) Copy enc
      by (subst inflate_codes.simps) (simp add: enc_codes_def add.assoc)
  qed
qed

subsection \<open>LZ77 copies\<close>

lemma lz_copy_append_match:
  assumes "0 < d" "d \<le> length out"
    and "\<And>k. k < n \<Longrightarrow> ys ! k = (out @ ys) ! (length out - d + k)"
    and "length ys = n"
  shows "lz_copy n d out = out @ ys"
  using assms
proof (induction n arbitrary: out ys)
  case 0
  then show ?case by simp
next
  case (Suc n)
  obtain y ys' where ys: "ys = y # ys'"
    using Suc.prems(4) by (cases ys) auto
  have y: "y = out ! (length out - d)"
  proof -
    have "length out - d < length out"
      using Suc.prems(1,2) by simp
    then show ?thesis
      using Suc.prems(3)[of 0] ys by (simp add: nth_append)
  qed
  have "lz_copy n d (out @ [y]) = (out @ [y]) @ ys'"
  proof (rule Suc.IH)
    show "k < n \<Longrightarrow> ys' ! k = ((out @ [y]) @ ys') ! (length (out @ [y]) - d + k)" for k
      using Suc.prems(1,2) Suc.prems(3)[of "Suc k"] ys by (simp add: Suc_diff_le)
  qed (use Suc.prems ys in auto)
  then show ?case
    using y ys by simp
qed

text \<open>A match in the input: the \<open>n\<close> bytes at \<open>p\<close> equal those at \<open>p - d\<close>.\<close>

theorem lz_copy_take:
  assumes "0 < d" "d \<le> p" "p + n \<le> length xs"
    and "\<And>k. k < n \<Longrightarrow> xs ! (p + k) = xs ! (p - d + k)"
  shows "lz_copy n d (take p xs) = take (p + n) xs"
proof -
  have "take (p + n) xs = take p xs @ take n (drop p xs)"
    by (simp add: take_add)
  moreover have "lz_copy n d (take p xs) = take p xs @ take n (drop p xs)"
  proof (rule lz_copy_append_match)
    show "take n (drop p xs) ! k = (take p xs @ take n (drop p xs)) ! (length (take p xs) - d + k)"
      if "k < n" for k
    proof -
      have "(take p xs @ take n (drop p xs)) = take (p + n) xs"
        by (simp add: take_add)
      with that assms show ?thesis
        by (simp add: min_def)
    qed
  qed (use assms in auto)
  ultimately show ?thesis
    by simp
qed

subsection \<open>Stored blocks\<close>

lemma byte_bits_lsb: "byte_bits b = lsb_bits 8 (unat b)"
  by (simp add: byte_bits_def lsb_bits_def bit_unsigned_iff)

lemma bits_nat_byte_bits: "of_nat (bits_nat (byte_bits b)) = b"
  by (simp add: byte_bits_lsb bits_nat_lsb_bits unat_byte_less[of b, simplified])

lemma length_bytes_bits [simp]: "length (bytes_bits xs) = 8 * length xs"
  by (induction xs) (simp_all add: bytes_bits_def byte_bits_def)

lemma get_bytes_bytes_bits:
  assumes "drop i bs = bytes_bits xs @ rest" "i \<le> length bs"
  shows "get_bytes bs i (length xs) = Some (xs, i + 8 * length xs)"
proof -
  have len: "i + 8 * length xs \<le> length bs"
    using arg_cong[OF assms(1), of length] assms(2) by simp
  have "take 8 (drop (i + 8 * k) bs) = byte_bits (xs ! k)" if "k < length xs" for k
  proof -
    have "drop (i + 8 * k) bs = drop (8 * k) (bytes_bits xs @ rest)"
      using assms(1) by (metis add.commute drop_drop)
    also have "\<dots> = bytes_bits (drop k xs) @ rest"
    proof -
      have "bytes_bits xs = bytes_bits (take k xs) @ bytes_bits (drop k xs)"
        by (metis append_take_drop_id bytes_bits_def concat_append map_append)
      then show ?thesis
        using that by simp
    qed
    also have "bytes_bits (drop k xs) = byte_bits (xs ! k) @ bytes_bits (drop (Suc k) xs)"
      using that by (simp add: bytes_bits_def Cons_nth_drop_Suc[symmetric])
    finally show ?thesis
      by (simp add: byte_bits_def)
  qed
  then have "map (\<lambda>k. of_nat (bits_nat (take 8 (drop (i + 8 * k) bs))) :: byte) [0..<length xs] = xs"
    by (intro nth_equalityI) (simp_all add: bits_nat_byte_bits)
  with len show ?thesis
    by (simp add: get_bytes_def)
qed

text \<open>A stored block after its 3 header bits: padding to a byte boundary, LEN, NLEN, data.\<close>

definition enc_stored :: "nat \<Rightarrow> byte list \<Rightarrow> bool list" where
  "enc_stored i xs = replicate ((i + 7) div 8 * 8 - i) False @
     lsb_bits 16 (length xs) @ lsb_bits 16 (65535 - length xs) @ bytes_bits xs"

theorem inflate_stored_enc:
  assumes "length xs < 65536" "drop i bs = enc_stored i xs @ rest" "i \<le> length bs"
  shows "inflate_stored bs i = Some (map Lit xs, i + length (enc_stored i xs))"
proof -
  let ?p = "(i + 7) div 8 * 8 - i" and ?n = "length xs"
  have "(i + 7) div 8 * 8 = (i + 7) - (i + 7) mod 8"
    by (simp add: minus_mod_eq_div_mult)
  moreover have "(i + 7) mod 8 < 8"
    by simp
  ultimately have ip: "(i + 7) div 8 * 8 = i + ?p"
    by linarith
  have s0: "drop i bs = replicate ?p False @ lsb_bits 16 ?n @ lsb_bits 16 (65535 - ?n) @ bytes_bits xs @ rest"
    using assms(2) by (simp add: enc_stored_def)
  have s1: "drop (i + ?p) bs = lsb_bits 16 ?n @ lsb_bits 16 (65535 - ?n) @ bytes_bits xs @ rest"
    using drop_append_split[OF s0] by simp
  have s2: "drop (i + ?p + 16) bs = lsb_bits 16 (65535 - ?n) @ bytes_bits xs @ rest"
    using drop_append_split[OF s1] by simp
  have s3: "drop (i + ?p + 32) bs = bytes_bits xs @ rest"
    using drop_append_split[OF s2] by (simp add: ac_simps)
  have "16 \<le> length (drop (i + ?p + 16) bs)"
    using s2 by simp
  then have le3: "i + ?p + 32 \<le> length bs"
    by simp
  then have le1: "i + ?p \<le> length bs" and le2: "i + ?p + 16 \<le> length bs"
    by simp_all
  have g1: "get_bits bs (i + ?p) 16 = Some (?n, i + ?p + 16)"
    using get_bits_append[OF s1 _ le1] assms(1) by simp
  have g2: "get_bits bs (i + ?p + 16) 16 = Some (65535 - ?n, i + ?p + 32)"
    using get_bits_append[OF s2 _ le2] by simp
  have g3: "get_bytes bs (i + ?p + 32) ?n = Some (xs, i + ?p + 32 + 8 * ?n)"
    using get_bytes_bytes_bits[OF s3 le3] .
  show ?thesis
    using g1 g2 g3 ip by (simp add: inflate_stored_def enc_stored_def add.assoc)
qed

subsection \<open>Code lengths of dynamic blocks\<close>

text \<open>
  An item \<open>(s, r)\<close> is a code length symbol \<open>s\<close> with the value \<open>r\<close> of its extra bits.
  \<open>expand l items\<close> are the code lengths it stands for, where \<open>l\<close> is the previous length.
\<close>

type_synonym item = "nat \<times> nat"

fun item_extra :: "nat \<Rightarrow> nat" where
  "item_extra s = (if s = 16 then 2 else if s = 17 then 3 else if s = 18 then 7 else 0)"

definition item_bits :: "nat list \<Rightarrow> item \<Rightarrow> bool list" where
  "item_bits bt it = code_bits bt (fst it) @ lsb_bits (item_extra (fst it)) (snd it)"

definition valid_item :: "nat list \<Rightarrow> item \<Rightarrow> bool" where
  "valid_item bt it \<longleftrightarrow> fst it < 19 \<and> bt ! fst it \<noteq> 0 \<and> snd it < 2 ^ item_extra (fst it)"

fun expand :: "nat \<Rightarrow> item list \<Rightarrow> nat list" where
  "expand l [] = []"
| "expand l ((s, r) # its) =
     (if s < 16 then s # expand s its
      else if s = 16 then replicate (3 + r) l @ expand l its
      else if s = 17 then replicate (3 + r) 0 @ expand 0 its
      else replicate (11 + r) 0 @ expand 0 its)"

theorem read_lens_items:
  assumes "kraft_ok bt" "length bt = 19"
    and "\<forall>it\<in>set its. valid_item bt it"
    and "length acc + length (expand l its) = n"
    and "drop i bs = concat (map (item_bits bt) its) @ rest" "i \<le> length bs"
  shows "read_lens bt n bs i l acc = Some (acc @ expand l its, i + length (concat (map (item_bits bt) its)))"
  using assms(3-6)
proof (induction its arbitrary: i l acc)
  case Nil
  then show ?case
    by (subst read_lens.simps) simp
next
  case (Cons it its)
  obtain s r where it: "it = (s, r)" by fastforce
  have v: "s < 19" "bt ! s \<noteq> 0" "r < 2 ^ item_extra s"
    using Cons.prems(1) it by (auto simp: valid_item_def)
  define C where "C = code_bits bt s"
  define E where "E = lsb_bits (item_extra s) r"
  define R where "R = concat (map (item_bits bt) its) @ rest"
  have "item_bits bt it = C @ E"
    by (simp add: it item_bits_def C_def E_def)
  then have s0: "drop i bs = C @ E @ R"
    using Cons.prems(3) by (simp add: R_def)
  have lC: "length C = bt ! s"
    by (simp add: C_def code_bits_def)
  have dec: "decode_sym bt bs i = Some (s, i + length C)"
    using decode_sym_code_bits[OF assms(1)] v assms(2) s0 lC by (simp add: C_def)
  have s1: "drop (i + length C) bs = E @ R"
    using drop_append_split[OF s0] .
  have lens: "length bs - i = length C + length E + length R"
    using arg_cong[OF s0, of length] by simp
  then have le1: "i + length C \<le> length bs" and le2: "i + length C + length E \<le> length bs"
    using Cons.prems(4) by linarith+
  have get: "get_bits bs (i + length C) (item_extra s) = Some (r, i + length C + length E)"
    using get_bits_append[OF s1[unfolded E_def] v(3) le1] by (simp add: E_def)
  have s2: "drop (i + length C + length E) bs = R"
    using drop_append_split[OF s1] by simp
  have len: "length (it # its) \<noteq> 0" by simp
  have short: "length acc < n"
    using Cons.prems(2) it by (auto split: if_splits)
  have total: "length (concat (map (item_bits bt) (it # its))) = length C + length E + length (concat (map (item_bits bt) its))"
    using \<open>item_bits bt it = C @ E\<close> by simp
  show ?case
  proof (cases "s < 16")
    case True
    have r0: "r = 0" using v(3) True by simp
    have IH: "read_lens bt n bs (i + length C) s (acc @ [s]) =
              Some ((acc @ [s]) @ expand s its, i + length C + length (concat (map (item_bits bt) its)))"
      using Cons.IH[where i = "i + length C" and l = s and acc = "acc @ [s]"] Cons.prems(1,2) s2 le2 True it r0
      by (simp add: E_def R_def lsb_bits_def)
    show ?thesis
      using short dec IH True it r0 total
      by (subst read_lens.simps) (simp add: E_def lsb_bits_def)
  next
    case False
    let ?k = "if s = 16 then 3 + r else if s = 17 then 3 + r else 11 + r"
    let ?x = "if s = 16 then l else 0"
    have exp: "expand l (it # its) = replicate ?k ?x @ expand ?x its"
      using False it by auto
    have IH: "read_lens bt n bs (i + length C + length E) ?x (acc @ replicate ?k ?x) =
              Some ((acc @ replicate ?k ?x) @ expand ?x its,
                    i + length C + length E + length (concat (map (item_bits bt) its)))"
      using Cons.IH[where i = "i + length C + length E" and l = ?x and acc = "acc @ replicate ?k ?x"] Cons.prems(1,2) s2 le2 exp
      by (simp add: R_def)
    have fits: "\<not> n < length acc + ?k"
      using Cons.prems(2) exp by simp
    show ?thesis
      using short dec get IH False it fits exp total v(1)
      by (subst read_lens.simps) (auto simp: add.assoc)
  qed
qed

end
