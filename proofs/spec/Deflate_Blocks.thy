theory Deflate_Blocks
  imports Deflate_Encode
begin

section \<open>Encoding whole DEFLATE streams\<close>

text \<open>
  The encoder side of the specification: the bits of a sequence of blocks, and the theorem that
  @{const inflate_blocks} decodes them. This is the target of Gzip's \<open>flush_block\<close>.
\<close>

subsection \<open>Fixed codes\<close>

lemma fixed_lit_nth_ne: "k < 288 \<Longrightarrow> fixed_lit_lens ! k \<noteq> 0"
  by (simp add: fixed_lit_lens_def nth_append)

lemma fixed_dist_nth_ne: "k < 30 \<Longrightarrow> fixed_dist_lens ! k \<noteq> 0"
  by (simp add: fixed_dist_lens_def)

lemma length_fixed: "length fixed_lit_lens = 288" "length fixed_dist_lens = 30"
  by (simp_all add: fixed_lit_lens_def fixed_dist_lens_def)

lemma fixed_lit_kraft: "kraft_ok fixed_lit_lens"
  by (rule kraft_okI[of _ 9])
    (simp_all add: fixed_lit_lens_def kraft_def sum_list_replicate)

lemma fixed_dist_kraft: "kraft_ok fixed_dist_lens"
  by (rule kraft_okI[of _ 5])
    (simp_all add: fixed_dist_lens_def kraft_def sum_list_replicate)

lemma fixed_cover: "valid_token t \<Longrightarrow> codes_cover fixed_lit_lens fixed_dist_lens t"
proof (cases t)
  case (Lit b)
  then show ?thesis
    using fixed_lit_nth_ne[of "unat b"] unat_byte_less[of b] by (simp add: codes_cover_def)
next
  case (Copy l d)
  assume v: "valid_token t"
  then have l: "3 \<le> l" "l \<le> 258" and d: "1 \<le> d" "d \<le> 32768"
    using Copy by (simp_all add: valid_token_def)
  have "len_code l < 29" "dist_code d < 30"
    using len_code_props[OF l] dist_code_props[OF d] by simp_all
  then show ?thesis
    using Copy fixed_lit_nth_ne[of "257 + len_code l"] fixed_dist_nth_ne[of "dist_code d"] length_fixed
    by (simp add: codes_cover_def)
qed

subsection \<open>The code length order\<close>

lemma border_set: "set border = {0..<19}"
  by eval

lemma border_facts: "length border = 19" "distinct border"
  by (simp_all add: border_def)

lemma bl_lens_cl:
  assumes bt: "length bt = 19" and ncl: "ncl \<le> 19"
    and z: "\<forall>k. ncl \<le> k \<longrightarrow> k < 19 \<longrightarrow> bt ! (border ! k) = 0"
  shows "bl_lens (map (\<lambda>k. bt ! (border ! k)) [0..<ncl]) = bt"
proof (rule nth_equalityI)
  show "length (bl_lens (map (\<lambda>k. bt ! (border ! k)) [0..<ncl])) = length bt"
    using bt by (simp add: bl_lens_def)
  fix x assume "x < length (bl_lens (map (\<lambda>k. bt ! (border ! k)) [0..<ncl]))"
  then have x: "x < 19"
    by (simp add: bl_lens_def)
  then have "x \<in> set border"
    using border_set by simp
  then obtain k where k: "k < 19" "border ! k = x"
    using border_facts(1) by (auto simp: in_set_conv_nth)
  have eq: "border ! j = x \<longleftrightarrow> j = k" if "j < 19" for j
    using border_facts that k by (auto simp: nth_eq_iff_index_eq)
  show "bl_lens (map (\<lambda>k. bt ! (border ! k)) [0..<ncl]) ! x = bt ! x"
  proof (cases "k < ncl")
    case True
    have "find (\<lambda>j. border ! j = x) [0..<ncl] = Some k"
      unfolding find_Some_iff using True eq ncl by (intro exI[of _ k]) auto
    then show ?thesis
      using x True k by (simp add: bl_lens_def)
  next
    case False
    have fN: "find (\<lambda>j. border ! j = x) [0..<ncl] = None"
      unfolding find_None_iff using False eq ncl by auto
    have "bt ! x = 0"
      using z False k by auto
    then show ?thesis
      using x fN by (simp add: bl_lens_def)
  qed
qed

subsection \<open>Dynamic block headers\<close>

definition cl_bits :: "nat list \<Rightarrow> nat \<Rightarrow> bool list" where
  "cl_bits bt ncl = concat (map (\<lambda>k. lsb_bits 3 (bt ! (border ! k))) [0..<ncl])"

lemma get_bits_list_concat:
  assumes "drop i bs = concat (map (\<lambda>k. lsb_bits w (f k)) ks) @ rest" "i \<le> length bs"
    and "\<forall>k\<in>set ks. f k < 2 ^ w"
  shows "get_bits_list bs i w (length ks) = Some (map f ks, i + w * length ks)"
  using assms
proof (induction ks arbitrary: i)
  case Nil
  then show ?case by simp
next
  case (Cons k ks)
  have d0: "drop i bs = lsb_bits w (f k) @ (concat (map (\<lambda>k. lsb_bits w (f k)) ks) @ rest)"
    using Cons.prems(1) by simp
  have g: "get_bits bs i w = Some (f k, i + w)"
    using get_bits_append[OF d0] Cons.prems(2,3) by simp
  have d1: "drop (i + w) bs = concat (map (\<lambda>k. lsb_bits w (f k)) ks) @ rest"
    using drop_append_split[OF d0] by simp
  have "i + w \<le> length bs"
    using arg_cong[OF d0, of length] Cons.prems(2) by simp
  then have IH: "get_bits_list bs (i + w) w (length ks) = Some (map f ks, i + w + w * length ks)"
    using Cons.IH[OF d1] Cons.prems(3) by simp
  show ?case
    using g IH by (simp add: algebra_simps)
qed

definition dyn_bits :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> item list \<Rightarrow> bool list" where
  "dyn_bits ncl bt lt dt its = lsb_bits 5 (length lt - 257) @ lsb_bits 5 (length dt - 1) @
     lsb_bits 4 (ncl - 4) @ cl_bits bt ncl @ concat (map (item_bits bt) its)"

definition valid_dyn :: "nat \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> item list \<Rightarrow> token list \<Rightarrow> bool" where
  "valid_dyn ncl bt lt dt its ts \<longleftrightarrow> 4 \<le> ncl \<and> ncl \<le> 19 \<and> length bt = 19 \<and>
     (\<forall>k. ncl \<le> k \<longrightarrow> k < 19 \<longrightarrow> bt ! (border ! k) = 0) \<and> (\<forall>x\<in>set bt. x < 8) \<and> huft_ok bt \<and>
     257 \<le> length lt \<and> length lt \<le> 286 \<and> 1 \<le> length dt \<and> length dt \<le> 30 \<and>
     huft_ok lt \<and> huft_ok dt \<and> (\<forall>it\<in>set its. valid_item bt it) \<and> expand 0 its = lt @ dt \<and>
     lt ! 256 \<noteq> 0 \<and> (\<forall>t\<in>set ts. valid_token t \<and> codes_cover lt dt t)"

theorem inflate_dynamic_enc:
  assumes v: "valid_dyn ncl bt lt dt its ts"
    and d: "drop i bs = dyn_bits ncl bt lt dt its @ enc_codes lt dt ts @ rest" and i: "i \<le> length bs"
  shows "inflate_dynamic bs i = Some (ts, i + length (dyn_bits ncl bt lt dt its) + length (enc_codes lt dt ts))"
proof -
  have v1: "4 \<le> ncl" "ncl \<le> 19" "length bt = 19" "\<forall>k. ncl \<le> k \<longrightarrow> k < 19 \<longrightarrow> bt ! (border ! k) = 0"
    "\<forall>x\<in>set bt. x < 8" "huft_ok bt" "257 \<le> length lt" "length lt \<le> 286" "1 \<le> length dt" "length dt \<le> 30"
    "huft_ok lt" "huft_ok dt" "\<forall>it\<in>set its. valid_item bt it" "expand 0 its = lt @ dt" "lt ! 256 \<noteq> 0"
    "\<forall>t\<in>set ts. valid_token t \<and> codes_cover lt dt t"
    using v unfolding valid_dyn_def by simp_all
  define I where "I = concat (map (item_bits bt) its)"
  define E where "E = enc_codes lt dt ts"
  have d0: "drop i bs = lsb_bits 5 (length lt - 257) @ (lsb_bits 5 (length dt - 1) @ lsb_bits 4 (ncl - 4) @
      cl_bits bt ncl @ I @ E @ rest)"
    using d by (simp add: dyn_bits_def I_def E_def)
  have g1: "get_bits bs i 5 = Some (length lt - 257, i + 5)"
    using get_bits_append[OF d0 _ i] v1(7,8) by simp
  have d1: "drop (i + 5) bs = lsb_bits 5 (length dt - 1) @ (lsb_bits 4 (ncl - 4) @ cl_bits bt ncl @ I @ E @ rest)"
    using drop_append_split[OF d0] by simp
  have l1: "i + 5 \<le> length bs"
    using arg_cong[OF d0, of length] i by simp
  have g2: "get_bits bs (i + 5) 5 = Some (length dt - 1, i + 10)"
    using get_bits_append[OF d1 _ l1] v1(9,10) by simp
  have d2: "drop (i + 10) bs = lsb_bits 4 (ncl - 4) @ (cl_bits bt ncl @ I @ E @ rest)"
    using drop_append_split[OF d1] by (simp add: add.assoc)
  have l2: "i + 10 \<le> length bs"
    using arg_cong[OF d1, of length] l1 by simp
  have g3: "get_bits bs (i + 10) 4 = Some (ncl - 4, i + 14)"
    using get_bits_append[OF d2 _ l2] v1(1,2) by simp
  have d3: "drop (i + 14) bs = concat (map (\<lambda>k. lsb_bits 3 (bt ! (border ! k))) [0..<ncl]) @ (I @ E @ rest)"
    using drop_append_split[OF d2] by (simp add: add.assoc cl_bits_def)
  have l3: "i + 14 \<le> length bs"
    using arg_cong[OF d2, of length] l2 by simp
  have c8: "\<forall>k\<in>set [0..<ncl]. bt ! (border ! k) < 2 ^ 3"
  proof
    fix k assume "k \<in> set [0..<ncl]"
    then have "k < 19"
      using v1(2) by simp
    then have "border ! k < 19"
      using border_set border_facts(1) nth_mem[of k border] by auto
    then show "bt ! (border ! k) < 2 ^ 3"
      using v1(3,5) nth_mem[of "border ! k" bt] by auto
  qed
  have g4: "get_bits_list bs (i + 14) 3 ncl = Some (map (\<lambda>k. bt ! (border ! k)) [0..<ncl], i + 14 + 3 * ncl)"
    using get_bits_list_concat[OF d3 l3 c8] by simp
  have bl: "bl_lens (map (\<lambda>k. bt ! (border ! k)) [0..<ncl]) = bt"
    by (rule bl_lens_cl[OF v1(3,2,4)])
  define p4 where "p4 = i + 14 + 3 * ncl"
  have d4: "drop p4 bs = I @ E @ rest"
    using drop_append_split[OF d3] unfolding p4_def by (simp add: length_concat comp_def sum_list_triv mult.commute)
  have l4: "p4 \<le> length bs"
    using arg_cong[OF d3, of length] l3 unfolding p4_def by (simp add: length_concat comp_def sum_list_triv)
  have nn: "length lt - 257 + 257 + (length dt - 1 + 1) = length lt + length dt"
    using v1(7,9) by simp
  have rl: "read_lens bt (length lt + length dt) bs p4 0 [] = Some ([] @ expand 0 its, p4 + length I)"
    unfolding I_def
    by (rule read_lens_items[OF huft_ok_kraft_ok[OF v1(6)] v1(3,13)]) (use v1(14) d4 l4 in \<open>simp_all add: I_def\<close>)
  have d5: "drop (p4 + length I) bs = E @ rest"
    using drop_append_split[OF d4] by simp
  have ic: "inflate_codes lt dt bs (p4 + length I) = Some (ts, p4 + length I + length E)"
    unfolding E_def
    by (rule inflate_codes_enc[OF huft_ok_kraft_ok[OF v1(11)] huft_ok_kraft_ok[OF v1(12)] v1(7,15,16)])
      (use d5 in \<open>simp add: E_def\<close>)
  have tk: "take (length lt) (lt @ dt) = lt" "drop (length lt) (lt @ dt) = dt"
    by simp_all
  have g4': "get_bits_list bs (i + 14) 3 ncl = Some (map (\<lambda>k. bt ! (border ! k)) [0..<ncl], p4)"
    using g4 unfolding p4_def .
  have len: "i + length (dyn_bits ncl bt lt dt its) = p4 + length I"
    by (simp add: dyn_bits_def cl_bits_def I_def length_concat comp_def sum_list_triv p4_def)
  have ee: "4 + (ncl - 4) = ncl" "257 + (length lt - 257) = length lt" "Suc (length dt - Suc 0) = length dt"
    using v1(1,7,9) by simp_all
  show ?thesis
    unfolding inflate_dynamic_def
    using g1 g2 g3 g4' bl rl ic v1(6,7,8,9,10,11,12,14) len
    by (simp add: Let_def E_def add.assoc ee) arith
qed

subsection \<open>Blocks\<close>

datatype blk = Stored "byte list" | Fixed "token list"
  | Dyn nat "nat list" "nat list" "nat list" "item list" "token list"

fun blk_type :: "blk \<Rightarrow> nat" where
  "blk_type (Stored xs) = 0"
| "blk_type (Fixed ts) = 1"
| "blk_type (Dyn ncl bt lt dt its ts) = 2"

fun blk_body :: "nat \<Rightarrow> blk \<Rightarrow> bool list" where
  "blk_body i (Stored xs) = enc_stored i xs"
| "blk_body i (Fixed ts) = enc_codes fixed_lit_lens fixed_dist_lens ts"
| "blk_body i (Dyn ncl bt lt dt its ts) = dyn_bits ncl bt lt dt its @ enc_codes lt dt ts"

fun blk_toks :: "blk \<Rightarrow> token list" where
  "blk_toks (Stored xs) = map Lit xs"
| "blk_toks (Fixed ts) = ts"
| "blk_toks (Dyn ncl bt lt dt its ts) = ts"

fun blk_ok :: "blk \<Rightarrow> bool" where
  "blk_ok (Stored xs) \<longleftrightarrow> length xs < 65536"
| "blk_ok (Fixed ts) \<longleftrightarrow> (\<forall>t\<in>set ts. valid_token t)"
| "blk_ok (Dyn ncl bt lt dt its ts) \<longleftrightarrow> valid_dyn ncl bt lt dt its ts"

text \<open>The 3 header bits are \<open>fin + 2 * type\<close>, least significant bit first.\<close>

definition blk_bits :: "nat \<Rightarrow> nat \<Rightarrow> blk \<Rightarrow> bool list" where
  "blk_bits i fin b = lsb_bits 1 fin @ lsb_bits 2 (blk_type b) @ blk_body (i + 3) b"

fun blocks_bits :: "nat \<Rightarrow> blk list \<Rightarrow> bool list" where
  "blocks_bits i [] = []"
| "blocks_bits i [b] = blk_bits i 1 b"
| "blocks_bits i (b # c # bs) = blk_bits i 0 b @ blocks_bits (i + length (blk_bits i 0 b)) (c # bs)"

lemma blk_type_lt: "blk_type b < 4"
  by (cases b) simp_all

lemma blk_dec:
  assumes ok: "blk_ok b" and d: "drop i bs = blk_body i b @ rest" and i: "i \<le> length bs"
  shows "(if blk_type b = 0 then inflate_stored bs i
       else if blk_type b = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs i
       else if blk_type b = 2 then inflate_dynamic bs i else None) = Some (blk_toks b, i + length (blk_body i b))"
proof (cases b)
  case (Stored xs)
  then show ?thesis
    using inflate_stored_enc[of xs i bs rest] ok d i by simp
next
  case (Fixed ts)
  have cov: "\<forall>t\<in>set ts. valid_token t \<and> codes_cover fixed_lit_lens fixed_dist_lens t"
    using ok Fixed fixed_cover by simp
  have "inflate_codes fixed_lit_lens fixed_dist_lens bs i = Some (ts, i + length (enc_codes fixed_lit_lens fixed_dist_lens ts))"
    by (rule inflate_codes_enc[OF fixed_lit_kraft fixed_dist_kraft _ _ cov])
      (use d Fixed length_fixed fixed_lit_nth_ne[of 256] in simp_all)
  then show ?thesis
    using Fixed by simp
next
  case (Dyn ncl bt lt dt its ts)
  have "inflate_dynamic bs i = Some (ts, i + length (dyn_bits ncl bt lt dt its) + length (enc_codes lt dt ts))"
    by (rule inflate_dynamic_enc) (use ok d i Dyn in simp_all)
  then show ?thesis
    using Dyn by simp
qed

lemma blk_step:
  assumes ok: "blk_ok b" and d: "drop i bs = blk_bits i fin b @ rest" and i: "i \<le> length bs" and fin: "fin < 2"
  shows "get_bits bs i 1 = Some (fin, i + 1) \<and> get_bits bs (i + 1) 2 = Some (blk_type b, i + 3) \<and>
    (if blk_type b = 0 then inflate_stored bs (i + 3)
     else if blk_type b = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs (i + 3)
     else if blk_type b = 2 then inflate_dynamic bs (i + 3) else None) =
      Some (blk_toks b, i + length (blk_bits i fin b))"
proof -
  have d0: "drop i bs = lsb_bits 1 fin @ (lsb_bits 2 (blk_type b) @ blk_body (i + 3) b @ rest)"
    using d by (simp add: blk_bits_def)
  have g1: "get_bits bs i 1 = Some (fin, i + 1)"
    using get_bits_append[OF d0 _ i] fin by simp
  have d1: "drop (i + 1) bs = lsb_bits 2 (blk_type b) @ (blk_body (i + 3) b @ rest)"
    using drop_append_split[OF d0] by simp
  have l1: "i + 1 \<le> length bs"
    using arg_cong[OF d0, of length] i by simp
  have g2: "get_bits bs (i + 1) 2 = Some (blk_type b, i + 3)"
    using get_bits_append[OF d1 _ l1] blk_type_lt[of b] by simp
  have e3: "i + 1 + length (lsb_bits 2 (blk_type b)) = i + 3"
    by simp
  have d2: "drop (i + 3) bs = blk_body (i + 3) b @ rest"
    using drop_append_split[OF d1] unfolding e3 .
  have l2: "i + 3 \<le> length bs"
    using arg_cong[OF d1, of length] l1 by simp
  show ?thesis
    using g1 g2 blk_dec[OF ok d2 l2] by (simp add: blk_bits_def)
qed

theorem inflate_blocks_enc:
  assumes "bl \<noteq> []" "\<forall>b\<in>set bl. blk_ok b" "drop i bs = blocks_bits i bl @ rest" "i \<le> length bs"
  shows "inflate_blocks bs i = Some (concat (map blk_toks bl), i + length (blocks_bits i bl))"
  using assms
proof (induction i bl rule: blocks_bits.induct)
  case (1 i)
  then show ?case by simp
next
  case (2 i b)
  have s: "get_bits bs i 1 = Some (1, i + 1) \<and> get_bits bs (i + 1) 2 = Some (blk_type b, i + 3) \<and>
    (if blk_type b = 0 then inflate_stored bs (i + 3)
     else if blk_type b = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs (i + 3)
     else if blk_type b = 2 then inflate_dynamic bs (i + 3) else None) =
      Some (blk_toks b, i + length (blk_bits i 1 b))"
    by (rule blk_step) (use 2 in simp_all)
  show ?case
    using s by (subst inflate_blocks.simps) simp
next
  case (3 i b c bs')
  define n where "n = length (blk_bits i 0 b)"
  have s: "get_bits bs i 1 = Some (0, i + 1) \<and> get_bits bs (i + 1) 2 = Some (blk_type b, i + 3) \<and>
    (if blk_type b = 0 then inflate_stored bs (i + 3)
     else if blk_type b = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs (i + 3)
     else if blk_type b = 2 then inflate_dynamic bs (i + 3) else None) =
      Some (blk_toks b, i + n)"
    unfolding n_def by (rule blk_step) (use 3(2-5) in simp_all)
  have d: "drop (i + n) bs = blocks_bits (i + n) (c # bs') @ rest"
    using drop_append_split[of i bs "blk_bits i 0 b"] 3(4) by (simp add: n_def)
  have l: "i + n \<le> length bs"
    using arg_cong[OF 3(4), of length] 3(5) by (simp add: n_def)
  have IH: "inflate_blocks bs (i + n) = Some (concat (map blk_toks (c # bs')), i + n + length (blocks_bits (i + n) (c # bs')))"
    using 3(1)[folded n_def, OF _ _ d l] 3(3) by simp
  show ?case
    using s IH by (subst inflate_blocks.simps) (simp add: n_def add.assoc)
qed

theorem inflate_enc:
  assumes "bl \<noteq> []" "\<forall>b\<in>set bl. blk_ok b" "bytes_bits cs = blocks_bits 0 bl @ pad"
    and "lz_decode (concat (map blk_toks bl)) [] = Some out"
  shows "inflate cs = Some out"
proof -
  have "inflate_blocks (bytes_bits cs) 0 = Some (concat (map blk_toks bl), length (blocks_bits 0 bl))"
    using inflate_blocks_enc[OF assms(1,2), of 0 "bytes_bits cs" pad] assms(3) by simp
  then show ?thesis
    using assms(4) by (simp add: inflate_def)
qed

end
