theory Length_Rle
  imports Gzip.Deflate_Blocks
begin

section \<open>The run-length coding of code lengths in \<open>scan_tree\<close> and \<open>send_tree\<close>\<close>

text \<open>One iteration of the loop of \<open>scan_tree\<close>/\<open>send_tree\<close>: the items it emits.\<close>

definition rle_emit :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> item list" where
  "rle_emit c mn cur prev =
     (if c < mn then replicate (nat c) (nat cur, 0)
      else if cur \<noteq> 0 then (if cur \<noteq> prev then [(nat cur, 0), (16, nat (c - 4))] else [(16, nat (c - 3))])
      else if c \<le> 10 then [(17, nat (c - 3))] else [(18, nat (c - 11))])"

definition rle_lim :: "int \<Rightarrow> int \<Rightarrow> int \<times> int" where
  "rle_lim cur nxt = (if nxt = 0 then (138, 3) else if cur = nxt then (6, 3) else (7, 4))"

text \<open>The loop state \<open>(count, max_count, min_count, nextlen, prevlen)\<close> after \<open>n\<close> iterations and the items
  emitted so far, for the length list \<open>g\<close> (with the guard entry at the end).\<close>

fun rle_it :: "nat list \<Rightarrow> nat \<Rightarrow> (int \<times> int \<times> int \<times> int \<times> int) \<times> item list" where
  "rle_it g 0 = ((0, fst (rle_lim (- 1) (int (g ! 0))), snd (rle_lim (- 1) (int (g ! 0))), int (g ! 0), - 1), [])"
| "rle_it g (Suc n) = (case rle_it g n of ((cnt, mx, mn, cur, prev), its) \<Rightarrow>
     (let nxt = int (g ! Suc n); c = cnt + 1 in
      if c < mx \<and> cur = nxt then ((c, mx, mn, nxt, prev), its)
      else ((0, fst (rle_lim cur nxt), snd (rle_lim cur nxt), nxt, cur), its @ rle_emit c mn cur prev)))"

definition rle :: "nat list \<Rightarrow> item list" where
  "rle ls = snd (rle_it (ls @ [65535]) (length ls))"

fun lstl :: "nat \<Rightarrow> item list \<Rightarrow> nat" where
  "lstl l [] = l"
| "lstl l ((s, r) # its) = lstl (if s < 16 then s else if s = 16 then l else 0) its"

lemma expand_append: "expand l (xs @ ys) = expand l xs @ expand (lstl l xs) ys"
  by (induction l xs rule: lstl.induct) auto

definition item_ok :: "item \<Rightarrow> bool" where
  "item_ok it \<longleftrightarrow> fst it < 19 \<and> snd it < 2 ^ item_extra (fst it)"

definition rle_inv :: "nat list \<Rightarrow> nat \<Rightarrow> (int \<times> int \<times> int \<times> int \<times> int) \<times> item list \<Rightarrow> bool" where
  "rle_inv ls n st \<longleftrightarrow> (case st of ((cnt, mx, mn, cur, prev), its) \<Rightarrow>
     0 \<le> cnt \<and> cnt < mx \<and> cur = int ((ls @ [65535]) ! n) \<and>
     (\<forall>l. expand l its @ replicate (nat cnt) (nat cur) = take n ls) \<and>
     (its = [] \<longleftrightarrow> prev = - 1) \<and>
     (\<forall>l. its \<noteq> [] \<longrightarrow> int (lstl l its) = prev) \<and> (\<forall>it \<in> set its. item_ok it) \<and>
     (cur = 0 \<longrightarrow> mx = 138 \<and> mn = 3) \<and>
     (cur \<noteq> 0 \<and> cur = prev \<longrightarrow> mx = 6 \<and> mn = 3) \<and>
     (cur \<noteq> 0 \<and> cur \<noteq> prev \<longrightarrow> mx = 7 \<and> mn = 4))"

lemma rle_inv_0: "rle_inv ls 0 (rle_it (ls @ [65535]) 0)"
  by (auto simp: rle_inv_def rle_lim_def)

lemma lstl_rep: "lstl l (replicate k (c, 0)) = (if k = 0 then l else c)" if "c < 16"
  using that by (induction k arbitrary: l) auto

lemma expand_rep: "expand l (replicate k (c, 0)) = replicate k c" if "c < 16"
  using that by (induction k arbitrary: l) auto

lemma rle_emit_facts:
  assumes "1 \<le> c" "c \<le> mx" "\<not> c < mn \<longrightarrow> mn \<le> c" "0 \<le> cur" "cur < 16"
    and lim: "cur = 0 \<longrightarrow> mx = 138 \<and> mn = 3" "cur \<noteq> 0 \<and> cur = prev \<longrightarrow> mx = 6 \<and> mn = 3"
      "cur \<noteq> 0 \<and> cur \<noteq> prev \<longrightarrow> mx = 7 \<and> mn = 4"
    and l: "cur \<noteq> 0 \<and> cur = prev \<and> \<not> c < mn \<longrightarrow> int l = prev"
  shows "expand l (rle_emit c mn cur prev) = replicate (nat c) (nat cur)"
    "int (lstl l (rle_emit c mn cur prev)) = cur" "rle_emit c mn cur prev \<noteq> []"
    "\<forall>it \<in> set (rle_emit c mn cur prev). item_ok it"
proof -
  define G where "G = (expand l (rle_emit c mn cur prev) = replicate (nat c) (nat cur) \<and>
    int (lstl l (rle_emit c mn cur prev)) = cur \<and> rle_emit c mn cur prev \<noteq> [] \<and>
    (\<forall>it \<in> set (rle_emit c mn cur prev). item_ok it))"
  consider (a) "c < mn" | (b) "\<not> c < mn" "cur \<noteq> 0" "cur \<noteq> prev" | (c) "\<not> c < mn" "cur \<noteq> 0" "cur = prev"
    | (d) "\<not> c < mn" "cur = 0" "c \<le> 10" | (e) "\<not> c < mn" "cur = 0" "\<not> c \<le> 10"
    by blast
  then have G
  proof cases
    case a
    have n: "nat cur < 16"
      using assms by simp
    show ?thesis
      unfolding G_def using a assms expand_rep[OF n] lstl_rep[OF n] by (auto simp: rle_emit_def item_ok_def)
  next
    case b
    then have c4: "4 \<le> c" "c \<le> 7"
      using assms by auto
    have r: "replicate (3 + nat (c - 4)) (nat cur) = replicate (nat c - 1) (nat cur)"
      using c4 by (simp add: nat_diff_distrib)
    have e: "nat c = Suc (nat c - 1)"
      using c4 by simp
    have rr: "nat cur # replicate (nat c - 1) (nat cur) = replicate (nat c) (nat cur)"
      by (subst (2) e) simp
    show ?thesis
      unfolding G_def using b assms r rr c4 by (auto simp: rle_emit_def item_ok_def)
  next
    case c
    then have c3: "3 \<le> c" "c \<le> 6"
      using assms by auto
    have li: "l = nat cur"
      using l c assms by simp
    show ?thesis
      unfolding G_def using c c3 li assms by (auto simp: rle_emit_def item_ok_def nat_diff_distrib)
  next
    case d
    then have "3 \<le> c"
      using assms by auto
    then show ?thesis
      unfolding G_def using d by (auto simp: rle_emit_def item_ok_def nat_diff_distrib)
  next
    case e
    then have "11 \<le> c" "c \<le> 138"
      using assms by auto
    then show ?thesis
      unfolding G_def using e by (auto simp: rle_emit_def item_ok_def nat_diff_distrib)
  qed
  then show "expand l (rle_emit c mn cur prev) = replicate (nat c) (nat cur)"
    "int (lstl l (rle_emit c mn cur prev)) = cur" "rle_emit c mn cur prev \<noteq> []"
    "\<forall>it \<in> set (rle_emit c mn cur prev). item_ok it"
    unfolding G_def by simp_all
qed

lemma rle_inv_step:
  assumes inv: "rle_inv ls n (rle_it (ls @ [65535]) n)" and n: "n < length ls" and sm: "\<forall>x \<in> set ls. x < 16"
  shows "rle_inv ls (Suc n) (rle_it (ls @ [65535]) (Suc n))"
proof -
  obtain cnt mx mn cur prev its where st: "rle_it (ls @ [65535]) n = ((cnt, mx, mn, cur, prev), its)"
    by (metis prod.collapse)
  have I: "0 \<le> cnt" "cnt < mx" "cur = int ((ls @ [65535]) ! n)"
      "\<forall>l. expand l its @ replicate (nat cnt) (nat cur) = take n ls" "its = [] \<longleftrightarrow> prev = - 1"
      "\<forall>l. its \<noteq> [] \<longrightarrow> int (lstl l its) = prev" "\<forall>it \<in> set its. item_ok it"
      "cur = 0 \<longrightarrow> mx = 138 \<and> mn = 3" "cur \<noteq> 0 \<and> cur = prev \<longrightarrow> mx = 6 \<and> mn = 3"
      "cur \<noteq> 0 \<and> cur \<noteq> prev \<longrightarrow> mx = 7 \<and> mn = 4"
    using inv unfolding st rle_inv_def case_prod_conv by blast+
  have cl: "cur = int (ls ! n)"
    using I(3) n by (simp add: nth_append)
  have c16: "0 \<le> cur" "cur < 16"
    using cl sm n by auto
  define nxt where "nxt = int ((ls @ [65535]) ! Suc n)"
  have tk: "take (Suc n) ls = take n ls @ [nat cur]"
    using cl n by (simp add: take_Suc_conv_app_nth)
  have mn3: "3 \<le> mn" "mn \<le> mx"
    using I(8,9,10) by auto
  show ?thesis
  proof (cases "cnt + 1 < mx \<and> cur = nxt")
    case True
    have e: "rle_it (ls @ [65535]) (Suc n) = ((cnt + 1, mx, mn, nxt, prev), its)"
      using True st by (simp add: nxt_def Let_def)
    have r: "replicate (nat (cnt + 1)) (nat cur) = replicate (nat cnt) (nat cur) @ [nat cur]"
      using I(1) by (simp add: replicate_append_same nat_add_distrib)
    show ?thesis
      unfolding e rle_inv_def using I True tk r by (simp add: nxt_def flip: append_assoc)
  next
    case False
    define c where "c = cnt + 1"
    have e: "rle_it (ls @ [65535]) (Suc n) =
        ((0, fst (rle_lim cur nxt), snd (rle_lim cur nxt), nxt, cur), its @ rle_emit c mn cur prev)"
      using False st unfolding nxt_def c_def by (auto simp: Let_def)
    have lpr: "cur \<noteq> 0 \<and> cur = prev \<and> \<not> c < mn \<longrightarrow> int (lstl l its) = prev" for l
    proof
      assume a: "cur \<noteq> 0 \<and> cur = prev \<and> \<not> c < mn"
      then have "prev \<noteq> - 1"
        using c16 by auto
      then have "its \<noteq> []"
        using I(5) by simp
      then show "int (lstl l its) = prev"
        using I(6) by simp
    qed
    note EF = rle_emit_facts[of c mx mn cur prev, OF _ _ _ c16 I(8,9,10) lpr]
    have cc: "1 \<le> c" "c \<le> mx" "\<not> c < mn \<longrightarrow> mn \<le> c"
      using I(1,2) unfolding c_def by auto
    have rc: "replicate (nat c) (nat cur) = replicate (nat cnt) (nat cur) @ [nat cur]"
      using I(1) unfolding c_def by (simp add: replicate_append_same nat_add_distrib)
    have A: "\<forall>l. expand l (its @ rle_emit c mn cur prev) = take (Suc n) ls"
      unfolding expand_append tk using EF(1)[OF cc] I(4) rc by (simp flip: append_assoc)
    have B: "\<forall>l. int (lstl l (its @ rle_emit c mn cur prev)) = cur"
    proof
      fix l
      have "lstl l (its @ rle_emit c mn cur prev) = lstl (lstl l its) (rle_emit c mn cur prev)"
        by (induction l its rule: lstl.induct) auto
      then show "int (lstl l (its @ rle_emit c mn cur prev)) = cur"
        using rle_emit_facts(2)[of c mx mn cur prev "lstl l its", OF cc c16 I(8,9,10)] lpr[of l] by simp
    qed
    show ?thesis
      unfolding e rle_inv_def using A B EF(3,4)[OF cc] I(7) c16 by (auto simp: rle_lim_def nxt_def)
  qed
qed

lemma rle_inv_all: "\<forall>x \<in> set ls. x < 16 \<Longrightarrow> n \<le> length ls \<Longrightarrow> rle_inv ls n (rle_it (ls @ [65535]) n)"
proof (induction n)
  case 0
  show ?case
    by (rule rle_inv_0)
next
  case (Suc n)
  then show ?case
    using rle_inv_step by simp
qed

theorem rle_facts:
  assumes "\<forall>x \<in> set ls. x < 16"
  shows "expand l (rle ls) = ls" "\<forall>it \<in> set (rle ls). item_ok it"
proof -
  obtain cnt mx mn cur prev its where st: "rle_it (ls @ [65535]) (length ls) = ((cnt, mx, mn, cur, prev), its)"
    by (metis prod.collapse)
  have Ic: "rle_inv ls (length ls) ((cnt, mx, mn, cur, prev), its)"
    using rle_inv_all[OF assms order.refl] unfolding st .
  have I0: "\<forall>l. expand l its @ replicate (nat cnt) (nat cur) = ls" "cur = int ((ls @ [65535]) ! length ls)"
      "\<forall>it \<in> set its. item_ok it"
    using Ic unfolding rle_inv_def case_prod_conv take_all[OF order.refl] by blast+
  have I: "\<forall>l. expand l its @ replicate (nat cnt) (nat cur) = ls" "cur = 65535" "\<forall>it \<in> set its. item_ok it"
    using I0 by (simp_all add: nth_append)
  have "cnt \<le> 0"
  proof (rule ccontr)
    assume "\<not> cnt \<le> 0"
    then have "nat cur \<in> set (expand 0 its @ replicate (nat cnt) (nat cur))"
      by simp
    then have "nat cur \<in> set ls"
      using I(1) by simp
    then show False
      using assms I(2) by auto
  qed
  then have "expand l its = ls"
    using I(1) by simp
  then show "expand l (rle ls) = ls" "\<forall>it \<in> set (rle ls). item_ok it"
    using I(3) unfolding rle_def st by simp_all
qed

section \<open>Code length lists padded with zeros, and complete codes\<close>

lemma bl_count_pad: "bl_count (xs @ replicate k 0) n = bl_count xs n"
  by (simp add: bl_count_def)

lemma next_code_pad: "next_code (xs @ replicate k 0) l = next_code xs l"
  by (induction l) (simp_all add: bl_count_pad)

lemma code_of_pad: "s < length xs \<Longrightarrow> code_of (xs @ replicate k 0) s = code_of xs s"
proof -
  assume s: "s < length xs"
  have "filter (\<lambda>s'. (xs @ replicate k 0) ! s' = (xs @ replicate k 0) ! s) [0..<s] = filter (\<lambda>s'. xs ! s' = xs ! s) [0..<s]"
    by (rule filter_cong) (use s in \<open>auto simp: nth_append\<close>)
  then show ?thesis
    unfolding code_of_def using s by (simp add: nth_append next_code_pad)
qed

lemma code_bits_pad: "s < length xs \<Longrightarrow> code_bits (xs @ replicate k 0) s = code_bits xs s"
  unfolding code_bits_def by (simp add: code_of_pad nth_append)

lemma kraft_pad: "kraft m (xs @ replicate k 0) = kraft m xs"
  by (simp add: kraft_def)

lemma kraft_scale:
  assumes "\<forall>x \<in> set ls. x \<le> M" "M \<le> mx"
  shows "kraft mx ls = 2 ^ (mx - M) * kraft M ls"
  using assms
proof (induction ls)
  case Nil
  then show ?case by (simp add: kraft_def)
next
  case (Cons a ls)
  have "(if a = 0 then 0 else 2 ^ (mx - a)) = 2 ^ (mx - M) * (if a = 0 then 0 else (2 :: nat) ^ (M - a))"
  proof (cases "a = 0")
    case False
    have "mx - a = (mx - M) + (M - a)"
      using Cons.prems by auto
    then show ?thesis
      using False by (simp add: power_add)
  qed simp
  then show ?case
    using Cons by (simp add: kraft_def distrib_left)
qed

lemma fold_max_le: "\<forall>x \<in> set ls. x \<le> b \<Longrightarrow> m \<le> b \<Longrightarrow> fold max ls m \<le> (b :: nat)"
proof (induction ls arbitrary: m)
  case Nil
  then show ?case by simp
next
  case (Cons a ls)
  have "max a m \<le> b"
    using Cons.prems by simp
  then show ?case
    using Cons.IH Cons.prems by simp
qed

theorem complete_huft_ok:
  assumes k: "kraft mx ls = 2 ^ mx" and le: "\<forall>x \<in> set ls. x \<le> mx" and m15: "mx \<le> 15"
  shows "huft_ok ls"
proof -
  define M where "M = fold max ls 0"
  have M: "\<forall>x \<in> set ls. x \<le> M" "M \<le> mx"
    unfolding M_def using fold_max_ge fold_max_le[OF le] by auto
  have "2 ^ (mx - M) * kraft M ls = 2 ^ (mx - M) * 2 ^ M"
    using kraft_scale[OF M] k M(2) by (simp add: power_add[symmetric])
  then have "kraft M ls = 2 ^ M"
    by simp
  then show ?thesis
    unfolding huft_ok_def Let_def M_def[symmetric] using M m15 by simp
qed

section \<open>Further facts about the items\<close>

lemma length_expand_ge: "length its \<le> length (expand l its)"
  by (induction l its rule: expand.induct) auto

lemma length_rle: "\<forall>x \<in> set ls. x < 16 \<Longrightarrow> length (rle ls) \<le> length ls"
  using length_expand_ge[of "rle ls" 0] rle_facts(1)[of ls 0] by simp

lemma lstl_lt: "l < 16 \<Longrightarrow> lstl l its < 16"
  by (induction l its rule: lstl.induct) auto

definition has_lit :: "item list \<Rightarrow> bool" where
  "has_lit its \<longleftrightarrow> (\<exists>x r. 0 < x \<and> x < 16 \<and> (x, r) \<in> set its)"

lemma expand_nz_lit: "(\<exists>v \<in> set (expand l its). v \<noteq> 0) \<Longrightarrow> 0 < l \<or> has_lit its"
proof (induction l its rule: expand.induct)
  case (1 l)
  then show ?case by simp
next
  case (2 l s r its)
  show ?case
  proof (cases "s < 16 \<and> 0 < s")
    case True
    then show ?thesis
      unfolding has_lit_def by auto
  next
    case False
    then show ?thesis
      using 2 unfolding has_lit_def by (auto split: if_splits)
  qed
qed

definition rle_inv2 :: "(int \<times> int \<times> int \<times> int \<times> int) \<times> item list \<Rightarrow> bool" where
  "rle_inv2 st \<longleftrightarrow> (case st of ((cnt, mx, mn, cur, prev), its) \<Rightarrow>
     (0 < prev \<longrightarrow> has_lit its) \<and> ((\<exists>v \<in> set (expand 0 its). v \<noteq> 0) \<longrightarrow> has_lit its))"

lemma rle_inv2_step:
  assumes inv: "rle_inv ls n (rle_it (ls @ [65535]) n)" and inv2: "rle_inv2 (rle_it (ls @ [65535]) n)"
    and n: "n < length ls" and sm: "\<forall>x \<in> set ls. x < 16"
  shows "rle_inv2 (rle_it (ls @ [65535]) (Suc n))"
proof -
  obtain cnt mx mn cur prev its where st: "rle_it (ls @ [65535]) n = ((cnt, mx, mn, cur, prev), its)"
    by (metis prod.collapse)
  have I: "0 \<le> cnt" "cnt < mx" "cur = int ((ls @ [65535]) ! n)" "its = [] \<longleftrightarrow> prev = - 1"
      "\<forall>l. its \<noteq> [] \<longrightarrow> int (lstl l its) = prev"
      "cur = 0 \<longrightarrow> mx = 138 \<and> mn = 3" "cur \<noteq> 0 \<and> cur = prev \<longrightarrow> mx = 6 \<and> mn = 3"
      "cur \<noteq> 0 \<and> cur \<noteq> prev \<longrightarrow> mx = 7 \<and> mn = 4"
    using inv unfolding st rle_inv_def case_prod_conv by blast+
  have I2: "0 < prev \<longrightarrow> has_lit its" "(\<exists>v \<in> set (expand 0 its). v \<noteq> 0) \<longrightarrow> has_lit its"
    using inv2 unfolding st rle_inv2_def case_prod_conv by blast+
  have c16: "0 \<le> cur" "cur < 16"
    using I(3) sm n by (auto simp: nth_append)
  define nxt where "nxt = int ((ls @ [65535]) ! Suc n)"
  show ?thesis
  proof (cases "cnt + 1 < mx \<and> cur = nxt")
    case True
    have e: "rle_it (ls @ [65535]) (Suc n) = ((cnt + 1, mx, mn, nxt, prev), its)"
      using True st by (simp add: nxt_def Let_def)
    show ?thesis
      unfolding e rle_inv2_def using I2 by simp
  next
    case False
    define c where "c = cnt + 1"
    define E where "E = rle_emit c mn cur prev"
    have e: "rle_it (ls @ [65535]) (Suc n) = ((0, fst (rle_lim cur nxt), snd (rle_lim cur nxt), nxt, cur), its @ E)"
      using False st unfolding nxt_def c_def E_def by (auto simp: Let_def)
    have hl: "has_lit (its @ E)" if "has_lit its"
      using that unfolding has_lit_def by auto
    have A: "0 < cur \<longrightarrow> has_lit (its @ E)"
    proof
      assume cp: "0 < cur"
      show "has_lit (its @ E)"
      proof (cases "c < mn")
        case True
        then have "(nat cur, 0) \<in> set E"
          unfolding E_def rle_emit_def using I(1) c_def by auto
        then show ?thesis
          unfolding has_lit_def using cp c16 by (intro exI[of _ "nat cur"] exI[of _ 0]) auto
      next
        case False
        show ?thesis
        proof (cases "cur = prev")
          case True
          then show ?thesis
            using I2(1) cp hl by simp
        next
          case False
          then have "(nat cur, 0) \<in> set E"
            using \<open>\<not> c < mn\<close> cp unfolding E_def rle_emit_def by auto
          then show ?thesis
            unfolding has_lit_def using cp c16 by (intro exI[of _ "nat cur"] exI[of _ 0]) auto
        qed
      qed
    qed
    have B: "(\<exists>v \<in> set (expand 0 (its @ E)). v \<noteq> 0) \<longrightarrow> has_lit (its @ E)"
    proof
      assume "\<exists>v \<in> set (expand 0 (its @ E)). v \<noteq> 0"
      then consider "\<exists>v \<in> set (expand 0 its). v \<noteq> 0" | "\<exists>v \<in> set (expand (lstl 0 its) E). v \<noteq> 0"
        unfolding expand_append by auto
      then show "has_lit (its @ E)"
      proof cases
        case 1
        then show ?thesis
          using I2(2) hl by blast
      next
        case 2
        then have "0 < lstl 0 its \<or> has_lit E"
          by (rule expand_nz_lit)
        then show ?thesis
        proof
          assume l: "0 < lstl 0 its"
          then have "its \<noteq> []"
            by auto
          then have "int (lstl 0 its) = prev"
            using I(5) by simp
          then have "0 < prev"
            using l by simp
          then show ?thesis
            using I2(1) hl by blast
        next
          assume "has_lit E"
          then show ?thesis
            unfolding has_lit_def by auto
        qed
      qed
    qed
    show ?thesis
      unfolding e rle_inv2_def using A B by simp
  qed
qed

lemma rle_inv2_all: "\<forall>x \<in> set ls. x < 16 \<Longrightarrow> n \<le> length ls \<Longrightarrow> rle_inv2 (rle_it (ls @ [65535]) n)"
proof (induction n)
  case 0
  show ?case
    by (simp add: rle_inv2_def)
next
  case (Suc n)
  then show ?case
    using rle_inv2_step rle_inv_all by simp
qed

theorem rle_has_lit:
  assumes "\<forall>x \<in> set ls. x < 16" "\<exists>v \<in> set ls. v \<noteq> 0"
  shows "has_lit (rle ls)"
proof -
  have "rle_inv2 (rle_it (ls @ [65535]) (length ls))"
    using rle_inv2_all[OF assms(1)] by simp
  then have "(\<exists>v \<in> set (expand 0 (rle ls)). v \<noteq> 0) \<longrightarrow> has_lit (rle ls)"
    unfolding rle_inv2_def rle_def by (cases "rle_it (ls @ [65535]) (length ls)") auto
  then show ?thesis
    using rle_facts(1)[OF assms(1)] assms(2) by simp
qed

end
