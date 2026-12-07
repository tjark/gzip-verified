theory Unzip
  imports Unzip_Header
begin

section \<open>The whole decoder\<close>

subsection \<open>The position in the bit stream never decreases\<close>

lemma read_lens_pos:
  assumes "read_lens bt n bs i l acc = Some y"
  shows "i \<le> snd y"
  apply (rule read_lens.raw_induct[where P = "\<lambda>bt n bs i l acc y. i \<le> snd y", OF _ assms])
  subgoal premises p for f bt n bs i l acc y
  proof (cases "n \<le> length acc")
    case True
    then show ?thesis
      using p(2) by auto
  next
    case False
    obtain z where z: "decode_sym bt bs i = Some z" and r: "(case z of (s, i) \<Rightarrow>
        if s < 16 then f bt n bs i s (acc @ [s])
        else if s = 16 then do {
          (r, i) \<leftarrow> get_bits bs i 2;
          if n < length acc + (3 + r) then None else f bt n bs i l (acc @ replicate (3 + r) l)
        } else if s = 17 then do {
          (r, i) \<leftarrow> get_bits bs i 3;
          if n < length acc + (3 + r) then None else f bt n bs i 0 (acc @ replicate (3 + r) 0)
        } else do {
          (r, i) \<leftarrow> get_bits bs i 7;
          if n < length acc + (11 + r) then None else f bt n bs i 0 (acc @ replicate (11 + r) 0)
        }) = Some y"
      using p(2) False by (auto simp: bind_eq_Some_conv)
    obtain sy j where zj: "z = (sy, j)"
      by (cases z)
    have ij: "i \<le> j"
      using decode_sym_pos z zj by blast
    show ?thesis
      using r ij unfolding zj
      by (auto simp: bind_eq_Some_conv split: if_splits dest!: p(1) get_bits_pos)
  qed
  done

lemma inflate_stored_pos: "inflate_stored bs i = Some (ts, i') \<Longrightarrow> i \<le> i'"
proof -
  assume "inflate_stored bs i = Some (ts, i')"
  then obtain n xs where "i' = (i + 7) div 8 * 8 + 32 + 8 * n"
    by (rule inflate_stored_SomeE) blast
  moreover have "i \<le> (i + 7) div 8 * 8"
  proof -
    have "(i + 7) div 8 * 8 + (i + 7) mod 8 = i + 7"
      by simp
    moreover have "(i + 7) mod 8 < 8"
      by simp
    ultimately show ?thesis
      by linarith
  qed
  ultimately show ?thesis
    by simp
qed

lemma inflate_dynamic_pos: "inflate_dynamic bs i = Some (ts, i') \<Longrightarrow> i \<le> i'"
proof -
  assume a: "inflate_dynamic bs i = Some (ts, i')"
  show ?thesis
    using a
  proof (cases rule: inflate_dynamic_SomeE)
    case (1 hl i1 hd i2 hc i3 cl i4 lens i5)
    have "i1 = i + 5" "i2 = i1 + 5" "i3 = i2 + 4"
      using 1(1-3) get_bits_pos by blast+
    moreover have "i4 = i3 + 3 * (4 + hc)"
      using get_bits_list_nth[OF 1(6)] by simp
    moreover have "i4 \<le> i5"
      using read_lens_pos[OF 1(8)] by simp
    moreover have "i5 \<le> i'"
      using inflate_codes_pos[OF 1(11)] by simp
    ultimately show ?thesis
      by simp
  qed
qed

definition blk_dec :: "nat \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (token list \<times> nat) option" where
  "blk_dec ty bs i = (if ty = 0 then inflate_stored bs i
     else if ty = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs i
     else if ty = 2 then inflate_dynamic bs i else None)"

lemma blk_dec_pos: "blk_dec ty bs i = Some (ts, i') \<Longrightarrow> i \<le> i'"
  unfolding blk_dec_def using inflate_stored_pos inflate_codes_pos inflate_dynamic_pos
  by (fastforce split: if_splits)

lemma inflate_blocks_SomeE:
  assumes "inflate_blocks bs i = Some (ts, i')"
  obtains fin i1 ty i2 ts1 i3 where "get_bits bs i 1 = Some (fin, i1)" "get_bits bs i1 2 = Some (ty, i2)"
    "blk_dec ty bs i2 = Some (ts1, i3)"
    "(fin = 1 \<and> ts = ts1 \<and> i' = i3) \<or> (fin \<noteq> 1 \<and> (\<exists>ts2. inflate_blocks bs i3 = Some (ts2, i') \<and> ts = ts1 @ ts2))"
  using assms unfolding blk_dec_def
  by (subst (asm) inflate_blocks.simps) (auto simp: bind_eq_Some_conv split: if_splits intro: that)

lemma inflate_blocks_pos:
  assumes "inflate_blocks bs i = Some y"
  shows "i \<le> snd y"
  apply (rule inflate_blocks.raw_induct[where P = "\<lambda>bs i y. i \<le> snd y", OF _ assms])
  subgoal premises p for f bs i y
  proof -
    obtain fin i1 ty i2 ts1 i3 where g: "get_bits bs i 1 = Some (fin, i1)" "get_bits bs i1 2 = Some (ty, i2)"
      "blk_dec ty bs i2 = Some (ts1, i3)"
      and r: "(if fin = 1 then Some (ts1, i3) else do { (ts', i) \<leftarrow> f bs i3; Some (ts1 @ ts', i) }) = Some y"
      using p(2) unfolding blk_dec_def by (auto simp: bind_eq_Some_conv split: if_splits)
    have "i \<le> i3"
      using get_bits_pos[OF g(1)] get_bits_pos[OF g(2)] blk_dec_pos[OF g(3)] by simp
    then show ?thesis
      using r by (auto simp: bind_eq_Some_conv split: if_splits dest!: p(1))
  qed
  done

lemma lz_decode_append:
  "lz_decode (ts1 @ ts2) os = (case lz_decode ts1 os of None \<Rightarrow> None | Some os' \<Rightarrow> lz_decode ts2 os')"
proof (induction ts1 arbitrary: os)
  case Nil
  then show ?case by simp
next
  case (Cons t ts1)
  then show ?case
    by (cases t) simp_all
qed

lemma get_bits_bit: "get_bits bs i 1 = Some (fin, i1) \<Longrightarrow> fin < 2"
  unfolding get_bits_def using bits_nat_less'[of "take 1 (drop i bs)"]
  by (auto split: if_splits)

text \<open>
  The check of the length in the trailer, \<open>LG(buf, 4) != (bytes_out & 0xffffffff)\<close>: where
  \<open>ulg\<close> has 32 bits, AutoCorres2 compares the integers.
\<close>

if_architecture_context (ARM, ARM_HYP)
begin
abbreviation (input) len_eq :: "32 word \<Rightarrow> int \<Rightarrow> bool" where "len_eq x len \<equiv> uint x = len AND 4294967295"

lemma len_eq_nat: "uint (word_of_nat n :: 32 word) = int n AND 4294967295"
proof -
  have m: "(4294967295 :: int) = mask 32"
    by (simp add: mask_eq_exp_minus_1)
  show ?thesis
    unfolding m by (rule bit_eqI) (auto simp: bit_simps)
qed
end

if_architecture_context (ARM64, RISCV64, X64)
begin
abbreviation (input) len_eq :: "64 word \<Rightarrow> int \<Rightarrow> bool" where
  "len_eq x len \<equiv> x = SCAST(64 signed \<rightarrow> 64) (word_of_int len && 0xFFFFFFFF)"

lemma len_eq_nat: "UCAST(32 \<rightarrow> 64) (word_of_nat n :: 32 word) = SCAST(64 signed \<rightarrow> 64) (word_of_int (int n) && 0xFFFFFFFF)"
proof -
  have m: "(0xFFFFFFFF :: 64 signed word) = mask 32"
    by (simp add: mask_eq_exp_minus_1)
  show ?thesis
    unfolding m by (rule bit_word_eqI) (auto simp: bit_simps)
qed
end

context gzip_all_global_addresses
begin

subsection \<open>The block loop\<close>

lemma block_step:
  fixes s :: lifted_globals
  assumes st: "dec_state cs i os s"
    and ib: "inflate_blocks (bytes_bits cs) i = Some (ts, iE)" and lz: "lz_decode ts os = Some out"
    and room: "length out \<le> unat (dst_cap_'' s)" and us: "unat (huft_used_'' s) = 0" and pv: "pool_valid s"
    and ct: "ctabs_ok s" and eb: "iE + 24 \<le> 8 * length cs"
  shows "inflate_block' \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<and> dst_cap_'' t = dst_cap_'' s \<and>
    dst_'' t = dst_'' s \<and> pool_valid t \<and> ctabs_ok t \<and>
    (inflate_e_'' t = 0 \<longrightarrow> (\<exists>i' os' ts'. dec_state cs i' os' t \<and> inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<and>
        lz_decode ts' os' = Some out \<and> i < i')) \<and>
    (inflate_e_'' t \<noteq> 0 \<longrightarrow> dec_state cs iE out t))\<rbrace>"
  using ib
proof (cases rule: inflate_blocks_SomeE)
  case (1 fin i1 ty i2 ts1 i3)
  have f2: "fin < 2"
    by (rule get_bits_bit[OF 1(1)])
  have ii: "i < i3"
    using get_bits_pos[OF 1(1)] get_bits_pos[OF 1(2)] blk_dec_pos[OF 1(3)] by simp
  obtain os2 where l1: "lz_decode ts1 os = Some os2" and l2: "fin \<noteq> 1 \<longrightarrow>
      (\<exists>ts2. inflate_blocks (bytes_bits cs) i3 = Some (ts2, iE) \<and> lz_decode ts2 os2 = Some out)"
    and l3: "fin = 1 \<longrightarrow> os2 = out \<and> i3 = iE"
  proof (cases "fin = 1")
    case True
    have e: "ts = ts1" "iE = i3"
      using 1(4) True by simp_all
    show ?thesis
      by (rule that[of out]) (use lz e True in simp_all)
  next
    case False
    then obtain ts2 where t2: "inflate_blocks (bytes_bits cs) i3 = Some (ts2, iE)" "ts = ts1 @ ts2"
      using 1(4) by blast
    have "lz_decode (ts1 @ ts2) os = Some out"
      using lz t2(2) by simp
    then obtain os2 where o2: "lz_decode ts1 os = Some os2" "lz_decode ts2 os2 = Some out"
      unfolding lz_decode_append by (cases "lz_decode ts1 os") simp_all
    show ?thesis
      by (rule that[of os2]) (use o2 t2(1) False in blast)+
  qed
  have room2: "length os2 \<le> unat (dst_cap_'' s)"
  proof (cases "fin = 1")
    case True
    then show ?thesis using l3 room by simp
  next
    case False
    then obtain ts2 where "lz_decode ts2 os2 = Some out"
      using l2 by blast
    then show ?thesis
      using lz_decode_len room by fastforce
  qed
  have dec: "(if ty = 0 then inflate_stored (bytes_bits cs) i2
       else if ty = 1 then inflate_codes fixed_lit_lens fixed_dist_lens (bytes_bits cs) i2
       else if ty = 2 then inflate_dynamic (bytes_bits cs) i2 else None) = Some (ts1, i3)"
    using 1(3) unfolding blk_dec_def .
  have i3E: "i3 \<le> iE"
  proof (cases "fin = 1")
    case True
    then show ?thesis using l3 by simp
  next
    case False
    then obtain ts2 where "inflate_blocks (bytes_bits cs) i3 = Some (ts2, iE)"
      using l2 by blast
    then show ?thesis by (auto dest: inflate_blocks_pos)
  qed
  have eb3: "i3 + 24 \<le> 8 * length cs"
    using i3E eb by simp
  note BC = inflate_block'_correct[OF st 1(1,2) dec l1 room2 us _ pv ct eb3]
  show ?thesis
    apply (rule runs_to_weaken[OF BC])
    subgoal by simp
    subgoal premises w for r t
    proof -
      have w1: "r = Result 0" "dec_state cs i3 os2 t" "(inflate_e_'' t = 0) \<longleftrightarrow> fin = 0"
        "dst_cap_'' t = dst_cap_'' s" "pool_valid t" "dst_'' t = dst_'' s" "ctabs_ok t"
        using w by simp_all
      show ?thesis
      proof (cases "fin = 1")
        case True
        then show ?thesis
          using w1 l3 by simp
      next
        case False
        then have f0: "fin = 0"
          using f2 by simp
        obtain ts2 where "inflate_blocks (bytes_bits cs) i3 = Some (ts2, iE)" "lz_decode ts2 os2 = Some out"
          using l2 False by blast
        then show ?thesis
          using w1 f0 ii by auto
      qed
    qed
    done
qed

definition bk_loop :: "(unit, lifted_globals) res_monad" where
  "bk_loop = whileLoop (\<lambda>_ s. 8 \<le> bk_'' s)
     (\<lambda>_. do {
        modify (bk_''_update (\<lambda>a. a - 8));
        modify (inptr_''_update (\<lambda>a. a - 1))
      }) ()"

text \<open>At the end of every block, the whole bytes in the bit buffer are still in \<open>inbuf\<close>.\<close>

lemma dec_state_la: "dec_state cs i os s \<Longrightarrow> unat (bk_'' s) \<le> 8 * unat (inptr_'' s) + 7"
  by (simp add: dec_state_def dec_ok_def la_def)

lemma div8_round_up:
  fixes i b :: nat
  assumes "(i + b) mod 8 = 0"
  shows "(i + b) div 8 - b div 8 = (i + 7) div 8"
proof -
  define k where "k = (i + b) div 8"
  have ib: "i + b = 8 * k"
    using assms unfolding k_def by presburger
  have b: "b = 8 * (b div 8) + b mod 8" and c: "b mod 8 < 8"
    by simp_all
  have e: "i + 7 = 8 * (k - b div 8) + (7 - b mod 8)"
    using ib b c by linarith
  have l1: "8 * (k - b div 8) \<le> i + 7" and l2: "i + 7 < 8 * (k - b div 8) + 8"
    using e c by linarith+
  have "(i + 7) div 8 = k - b div 8"
    by (rule div_nat_eqI[OF l1]) (use l2 in simp)
  then show ?thesis
    unfolding k_def by simp
qed
lemma rd_ok_bk_inptr:
  assumes dk: "dec_ok cs i s" and la: "unat (bk_'' s) \<le> 8 * unat (inptr_'' s) + 7"
    and ql: "(i + unat (bk_'' s)) div 8 \<le> length cs"
    and b: "unat b = unat (bk_'' s) mod 8" and p: "unat p = unat (inptr_'' s) - unat (bk_'' s) div 8"
  shows "rd_ok cs ((i + 7) div 8) (s\<lparr>bk_'' := b, inptr_'' := p\<rparr>)"
proof -
  define q where "q = (i + unat (bk_'' s)) div 8"
  define r where "r = unat (bk_'' s) div 8"
  define m where "m = unat (insize_'' s) - unat (inptr_'' s)"
  have sok: "src_ok cs s" and md: "(i + unat (bk_'' s)) mod 8 = 0" and ib: "inb_ok cs q s"
    using dk by (simp_all add: dec_ok_def la_def q_def)
  have ii: "unat (inptr_'' s) \<le> unat (insize_'' s)" "unat (insize_'' s) \<le> 32768"
    and un: "\<forall>j<m. heap_w8 s (inbuf_'' s +\<^sub>p int (unat (inptr_'' s) + j)) = pbyte8 cs (q + j)"
    and sp: "unat (src_pos_'' s) = min (length cs) (q + m)"
    and pad: "length cs < q + m \<longrightarrow> m = 0"
    and hq: "unat (inptr_'' s) \<le> q"
    and hh: "\<forall>j<unat (inptr_'' s). heap_w8 s (inbuf_'' s +\<^sub>p int j) = pbyte8 cs (q - unat (inptr_'' s) + j)"
    using ib by (simp_all add: inb_ok_def inb_hist_def eof_ok_def Let_def m_def)
  have rle: "r \<le> unat (inptr_'' s)"
    using la by (simp add: r_def)
  have e0: "src_eof_'' s = 0"
    using ib ql by (simp add: inb_ok_def eof_ok_def q_def)
  have q': "q - r = (i + 7) div 8"
    using div8_round_up[OF md] unfolding q_def r_def .
  have pr: "unat p = unat (inptr_'' s) - r"
    using p by (simp add: r_def)
  have qle: "q \<le> length cs"
    using ql by (simp add: q_def)
  let ?t = "s\<lparr>bk_'' := b, inptr_'' := p\<rparr>"
  have "inb_ok cs (q - r) ?t"
    unfolding inb_ok_def inb_hist_def eof_ok_def Let_def
  proof (intro conjI allI impI)
    show "unat (inptr_'' ?t) \<le> unat (insize_'' ?t)" "unat (insize_'' ?t) \<le> 32768"
      using ii pr by simp_all
  next
    fix j
    assume j: "j < unat (insize_'' ?t) - unat (inptr_'' ?t)"
    show "heap_w8 ?t (inbuf_'' ?t +\<^sub>p int (unat (inptr_'' ?t) + j)) = pbyte8 cs (q - r + j)"
    proof (cases "j < r")
      case True
      have "unat (inptr_'' s) - r + j < unat (inptr_'' s)"
        using True rle by simp
      then show ?thesis
        using hh[rule_format, of "unat (inptr_'' s) - r + j"] pr rle hq True by simp
    next
      case False
      have "j - r < m"
        using j False pr rle ii by (simp add: m_def)
      then have "heap_w8 s (inbuf_'' s +\<^sub>p int (unat (inptr_'' s) + (j - r))) = pbyte8 cs (q + (j - r))"
        using un by blast
      moreover have "unat (inptr_'' s) + (j - r) = unat (inptr_'' s) - r + j"
        using False rle by simp
      moreover have "q + (j - r) = q - r + j"
        using False rle hq by simp
      ultimately show ?thesis
        using pr by simp
    qed
  next
    show "unat (src_pos_'' ?t) = min (length cs) (q - r + (unat (insize_'' ?t) - unat (inptr_'' ?t)))"
      using sp pr rle hq ii by (simp add: m_def)
  next
    assume "length cs < q - r + (unat (insize_'' ?t) - unat (inptr_'' ?t))"
    then have "length cs < q + m"
      using pr rle hq ii by (simp add: m_def)
    then show "unat (insize_'' ?t) - unat (inptr_'' ?t) = 0"
      using pad qle by simp
  next
    show "unat (inptr_'' ?t) \<le> q - r"
      using pr rle hq by simp
  next
    fix j
    assume "j < unat (inptr_'' ?t)"
    then show "heap_w8 ?t (inbuf_'' ?t +\<^sub>p int j) = pbyte8 cs (q - r - unat (inptr_'' ?t) + j)"
      using hh pr rle hq by simp
  next
    show "(src_eof_'' ?t \<noteq> 0) = (length cs < q - r)"
      using e0 qle by simp
  qed
  then show ?thesis
    using sok q' by (simp add: rd_ok_def)
qed

lemma bk_loop_rd:
  fixes s :: lifted_globals
  assumes dk: "dec_ok cs i s" and la: "unat (bk_'' s) \<le> 8 * unat (inptr_'' s) + 7"
    and ql: "(i + unat (bk_'' s)) div 8 \<le> length cs"
  shows "bk_loop \<bullet> s \<lbrace>\<lambda>r t. \<exists>b p. t = s\<lparr>bk_'' := b, inptr_'' := p\<rparr> \<and> rd_ok cs ((i + 7) div 8) t\<rbrace>"
proof -
  define K where "K = unat (bk_'' s)"
  define P where "P = unat (inptr_'' s)"
  define I where "I = (\<lambda>(v :: unit) (t :: lifted_globals). \<exists>b p. t = s\<lparr>bk_'' := b, inptr_'' := p\<rparr> \<and>
    unat b + 8 * (P - unat p) = K \<and> unat p \<le> P \<and> unat b \<le> 8 * unat p + 7)"
  show ?thesis
    unfolding bk_loop_def
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(v :: unit, t :: lifted_globals). unat (bk_'' t))"])
    subgoal by simp
    subgoal unfolding I_def K_def P_def using la by (intro exI[of _ "bk_'' s"] exI[of _ "inptr_'' s"]) simp
    subgoal premises q for v t
    proof -
      obtain b p where t: "t = s\<lparr>bk_'' := b, inptr_'' := p\<rparr>" and e: "unat b + 8 * (P - unat p) = K"
        and pP: "unat p \<le> P" and bp: "unat b \<le> 8 * unat p + 7"
        using q(2) unfolding I_def by blast
      have b8: "unat b < 8"
        using q(1) t by (simp add: word_le_nat_alt not_le)
      define x where "x = P - unat p"
      have Kx: "K = unat b + 8 * x"
        using e by (simp add: x_def)
      have "K mod 8 = unat b" "K div 8 = x"
        using Kx b8 by simp_all
      then have "unat b = unat (bk_'' s) mod 8" "unat p = unat (inptr_'' s) - unat (bk_'' s) div 8"
        using pP unfolding K_def P_def x_def by simp_all
      then show ?thesis
        using rd_ok_bk_inptr[OF dk la ql] t by blast
    qed
    subgoal premises q for v t
    proof -
      obtain b p where t: "t = s\<lparr>bk_'' := b, inptr_'' := p\<rparr>" and e: "unat b + 8 * (P - unat p) = K"
        and pP: "unat p \<le> P" and bp: "unat b \<le> 8 * unat p + 7"
        using q(2) unfolding I_def by blast
      have b8: "8 \<le> unat b"
        using q(1) t by (simp add: word_le_nat_alt)
      have p1: "1 \<le> unat p"
        using b8 bp by simp
      have ub: "unat (b - 8) = unat b - 8"
        using b8 by (simp add: unat_sub word_le_nat_alt)
      have up: "unat (p - 1) = unat p - 1"
        using p1 by (simp add: unat_sub word_le_nat_alt)
      have a1: "unat (b - 8) + 8 * (P - unat (p - 1)) = K"
        unfolding ub up using e pP p1 b8 by linarith
      have a2: "unat (p - 1) \<le> P"
        unfolding up using pP by linarith
      have a3: "unat (b - 8) \<le> 8 * unat (p - 1) + 7"
        unfolding ub up using bp p1 by linarith
      have Inew: "I () (s\<lparr>bk_'' := b - 8, inptr_'' := p - 1\<rparr>)"
        unfolding I_def using a1 a2 a3 by blast
      show ?thesis
        unfolding t
        apply runs_to_vcg
        using Inew ub b8 by (simp_all add: comp_def)
    qed
    done
qed

lemma bk_loop_correct:
  fixes s :: lifted_globals
  shows "bk_loop \<bullet> s \<lbrace>\<lambda>r t. \<exists>b p. t = s\<lparr>bk_'' := b, inptr_'' := p\<rparr>\<rbrace>"
proof -
  define I where "I = (\<lambda>(v :: unit) (t :: lifted_globals). \<exists>b p. t = s\<lparr>bk_'' := b, inptr_'' := p\<rparr>)"
  show ?thesis
    unfolding bk_loop_def
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(v :: unit, t :: lifted_globals). unat (bk_'' t))"])
    subgoal by simp
    subgoal unfolding I_def by (rule exI[of _ "bk_'' s"], rule exI[of _ "inptr_'' s"]) simp
    subgoal unfolding I_def by blast
    subgoal premises p for v t
    proof -
      obtain b q where t: "t = s\<lparr>bk_'' := b, inptr_'' := q\<rparr>"
        using p unfolding I_def by blast
      have b8: "8 \<le> b"
        using p t by simp
      have lt: "unat (b - 8) < unat b"
        using b8 by (simp add: unat_sub word_le_nat_alt)
      show ?thesis
        unfolding t I_def
        apply runs_to_vcg
         using lt apply (simp add: comp_def)
         apply (rule exI[of _ "b - 8"], rule exI[of _ "q - 1"])
         apply simp
        by (rule lt)
    qed
    done
qed

definition gi_tail :: "(int, int, lifted_globals) exn_monad" where
  "gi_tail = do {
     liftE bk_loop;
     modify (fresh_''_update (\<lambda>old. 0));
     ret \<leftarrow> liftE flush_window';
     throw 0
   }"

text \<open>Flushing the window writes only to \<open>dst\<close>; the input reader is kept.\<close>

lemma rd_ok_flush:
  assumes rd: "rd_ok cs q s" and m: "mem_ok s" and e: "out_erase t = out_erase s"
    and h: "\<forall>p. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow> heap_w8 t p = heap_w8 s p"
  shows "rd_ok cs q t"
proof -
  note sel = out_erase_sel[OF e] out_erase_sel2[OF e]
  note val = out_erase_valid[OF e]
  have sok: "src_ok cs s" and ib: "inb_ok cs q s"
    using rd by (simp_all add: rd_ok_def)
  have slen: "unat (src_len_'' s) = length cs"
    using sok by (simp add: src_ok_def)
  have dsrc: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (src_'' s) (unat (src_len_'' s)) (dst_'' s +\<^sub>p int j)"
    and din: "\<forall>j<unat (dst_cap_'' s). \<not> in_buf (inbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
    using m by (simp_all add: mem_ok_def)
  have hsrc: "heap_w8 t (src_'' s +\<^sub>p int k) = heap_w8 s (src_'' s +\<^sub>p int k)" if "k < length cs" for k
    using h not_in_buf_swap[OF dsrc] that slen by simp
  have hin: "\<forall>j<32768. heap_w8 t (inbuf_'' s +\<^sub>p int j) = heap_w8 s (inbuf_'' s +\<^sub>p int j)"
    using h not_in_buf_swap[OF din] by simp
  have "src_ok cs t"
    using sok hsrc unfolding src_ok_def bytes_at_def valid_buf_def by (simp add: sel val)
  moreover have "inb_ok cs q t"
    by (rule inb_ok_cong[OF ib]) (use hin in \<open>simp_all add: sel\<close>)
  ultimately show ?thesis
    by (simp add: rd_ok_def)
qed

lemma inb_ok_fresh_hu [simp]:
  "inb_ok cs q (fresh_''_update f s) = inb_ok cs q s" "inb_ok cs q (huft_used_''_update g s) = inb_ok cs q s"
  by (simp_all add: inb_ok_def inb_hist_def eof_ok_def)

lemma src_ok_fresh_hu [simp]:
  "src_ok cs (fresh_''_update f s) = src_ok cs s" "src_ok cs (huft_used_''_update g s) = src_ok cs s"
  by (simp_all add: src_ok_def bytes_at_def valid_buf_def)

lemma rd_ok_fresh [simp]: "rd_ok cs q (fresh_''_update f s) = rd_ok cs q s"
  by (simp add: rd_ok_def src_ok_def bytes_at_def valid_buf_def inb_ok_def inb_hist_def eof_ok_def)

lemma mem_ok_fresh [simp]: "mem_ok (fresh_''_update f s) = mem_ok s"
  by (simp add: mem_ok_def valid_buf_def)

lemma gi_tail_correct:
  fixes s :: lifted_globals
  assumes st: "dec_state cs i out s" and ql: "(i + 7) div 8 + 3 \<le> length cs"
  shows "gi_tail \<bullet> s \<lbrace>\<lambda>r t. r = Exn 0 \<and> unat (gz_dst_len_'' t) = length out \<and>
    (\<forall>j < length out. heap_w8 t (dst_'' s +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0 \<and>
    rd_ok cs ((i + 7) div 8) t \<and> sint (bytes_out_'' t) = int (length out) \<and> crc_of (crc_'' t) out \<and>
    out_erase t = out_erase (s\<lparr>bk_'' := bk_'' t, inptr_'' := inptr_'' t\<rparr>) \<and> mem_ok t\<rbrace>"
proof -
  have o: "out_ok out s" and m: "mem_ok s" and dk: "dec_ok cs i s"
    using st by (simp_all add: dec_state_def)
  have la: "unat (bk_'' s) \<le> 8 * unat (inptr_'' s) + 7"
    using dec_state_la[OF st] .
  have ql': "(i + unat (bk_'' s)) div 8 \<le> length cs"
  proof -
    have "unat (bk_'' s) \<le> 24" "(i + unat (bk_'' s)) mod 8 = 0"
      using dk by (simp_all add: dec_ok_def la_def)
    then show ?thesis
      using ql by linarith
  qed
  show ?thesis
    unfolding gi_tail_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF bk_loop_rd[OF dk la ql']])
    apply clarsimp
    subgoal premises q for b p
    proof -
      define u where "u = s\<lparr>bk_'' := b, inptr_'' := p, fresh_'' := 0\<rparr>"
      have raw: "out_raw out u" and mu: "mem_ok u"
        using o m unfolding u_def by (simp_all add: out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def)
      have ov: "gz_dst_overflow_'' u = 0"
        using raw by (simp add: out_raw_def)
      have ru: "rd_ok cs ((i + 7) div 8) u"
        using q unfolding u_def by simp
      show ?thesis
        apply runs_to_vcg
        apply (fold u_def)
        apply (rule runs_to_weaken[OF flush_window'_correct[OF raw mu]])
        subgoal premises w for r t
        proof -
          have e: "out_erase t = out_erase u"
            using w by simp
          note sel = out_erase_sel[OF e] and val = out_erase_valid[OF e]
          have "gz_dst_overflow_'' t = gz_dst_overflow_'' u"
            using arg_cong[OF e, of gz_dst_overflow_''] by (simp add: out_erase_def)
          moreover have "rd_ok cs ((i + 7) div 8) t"
            using rd_ok_flush[OF ru mu e] w by simp
          moreover have "mem_ok t"
            using mu unfolding mem_ok_def valid_buf_def sel val .
          moreover have "out_erase t = out_erase (s\<lparr>bk_'' := bk_'' t, inptr_'' := inptr_'' t\<rparr>)"
          proof -
            have "bk_'' t = b" "inptr_'' t = p"
              using out_erase_sel2[OF e] by (simp_all add: u_def)
            then show ?thesis
              using e by (simp add: u_def out_erase_def)
          qed
          ultimately show ?thesis
            using w ov by (simp add: u_def)
        qed
        done
    qed
    done
qed

subsection \<open>\<open>gzip_inflate\<close>\<close>

definition gi_body :: "(int, unit, lifted_globals) exn_monad" where
  "gi_body = do {
     modify (huft_used_''_update (\<lambda>old. 0));
     r \<leftarrow> liftE inflate_block';
     unless (r = 0) (throw r)
   }"

lemma gzip_inflate_split:
  "gzip_inflate' = do {
     modify (outcnt_''_update (\<lambda>old. 0));
     modify (bk_''_update (\<lambda>old. 0));
     modify (bb_''_update (\<lambda>old. 0));
     modify (fresh_''_update (\<lambda>old. 1));
     modify (huft_used_''_update (\<lambda>old. 0));
     r \<leftarrow> inflate_block';
     condition (\<lambda>s. r \<noteq> 0)
       (return r)
       (finally (do {
          ret \<leftarrow> whileLoop (\<lambda>ret s. inflate_e_'' s = 0 \<and> src_eof_'' s = 0) (\<lambda>ret. gi_body) ();
          gi_tail
        }))
   }"
  unfolding gzip_inflate'_def gi_body_def gi_tail_def bk_loop_def by (simp add: bind_assoc)

theorem gzip_inflate'_correct:
  fixes s :: lifted_globals
  assumes init: "dec_state cs i0 [] (s\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    and pv: "pool_valid s" and ib: "inflate_blocks (bytes_bits cs) i0 = Some (ts, iE)"
    and lz: "lz_decode ts [] = Some out" and room: "length out \<le> unat (dst_cap_'' s)"
    and ct: "ctabs_ok s" and ql: "(iE + 7) div 8 + 3 \<le> length cs"
  shows "gzip_inflate' \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<and> unat (gz_dst_len_'' t) = length out \<and>
    (\<forall>j < length out. heap_w8 t (dst_'' s +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0 \<and>
    rd_ok cs ((iE + 7) div 8) t \<and> sint (bytes_out_'' t) = int (length out) \<and> crc_of (crc_'' t) out \<and>
    mem_ok t \<and> dst_'' t = dst_'' s \<and> dst_cap_'' t = dst_cap_'' s)\<rbrace>"
proof -
  define BW where "BW = (\<lambda>t n. \<exists>i os ts. dec_state cs i os t \<and> inflate_blocks (bytes_bits cs) i = Some (ts, iE) \<and>
    lz_decode ts os = Some out \<and> n = iE - i)"
  define \<mu> where "\<mu> = (\<lambda>t. if inflate_e_'' t = 0 then Suc (LEAST n. BW t n) else 0)"
  define LI where "LI = (\<lambda>(r :: (int option, unit) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r \<noteq> Exn e) \<and>
    (\<forall>v. r = Result v \<longrightarrow> dst_cap_'' t = dst_cap_'' s \<and> dst_'' t = dst_'' s \<and> pool_valid t \<and> ctabs_ok t \<and>
       src_eof_'' t = 0 \<and> (inflate_e_'' t = 0 \<longrightarrow> (\<exists>n. BW t n)) \<and>
       (inflate_e_'' t \<noteq> 0 \<longrightarrow> dec_state cs iE out t)))"
  have ebE: "iE + 24 \<le> 8 * length cs"
  proof -
    have "iE \<le> 8 * ((iE + 7) div 8)"
      by presburger
    then show ?thesis
      using ql by linarith
  qed
  have post1: "LI (Result ()) t"
    if q: "dst_cap_'' t = dst_cap_'' s" "dst_'' t = dst_'' s" "pool_valid t" "ctabs_ok t"
      "inflate_e_'' t = 0 \<longrightarrow> (\<exists>i' os' ts'. dec_state cs i' os' t \<and> inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<and>
        lz_decode ts' os' = Some out \<and> i < i')"
      "inflate_e_'' t \<noteq> 0 \<longrightarrow> dec_state cs iE out t" for t i
  proof -
    have a: "inflate_e_'' t = 0 \<longrightarrow> (\<exists>n i os ts. dec_state cs i os t \<and>
        inflate_blocks (bytes_bits cs) i = Some (ts, iE) \<and> lz_decode ts os = Some out \<and> n = iE - i)"
    proof
      assume "inflate_e_'' t = 0"
      then obtain i' os' ts' where "dec_state cs i' os' t" "inflate_blocks (bytes_bits cs) i' = Some (ts', iE)"
        "lz_decode ts' os' = Some out"
        using q(5) by blast
      then show "\<exists>n i os ts. dec_state cs i os t \<and> inflate_blocks (bytes_bits cs) i = Some (ts, iE) \<and>
          lz_decode ts os = Some out \<and> n = iE - i"
        by blast
    qed
    have z: "src_eof_'' t = 0"
    proof (cases "inflate_e_'' t = 0")
      case True
      then obtain i' os' ts' where d: "dec_state cs i' os' t" "inflate_blocks (bytes_bits cs) i' = Some (ts', iE)"
        using q(5) by blast
      have "i' \<le> iE"
        using inflate_blocks_pos[OF d(2)] by simp
      then show ?thesis
        using d(1) ebE by (intro dec_ok_eof0[of cs i']) (simp_all add: dec_state_def)
    next
      case False
      then have "dec_state cs iE out t"
        using q(6) by simp
      then show ?thesis
        using ebE by (intro dec_ok_eof0[of cs iE]) (simp_all add: dec_state_def)
    qed
    show ?thesis
      unfolding LI_def BW_def using q(1-4,6) a z by simp
  qed
  show ?thesis
    unfolding gzip_inflate_split
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF block_step[OF _ ib lz]])
    subgoal using init by simp
    subgoal using room by simp
    subgoal by simp
    subgoal using pv by (simp add: pool_valid_def)
    subgoal using ct by (simp add: ctabs_ok_def tab16_def)
    subgoal by (rule ebE)
    subgoal premises p for r t1
    proof -
      have q1: "r = Result 0" "dst_cap_'' t1 = dst_cap_'' s" "dst_'' t1 = dst_'' s" "pool_valid t1" "ctabs_ok t1"
        "inflate_e_'' t1 = 0 \<longrightarrow> (\<exists>i' os' ts'. dec_state cs i' os' t1 \<and> inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<and>
          lz_decode ts' os' = Some out \<and> i0 < i')"
        "inflate_e_'' t1 \<noteq> 0 \<longrightarrow> dec_state cs iE out t1"
        using p by simp_all
      have L1: "LI (Result ()) t1"
        by (rule post1[OF q1(2-7)])
      show ?thesis
        unfolding q1(1)
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: unit, t :: lifted_globals). \<mu> t)"])
        subgoal by simp
        subgoal by (rule L1)
        subgoal premises x for v t
        proof -
          have dt: "dec_state cs iE out t" and dd: "dst_'' t = dst_'' s"
            using x unfolding LI_def by simp_all
          show ?thesis
            apply simp
            apply (rule runs_to_weaken[OF gi_tail_correct[OF dt ql]])
            using dd x unfolding LI_def by (auto dest: out_erase_sel)
        qed
        subgoal premises x for e t
          using x unfolding LI_def by simp
        subgoal premises x for v t
        proof -
          have e0: "inflate_e_'' t = 0" and ex: "\<exists>n. BW t n" and ct: "dst_cap_'' t = dst_cap_'' s"
            and dt: "dst_'' t = dst_'' s" and pvt: "pool_valid t" and ctt: "ctabs_ok t"
            using x unfolding LI_def by simp_all
          have wm: "BW t (LEAST n. BW t n)"
            using ex by (rule LeastI_ex)
          obtain i os ts' where w: "dec_state cs i os t" "inflate_blocks (bytes_bits cs) i = Some (ts', iE)"
            "lz_decode ts' os = Some out" "(LEAST n. BW t n) = iE - i"
            using wm unfolding BW_def by blast
          define t0 where "t0 = huft_used_''_update (\<lambda>old. 0) t"
          have st0: "dec_state cs i os t0"
            using w(1) unfolding t0_def by (simp add: dec_state_upd)
          have room0: "length out \<le> unat (dst_cap_'' t0)"
            using room ct unfolding t0_def by simp
          have us0: "unat (huft_used_'' t0) = 0"
            unfolding t0_def by simp
          have pv0: "pool_valid t0"
            using pvt unfolding t0_def by (simp add: pool_valid_upd)
          have ct0: "ctabs_ok t0"
            using ctt unfolding t0_def by (simp add: ctabs_ok_def tab16_def)
          note BS = block_step[OF st0 w(2,3) room0 us0 pv0 ct0 ebE]
          show ?thesis
            unfolding gi_body_def
            apply runs_to_vcg
            apply (fold t0_def)
            apply (rule runs_to_weaken[OF BS])
            subgoal premises y for r2 t2
            proof -
              have q2: "r2 = Result 0" "dst_cap_'' t2 = dst_cap_'' s" "dst_'' t2 = dst_'' s" "pool_valid t2" "ctabs_ok t2"
                "inflate_e_'' t2 = 0 \<longrightarrow> (\<exists>i' os' ts'. dec_state cs i' os' t2 \<and>
                   inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<and> lz_decode ts' os' = Some out \<and> i < i')"
                "inflate_e_'' t2 \<noteq> 0 \<longrightarrow> dec_state cs iE out t2"
                using y ct dt unfolding t0_def by simp_all
              have L2: "LI (Result ()) t2"
                by (rule post1[OF q2(2-7)])
              have M: "\<mu> t2 < \<mu> t"
              proof (cases "inflate_e_'' t2 = 0")
                case True
                then obtain i' os' ts'' where w2: "dec_state cs i' os' t2"
                  "inflate_blocks (bytes_bits cs) i' = Some (ts'', iE)" "lz_decode ts'' os' = Some out" "i < i'"
                  using q2(6) by blast
                have "i' \<le> iE"
                  using inflate_blocks_pos[OF w2(2)] by simp
                have "BW t2 (iE - i')"
                  unfolding BW_def using w2 by blast
                then have "(LEAST n. BW t2 n) \<le> iE - i'"
                  by (rule Least_le)
                then show ?thesis
                  unfolding \<mu>_def using True e0 w(4) w2(4) \<open>i' \<le> iE\<close> by simp
              next
                case False
                then show ?thesis
                  unfolding \<mu>_def using e0 by simp
              qed
              show ?thesis
                unfolding q2(1)
                apply simp
                apply runs_to_vcg
                using L2 M by simp
            qed
            done
        qed
        done
    qed
    done
qed

subsection \<open>The trailer\<close>

lemma crc_of_crc32: "crc_of c out \<Longrightarrow> c = ulg_of_u32 (crc32 out)"
proof (cases "out = []")
  case True
  then show "crc_of c out \<Longrightarrow> ?thesis"
    by (simp add: crc_of_Nil_iff crc32_def)
next
  case False
  assume co: "crc_of c out"
  obtain chs where c: "\<forall>ch \<in> set chs. ch \<noteq> []" "concat chs = out" "c = foldl crc_step 0 chs"
    using co unfolding crc_of_def by blast
  have "chs \<noteq> []"
    using c(2) False by auto
  then have "c = crc_step 0 out"
    using c foldl_crc_step by simp
  then show ?thesis
    by (simp add: crc_step_def crc32_def)
qed

text \<open>\<open>LG(buf, i)\<close> of the four bytes \<open>le32 w\<close> is \<open>w\<close>.\<close>

lemma scast_lo:
  fixes a b :: byte
  shows "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) a || (UCAST(8 \<rightarrow> 32 signed) b << 8)) =
    UCAST(8 \<rightarrow> addr_bitsize) a || (UCAST(8 \<rightarrow> addr_bitsize) b << 8)"
  by (rule bit_word_eqI) (auto simp: bit_simps min_def dest: bit_imp_le_length split: if_splits)

lemma lg_le32:
  fixes w :: "32 word"
  shows "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (le32 w ! 0) || (UCAST(8 \<rightarrow> 32 signed) (le32 w ! 1) << 8)) ||
    (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (le32 w ! 2) || (UCAST(8 \<rightarrow> 32 signed) (le32 w ! 3) << 8)) << 16) =
    ulg_of_u32 w"
  unfolding scast_lo le32_def
  by (rule bit_word_eqI) (auto simp: bit_simps dest: bit_imp_le_length split: nat_diff_split)

lemma trailer_check:
  fixes buf :: "8 word[8]"
  assumes b: "\<forall>j<8. buf.[j] = cs ! (q + j)" and ql: "q + 8 \<le> length cs"
    and tc: "take 4 (drop q cs) = le32 c" and tn: "take 4 (drop (q + 4) cs) = le32 l"
  shows "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[0]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[Suc 0]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[2]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[3]) << 8)) << 16) =
      ulg_of_u32 c"
    "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[4]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[5]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[6]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[7]) << 8)) << 16) =
      ulg_of_u32 l"
proof -
  have e1: "buf.[k] = le32 c ! k" if "k < 4" for k
  proof -
    have "take 4 (drop q cs) ! k = cs ! (q + k)"
      using that ql by simp
    then show ?thesis
      using b that tc by simp
  qed
  have e2: "buf.[k + 4] = le32 l ! k" if "k < 4" for k
  proof -
    have "take 4 (drop (q + 4) cs) ! k = cs ! (q + (k + 4))"
      using that ql by (simp add: add.commute add.left_commute)
    then show ?thesis
      using b that tn by simp
  qed
  have c: "buf.[0] = le32 c ! 0" "buf.[Suc 0] = le32 c ! Suc 0" "buf.[2] = le32 c ! 2" "buf.[3] = le32 c ! 3"
    using e1[of 0] e1[of 1] e1[of 2] e1[of 3] by simp_all
  have d: "buf.[4] = le32 l ! 0" "buf.[5] = le32 l ! Suc 0" "buf.[6] = le32 l ! 2" "buf.[7] = le32 l ! 3"
    using e2[of 0] e2[of 1] e2[of 2] e2[of 3] by simp_all
  show "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[0]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[Suc 0]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[2]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[3]) << 8)) << 16) =
      ulg_of_u32 c"
    unfolding c using lg_le32[of c] by simp
  show "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[4]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[5]) << 8)) ||
      (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (buf.[6]) || (UCAST(8 \<rightarrow> 32 signed) (buf.[7]) << 8)) << 16) =
      ulg_of_u32 l"
    unfolding d using lg_le32[of l] by simp
qed

lemma hd_frame_eq:
  assumes "hd_frame s t"
  shows "t = s\<lparr>heap_w8 := heap_w8 t, bb_'' := bb_'' t, bk_'' := bk_'' t, inptr_'' := inptr_'' t,
    insize_'' := insize_'' t, src_pos_'' := src_pos_'' t, src_eof_'' := src_eof_'' t, crc_'' := crc_'' t\<rparr>"
proof -
  have e: "(dec_erase t)\<lparr>crc_'' := 0\<rparr> = (dec_erase s)\<lparr>crc_'' := 0\<rparr>"
    using assms by (simp add: hd_frame_def)
  have "t = ((dec_erase t)\<lparr>crc_'' := 0\<rparr>)\<lparr>heap_w8 := heap_w8 t, bb_'' := bb_'' t, bk_'' := bk_'' t,
      inptr_'' := inptr_'' t, insize_'' := insize_'' t, src_pos_'' := src_pos_'' t, src_eof_'' := src_eof_'' t, crc_'' := crc_'' t\<rparr>"
    by (simp add: dec_erase_def)
  also have "\<dots> = ((dec_erase s)\<lparr>crc_'' := 0\<rparr>)\<lparr>heap_w8 := heap_w8 t, bb_'' := bb_'' t, bk_'' := bk_'' t,
      inptr_'' := inptr_'' t, insize_'' := insize_'' t, src_pos_'' := src_pos_'' t, src_eof_'' := src_eof_'' t, crc_'' := crc_'' t\<rparr>"
    unfolding e ..
  also have "\<dots> = s\<lparr>heap_w8 := heap_w8 t, bb_'' := bb_'' t, bk_'' := bk_'' t, inptr_'' := inptr_'' t,
      insize_'' := insize_'' t, src_pos_'' := src_pos_'' t, src_eof_'' := src_eof_'' t, crc_'' := crc_'' t\<rparr>"
    by (simp add: dec_erase_def)
  finally show ?thesis .
qed

lemma len_eq_of_nat: "len_eq (ulg_of_u32 (word_of_nat n :: 32 word)) (int n)"
  by (rule len_eq_nat)

subsection \<open>\<open>unzip\<close>: the decompressor\<close>

lemma trailer_loop:
  fixes buf0 :: "8 word[8]"
  assumes rd: "rd_ok cs q s" and ql: "q + 8 \<le> length cs"
  shows "whileLoop (\<lambda>(buf, i) s. i < 8)
     (\<lambda>(buf, i). do {
        c \<leftarrow> get_byte';
        guard (\<lambda>_. 0 \<le> i);
        return (Arrays.update buf (nat i) c, i + 1)
      }) (buf0, 0) \<bullet> s \<lbrace>\<lambda>r t. \<exists>buf. r = Result (buf, 8) \<and> (\<forall>j<8. buf.[j] = cs ! (q + j)) \<and> dec_frame s t \<and>
        rd_ok cs (q + 8) t\<rbrace>"
proof -
  define I where "I = (\<lambda>(buf :: 8 word[8], i :: int) (t :: lifted_globals). \<exists>k. i = int k \<and> k \<le> 8 \<and>
    rd_ok cs (q + k) t \<and> (\<forall>j<k. buf.[j] = cs ! (q + j)) \<and> dec_frame s t)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>((buf, i), t). nat (8 - i))"])
    subgoal by simp
    subgoal unfolding I_def using rd by simp
    subgoal for r t
      unfolding I_def by (cases r) (auto simp: not_less)
    subgoal for r t
    proof -
      assume c: "(case r of (buf, i) \<Rightarrow> \<lambda>s. i < 8) t" and inv: "I r t"
      obtain buf i where r: "r = (buf, i)"
        by (cases r)
      obtain k where k: "i = int k" "k \<le> 8" and rdk: "rd_ok cs (q + k) t" and bk: "\<forall>j<k. buf.[j] = cs ! (q + j)"
        and fr: "dec_frame s t"
        using inv unfolding I_def r by auto
      have k8: "k < 8"
        using c k r by simp
      have pb: "pbyte8 cs (q + k) = cs ! (q + k)"
        using ql k8 by (simp add: pbyte8_def)
      show ?thesis
        unfolding r
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF get_byte'_correct[OF rdk]])
        apply clarsimp
        apply runs_to_vcg
        subgoal using k by simp
        subgoal for t'
        proof -
          assume r1: "rd_ok cs (Suc (q + k)) t'" and f1: "dec_frame t t'"
          have nk: "nat i = k"
            using k by simp
          have bu: "\<forall>j<Suc k. (Arrays.update buf k (cs ! (q + k))).[j] = cs ! (q + j)"
            using bk k8 by (auto simp: less_Suc_eq)
          show ?thesis
            unfolding I_def
            apply (simp only: prod.case)
            apply (rule exI[of _ "Suc k"])
            using r1 dec_frame_trans[OF fr f1] bu k k8 pb nk by simp
        qed
        subgoal using k k8 by simp
        done
    qed
    done
qed

theorem unzip'_correct:
  fixes s :: lifted_globals and inp outp :: "8 word ptr" and n cap :: ulg and work :: "gz_work_C ptr"
  defines "ib \<equiv> inbuf_C (heap_gz_work_C s work)" and "wd \<equiv> window_C (heap_gz_work_C s work)"
    and "hpl \<equiv> huft_pool_C (heap_gz_work_C s work)" and "hb \<equiv> hdr_C (heap_gz_work_C s work)"
  assumes wv: "IS_VALID(gz_work_C) s work"
    and src: "bytes_at s inp cs" "unat n = length cs" "\<forall>k < length cs. \<not> in_buf ib 32768 (inp +\<^sub>p int k)"
    and bufs: "valid_buf s ib 32768" "valid_buf s wd 32768" "valid_buf s outp (unat cap)"
    and disj: "\<forall>j < 32768. \<not> in_buf ib 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf inp (length cs) (wd +\<^sub>p int j) \<and>
        \<not> in_buf outp (unat cap) (wd +\<^sub>p int j)"
      "\<forall>j < unat cap. \<not> in_buf ib 32768 (outp +\<^sub>p int j) \<and> \<not> in_buf inp (length cs) (outp +\<^sub>p int j)"
    and hdr: "\<forall>j < 13. IS_VALID(8 word) s (hb +\<^sub>p int j) \<and> \<not> in_buf ib 32768 (hb +\<^sub>p int j) \<and>
        \<not> in_buf inp (length cs) (hb +\<^sub>p int j)"
    and pool: "\<forall>x < 0x4000. IS_VALID(huft_C) s (hpl +\<^sub>p int x)"
    and sp: "gunzip cs = Some (out, m)" and room: "length out \<le> unat cap" and cap: "unat cap \<le> 2 ^ 62"
    and ct: "ctabs_ok s"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = length out \<and>
     (\<forall>j < length out. heap_w8 t (outp +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0)\<rbrace>"
proof -
  obtain h ts iE where gh: "gz_header cs = Some h" and ibk: "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)"
    and lz: "lz_decode ts [] = Some out" and tl: "(iE + 7) div 8 + 8 \<le> length cs"
    and tc: "take 4 (drop ((iE + 7) div 8) cs) = le32 (crc32 out)"
    and tn: "take 4 (drop ((iE + 7) div 8 + 4) cs) = le32 (word_of_nat (length out))"
    using sp unfolding gunzip_def by (auto simp: bind_eq_Some_conv split: if_splits)
  define S1 where "S1 = s\<lparr>inbuf_'' := ib, window_'' := wd, huft_pool_'' := hpl, hdr_'' := hb, src_'' := inp,
    src_len_'' := n, src_pos_'' := 0, src_eof_'' := 0, dst_'' := outp, dst_cap_'' := cap, gz_dst_len_'' := 0,
    gz_dst_overflow_'' := 0, inptr_'' := 0, insize_'' := 0, outcnt_'' := 0, bytes_out_'' := 0\<rparr>"
  have rd1: "rd_ok cs 0 S1"
    using src bufs unfolding S1_def
    by (simp add: rd_ok_def src_ok_def inb_ok_def inb_hist_def eof_ok_def bytes_at_def valid_buf_def not_in_buf_swap)
  have hd1: "hdr_ok cs S1"
    using hdr unfolding S1_def by (simp add: hdr_ok_def)
  show ?thesis
    unfolding unzip'_def
    apply runs_to_vcg
    subgoal by (rule wv)
    apply (fold ib_def wd_def hpl_def hb_def)
    apply (fold S1_def)
    apply (rule runs_to_weaken[OF get_method'_correct[OF rd1 hd1 gh]])
    apply clarsimp
    subgoal premises p for x t
    proof -
      have rdt: "rd_ok cs h t" and frt: "hd_frame S1 t"
        using p by simp_all
      have te: "t = S1\<lparr>heap_w8 := heap_w8 t, bb_'' := bb_'' t, bk_'' := bk_'' t, inptr_'' := inptr_'' t,
          insize_'' := insize_'' t, src_pos_'' := src_pos_'' t, src_eof_'' := src_eof_'' t, crc_'' := crc_'' t\<rparr>"
        by (rule hd_frame_eq[OF frt])
      have tf: "window_'' t = wd" "dst_'' t = outp" "dst_cap_'' t = cap" "inbuf_'' t = ib" "src_'' t = inp"
        "src_len_'' t = n" "gz_dst_len_'' t = 0" "gz_dst_overflow_'' t = 0" "outcnt_'' t = 0" "bytes_out_'' t = 0"
        "huft_pool_'' t = hpl" "heap_typing t = heap_typing s" "heap_w16 t = heap_w16 s"
        using arg_cong[OF te, of window_''] arg_cong[OF te, of dst_''] arg_cong[OF te, of dst_cap_'']
          arg_cong[OF te, of inbuf_''] arg_cong[OF te, of src_''] arg_cong[OF te, of src_len_'']
          arg_cong[OF te, of gz_dst_len_''] arg_cong[OF te, of gz_dst_overflow_''] arg_cong[OF te, of outcnt_'']
          arg_cong[OF te, of bytes_out_''] arg_cong[OF te, of huft_pool_''] arg_cong[OF te, of heap_typing]
          arg_cong[OF te, of heap_w16]
        by (simp_all add: S1_def)
      have h8: "8 * h \<le> iE"
        using inflate_blocks_pos[OF ibk] by simp
      have e0: "src_eof_'' t = 0"
        using rd_ok_eof0[OF rdt] h8 tl by simp
      define T where "T = t\<lparr>crc_'' := 0\<rparr>"
      have sokT: "src_ok cs T" and ibT: "inb_ok cs h T"
        using rdt by (simp_all add: rd_ok_def T_def)
      have init: "dec_state cs (8 * h) [] (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
        unfolding dec_state_def
      proof (intro conjI)
        show "dec_ok cs (8 * h) (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
          using sokT ibT by (simp add: dec_ok_def la_def buf_ok_def pbits_def)
        show "out_ok [] (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
          using tf by (simp add: out_ok_def out_raw_def out_hist_def T_def crc_of_Nil)
        show "mem_ok (T\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
          using tf bufs disj cap src(2) by (simp add: mem_ok_def valid_buf_def T_def)
      qed
      have pvT: "pool_valid T"
        using tf pool by (simp add: pool_valid_def T_def)
      have ctT: "ctabs_ok T"
        using tf ct ctabs_ok_cong[of T s] by (simp add: T_def)
      have roomT: "length out \<le> unat (dst_cap_'' T)"
        using tf room by (simp add: T_def)
      have qlT: "(iE + 7) div 8 + 3 \<le> length cs"
        using tl by simp
      show ?thesis
        apply (rule runs_to_condition)
        subgoal using e0 by simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF updcrc_null])
        apply clarsimp
        apply (fold T_def)
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF gzip_inflate'_correct[OF init pvT ibk lz roomT ctT qlT]])
        apply clarsimp
        apply (rule runs_to_condition)
        subgoal premises w for ta
        proof -
          have "src_eof_'' ta = 0"
            using w tl by (intro rd_ok_eof0[of cs "(iE + 7) div 8"]) (simp_all add: T_def)
          then show ?thesis using w by simp
        qed
        apply runs_to_vcg
        subgoal using tf room cap by (simp add: LONG_MAX_def)
        subgoal using tf room cap by (simp add: LONG_MAX_def)
        subgoal premises w for ta
        proof -
          define q where "q = (iE + 7) div 8"
          have rdq: "rd_ok cs q ta" and mta: "mem_ok ta" and dta: "dst_'' ta = outp" and cta: "dst_cap_'' ta = cap"
            and lta: "unat (gz_dst_len_'' ta) = length out" and ova: "gz_dst_overflow_'' ta = 0"
            and hta: "\<forall>j<length out. heap_w8 ta (outp +\<^sub>p int j) = out ! j"
            and bta: "sint (bytes_out_'' ta) = int (length out)" and cra: "crc_of (crc_'' ta) out"
            using w tf by (simp_all add: q_def T_def)
          have q8: "q + 8 \<le> length cs"
            using tl by (simp add: q_def)
          have crc: "crc_'' ta = ulg_of_u32 (crc32 out)"
            using crc_of_crc32[OF cra] .
          have din: "\<forall>j<unat cap. \<not> in_buf (inbuf_'' ta) 32768 (outp +\<^sub>p int j)"
            using mta dta cta by (simp add: mem_ok_def)
          show ?thesis
            apply (rule runs_to_weaken[OF trailer_loop[OF rdq q8]])
            apply clarsimp
            subgoal premises z for tb buf
            proof -
              have b: "\<forall>j<8. buf.[j] = cs ! (q + j)" and fz: "dec_frame ta tb"
                using z by simp_all
              have e0b: "src_eof_'' tb = 0"
                using z q8 by (intro rd_ok_eof0[of cs "q + 8"]) simp_all
              note tcq = trailer_check[OF b q8 tc[folded q_def] tn[folded q_def]]
              have er: "dec_erase tb = dec_erase ta"
                using fz by (simp add: dec_frame_def)
              have gl: "gz_dst_len_'' tb = gz_dst_len_'' ta" "gz_dst_overflow_'' tb = gz_dst_overflow_'' ta"
                using arg_cong[OF er, of gz_dst_len_''] arg_cong[OF er, of gz_dst_overflow_'']
                by (simp_all add: dec_erase_def)
              have ho: "heap_w8 tb (outp +\<^sub>p int j) = out ! j" if "j < length out" for j
              proof -
                have "\<not> in_buf (inbuf_'' ta) 32768 (outp +\<^sub>p int j)"
                  using din that room by simp
                then show ?thesis
                  using fz hta that by (simp add: dec_frame_def)
              qed
              have bs: "buf.[0] = cs ! q" "buf.[Suc 0] = cs ! Suc q" "buf.[2] = cs ! Suc (Suc q)"
                  "buf.[3] = cs ! (q + 3)" "buf.[4] = cs ! (q + 4)" "buf.[5] = cs ! (q + 5)"
                  "buf.[6] = cs ! (q + 6)" "buf.[7] = cs ! (q + 7)"
                using b by (simp_all add: numeral_eq_Suc)
              have tcs: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! q) || (UCAST(8 \<rightarrow> 32 signed) (cs ! Suc q) << 8)) ||
                  (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! Suc (Suc q)) || (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 3)) << 8)) << 16) =
                  ulg_of_u32 (crc32 out)"
                  "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 4)) || (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 5)) << 8)) ||
                  (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 6)) || (UCAST(8 \<rightarrow> 32 signed) (cs ! (q + 7)) << 8)) << 16))
                  (sint (bytes_out_'' ta))"
                using tcq len_eq_of_nat[of "length out"] bta unfolding bs by simp_all
              have u: "unat (cs ! (q + 3)) < 8388608" "unat (cs ! Suc q) < 8388608"
                  "unat (cs ! (q + 7)) < 8388608" "unat (cs ! (q + 5)) < 8388608"
                using unat_lt2p[of "cs ! (q + 3)"] unat_lt2p[of "cs ! Suc q"] unat_lt2p[of "cs ! (q + 7)"]
                  unat_lt2p[of "cs ! (q + 5)"] by simp_all
              show ?thesis
                apply runs_to_vcg
                using tcs u gl lta ova ho crc tf e0b apply (simp_all add: getcrc'_def)
                apply (rule runs_to_condition)
                subgoal using e0b by simp
                apply runs_to_vcg
                using gl lta ova ho by simp_all
            qed
            done
        qed
        done
    qed
    done
qed

end

end
