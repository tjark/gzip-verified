theory Unzip
  imports Unzip_Inflate_Block
begin

section \<open>The whole decoder\<close>

subsection \<open>The position in the bit stream never decreases\<close>

lemma get_bits_pos: "get_bits bs i n = Some (v, j) \<Longrightarrow> j = i + n"
  by (simp add: get_bits_def split: if_splits)

lemma decode_sym_pos: "decode_sym ls bs i = Some (s, j) \<Longrightarrow> i \<le> j"
  by (auto elim: decode_symE)

lemma inflate_codes_pos:
  assumes "inflate_codes lt dt bs i = Some y"
  shows "i \<le> snd y"
  apply (rule inflate_codes.raw_induct[where P = "\<lambda>lt dt bs i y. i \<le> snd y", OF _ assms])
  subgoal premises p for f lt dt bs i y
  proof -
    obtain z where z: "decode_sym lt bs i = Some z" and r: "(case z of (s, i) \<Rightarrow>
        if s < 256 then do { (ts, i) \<leftarrow> f lt dt bs i; Some (Lit (word_of_nat s) # ts, i) }
        else if s = 256 then Some ([], i)
        else if s < 286 then do {
          (e, i) \<leftarrow> get_bits bs i (len_extra ! (s - 257));
          (d, i) \<leftarrow> decode_sym dt bs i;
          if d < 30 then do {
            (e', i) \<leftarrow> get_bits bs i (dist_extra ! d);
            (ts, i) \<leftarrow> f lt dt bs i;
            Some (Copy (len_base ! (s - 257) + e) (dist_base ! d + e') # ts, i)
          } else None
        } else None) = Some y"
      using p(2) by (auto simp: bind_eq_Some_conv)
    obtain sy j where zj: "z = (sy, j)"
      by (cases z)
    have ij: "i \<le> j"
      using decode_sym_pos z zj by blast
    show ?thesis
      using r ij unfolding zj
      by (auto simp: bind_eq_Some_conv split: if_splits dest!: p(1) get_bits_pos decode_sym_pos)
  qed
  done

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

context gzip_core_global_addresses
begin

subsection \<open>The block loop\<close>

lemma block_step:
  fixes s :: lifted_globals
  assumes st: "dec_state cs i os s"
    and ib: "inflate_blocks (bytes_bits cs) i = Some (ts, iE)" and lz: "lz_decode ts os = Some out"
    and room: "length out \<le> unat (dst_cap_'' s)" and us: "unat (huft_used_'' s) = 0" and pv: "pool_valid s"
    and ct: "ctabs_ok s"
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
  note BC = inflate_block'_correct[OF st 1(1,2) dec l1 room2 us _ pv ct]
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

lemma gi_tail_correct:
  fixes s :: lifted_globals
  assumes st: "dec_state cs i out s"
  shows "gi_tail \<bullet> s \<lbrace>\<lambda>r t. r = Exn 0 \<and> unat (gz_dst_len_'' t) = length out \<and>
    (\<forall>j < length out. heap_w8 t (dst_'' s +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0\<rbrace>"
proof -
  have o: "out_ok out s" and m: "mem_ok s"
    using st by (simp_all add: dec_state_def)
  show ?thesis
    unfolding gi_tail_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF bk_loop_correct])
    apply clarsimp
    subgoal premises q for b p
    proof -
      define u where "u = s\<lparr>bk_'' := b, inptr_'' := p, fresh_'' := 0\<rparr>"
      have raw: "out_raw out u" and mu: "mem_ok u"
        using o m unfolding u_def by (simp_all add: out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def)
      have ov: "gz_dst_overflow_'' u = 0"
        using raw by (simp add: out_raw_def)
      show ?thesis
        apply runs_to_vcg
        apply (fold u_def)
        apply (rule runs_to_weaken[OF flush_window'_correct[OF raw mu]])
        subgoal premises w for r t
        proof -
          have e: "out_erase t = out_erase u"
            using w by simp
          have "gz_dst_overflow_'' t = gz_dst_overflow_'' u"
            using arg_cong[OF e, of gz_dst_overflow_''] by (simp add: out_erase_def)
          then show ?thesis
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
          ret \<leftarrow> whileLoop (\<lambda>ret s. inflate_e_'' s = 0) (\<lambda>ret. gi_body) ();
          gi_tail
        }))
   }"
  unfolding gzip_inflate'_def gi_body_def gi_tail_def bk_loop_def by (simp add: bind_assoc)

theorem gzip_inflate'_correct:
  fixes s :: lifted_globals
  assumes init: "dec_state cs 0 [] (s\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    and pv: "pool_valid s" and sp: "inflate cs = Some out" and room: "length out \<le> unat (dst_cap_'' s)"
    and ct: "ctabs_ok s"
  shows "gzip_inflate' \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<and> unat (gz_dst_len_'' t) = length out \<and>
    (\<forall>j < length out. heap_w8 t (dst_'' s +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0)\<rbrace>"
proof -
  obtain ts iE where ib: "inflate_blocks (bytes_bits cs) 0 = Some (ts, iE)" and lz: "lz_decode ts [] = Some out"
    using sp unfolding inflate_def by (auto simp: bind_eq_Some_conv)
  define BW where "BW = (\<lambda>t n. \<exists>i os ts. dec_state cs i os t \<and> inflate_blocks (bytes_bits cs) i = Some (ts, iE) \<and>
    lz_decode ts os = Some out \<and> n = iE - i)"
  define \<mu> where "\<mu> = (\<lambda>t. if inflate_e_'' t = 0 then Suc (LEAST n. BW t n) else 0)"
  define LI where "LI = (\<lambda>(r :: (int option, unit) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r \<noteq> Exn e) \<and>
    (\<forall>v. r = Result v \<longrightarrow> dst_cap_'' t = dst_cap_'' s \<and> dst_'' t = dst_'' s \<and> pool_valid t \<and> ctabs_ok t \<and>
       (inflate_e_'' t = 0 \<longrightarrow> (\<exists>n. BW t n)) \<and>
       (inflate_e_'' t \<noteq> 0 \<longrightarrow> dec_state cs iE out t)))"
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
    show ?thesis
      unfolding LI_def BW_def using q(1-4,6) a by simp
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
    subgoal premises p for r t1
    proof -
      have q1: "r = Result 0" "dst_cap_'' t1 = dst_cap_'' s" "dst_'' t1 = dst_'' s" "pool_valid t1" "ctabs_ok t1"
        "inflate_e_'' t1 = 0 \<longrightarrow> (\<exists>i' os' ts'. dec_state cs i' os' t1 \<and> inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<and>
          lz_decode ts' os' = Some out \<and> 0 < i')"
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
            apply (rule runs_to_weaken[OF gi_tail_correct[OF dt]])
            using dd by auto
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
          note BS = block_step[OF st0 w(2,3) room0 us0 pv0 ct0]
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

subsection \<open>\<open>unzip\<close>: the decompressor\<close>

theorem unzip'_correct:
  fixes s :: lifted_globals and inp outp :: "8 word ptr" and n cap :: "32 word" and work :: "gz_work_C ptr"
  defines "ib \<equiv> inbuf_C (heap_gz_work_C s work)" and "wd \<equiv> window_C (heap_gz_work_C s work)"
    and "hpl \<equiv> huft_pool_C (heap_gz_work_C s work)"
  assumes wv: "IS_VALID(gz_work_C) s work"
    and src: "bytes_at s inp cs" "unat n = length cs" "\<forall>k < length cs. \<not> in_buf ib 32768 (inp +\<^sub>p int k)"
    and bufs: "valid_buf s ib 32768" "valid_buf s wd 32768" "valid_buf s outp (unat cap)"
    and disj: "\<forall>j < 32768. \<not> in_buf ib 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf inp (length cs) (wd +\<^sub>p int j) \<and>
        \<not> in_buf outp (unat cap) (wd +\<^sub>p int j)"
      "\<forall>j < unat cap. \<not> in_buf ib 32768 (outp +\<^sub>p int j) \<and> \<not> in_buf inp (length cs) (outp +\<^sub>p int j)"
    and pool: "\<forall>x < 0x4000. IS_VALID(huft_C) s (hpl +\<^sub>p int x)"
    and sp: "inflate cs = Some out" and room: "length out \<le> unat cap" and ct: "ctabs_ok s"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = length out \<and>
     (\<forall>j < length out. heap_w8 t (outp +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0)\<rbrace>"
proof -
  define s1 where "s1 = s\<lparr>inbuf_'' := ib, window_'' := wd, huft_pool_'' := hpl, src_'' := inp, src_len_'' := n,
    src_pos_'' := 0, dst_'' := outp, dst_cap_'' := cap, gz_dst_len_'' := 0, gz_dst_overflow_'' := 0,
    inptr_'' := 0, insize_'' := 0, outcnt_'' := 0\<rparr>"
  define s2 where "s2 = s1\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>"
  have bb: "\<And>p. bytes_at s2 p = bytes_at s p" "\<And>p k. valid_buf s2 p k = valid_buf s p k"
    by (simp_all add: s2_def s1_def bytes_at_def valid_buf_def fun_eq_iff)
  have init: "dec_state cs 0 [] s2"
    unfolding dec_state_def
  proof (intro conjI)
    show "dec_ok cs 0 s2"
      unfolding dec_ok_def src_ok_def inb_ok_def buf_ok_def
      using src bufs bb by (simp add: s2_def s1_def pbits_def)
    show "out_ok [] s2"
      unfolding out_ok_def out_raw_def out_hist_def by (simp add: s2_def s1_def)
    show "mem_ok s2"
      unfolding mem_ok_def using bufs disj bb src(2) by (simp add: s2_def s1_def)
  qed
  have init': "dec_state cs 0 [] (s1\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    using init unfolding s2_def .
  have pv: "pool_valid s1"
    unfolding pool_valid_def using pool by (simp add: s1_def)
  have room1: "length out \<le> unat (dst_cap_'' s1)"
    using room by (simp add: s1_def)
  have ct1: "ctabs_ok s1"
    using ct by (simp add: s1_def ctabs_ok_def tab16_def)
  note GI = gzip_inflate'_correct[OF init' pv sp room1 ct1]
  show ?thesis
    unfolding unzip'_def
    apply runs_to_vcg
    subgoal by (rule wv)
    apply (fold ib_def wd_def hpl_def)
    apply (fold s1_def)
    apply (rule runs_to_weaken[OF GI])
    by (auto simp: s1_def)
qed

end

end
