theory Unzip_Total_Top
  imports Gzip.Unzip_Total_Block Unzip
begin

section \<open>\<open>gzip_inflate\<close> and \<open>unzip\<close> on any input\<close>

context gzip_all_global_addresses
begin

lemma dec_state_eof_pos: "dec_state cs obs i os t \<Longrightarrow> src_eof_'' t = 0 \<Longrightarrow> i \<le> 8 * length cs"
  by (rule statel_eof_pos) (simp_all add: dec_state_statel)

lemma dec_state_jpos: "dec_state cs obs i os t \<Longrightarrow> src_eof_'' t = 0 \<Longrightarrow> i = jpos t (bk_'' t)"
  by (rule statel_jpos) (simp_all add: dec_state_statel)

lemma blk_decT_eq: "blk_decT = blk_dec"
  by (simp add: fun_eq_iff blk_decT_def blk_dec_def)

lemma inflate_blocks_blk:
  "inflate_blocks bs i = do {
     (fin, i) \<leftarrow> get_bits bs i 1;
     (ty, i) \<leftarrow> get_bits bs i 2;
     (ts, i) \<leftarrow> blk_dec ty bs i;
     if fin = 1 then Some (ts, i) else do {
       (ts', i) \<leftarrow> inflate_blocks bs i;
       Some (ts @ ts', i)
     }
   }"
  unfolding blk_dec_def by (rule inflate_blocks.simps)

lemma inflate_blocks_step:
  assumes b: "i + 3 \<le> 8 * length cs"
    and d: "blk_dec (pbits cs (i + 1) 2) (bytes_bits cs) (i + 3) = Some (tk, i')"
  shows "pbits cs i 1 = 1 \<Longrightarrow> inflate_blocks (bytes_bits cs) i = Some (tk, i')"
    "pbits cs i 1 \<noteq> 1 \<Longrightarrow> inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<Longrightarrow>
       inflate_blocks (bytes_bits cs) i = Some (tk @ ts', iE)"
proof -
  have g1: "get_bits (bytes_bits cs) i 1 = Some (pbits cs i 1, i + 1)"
    by (rule pbits_get_bits) (use b in simp)
  have g2: "get_bits (bytes_bits cs) (i + 1) 2 = Some (pbits cs (i + 1) 2, i + 3)"
    using pbits_get_bits[of "i + 1" 2 cs] b by simp
  show "pbits cs i 1 = 1 \<Longrightarrow> inflate_blocks (bytes_bits cs) i = Some (tk, i')"
    using g1 g2 d by (subst inflate_blocks_blk) simp
  show "pbits cs i 1 \<noteq> 1 \<Longrightarrow> inflate_blocks (bytes_bits cs) i' = Some (ts', iE) \<Longrightarrow>
      inflate_blocks (bytes_bits cs) i = Some (tk @ ts', iE)"
    using g1 g2 d by (subst inflate_blocks_blk) simp
qed

subsection \<open>The tail of \<open>gzip_inflate\<close>\<close>

lemma gi_tailT:
  fixes s :: lifted_globals
  assumes st: "dec_state cs obs i out s"
  shows "gi_tail \<bullet> s \<lbrace>\<lambda>r t. r = Exn 0 \<and> src_eof_'' t = src_eof_'' s \<and> dst_'' t = dst_'' s \<and>
    dst_cap_'' t = dst_cap_'' s \<and>
    (src_eof_'' s = 0 \<longrightarrow> dst_hold (obs @ out) t \<and>
      rd_ok cs ((i + 7) div 8) t \<and> sint (bytes_out_'' t) = int (length obs + length out) \<and> crc_of (crc_'' t) out \<and>
      mem_ok t \<and> gfr s t)\<rbrace>"
proof -
  have o: "out_ok obs out s" and m: "mem_ok s" and dk: "dec_ok cs i s"
    using st by (simp_all add: dec_state_def)
  have la: "unat (bk_'' s) \<le> 8 * unat (inptr_'' s) + 7"
    using dec_state_la[OF st] .
  show ?thesis
  proof (cases "src_eof_'' s = 0")
    case True
    have ql': "(i + unat (bk_'' s)) div 8 \<le> length cs"
      using dk True by (simp add: dec_ok_def inb_ok_def eof_ok_def not_less)
    show ?thesis
      unfolding gi_tail_def
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF bk_loop_rd[OF dk la ql']])
      apply clarsimp
      subgoal premises q for b p
      proof -
        define u where "u = s\<lparr>bk_'' := b, inptr_'' := p, fresh_'' := 0\<rparr>"
        have raw: "out_raw obs out u" and mu: "mem_ok u"
          using o m unfolding u_def by (simp_all add: out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def)
        have e0: "src_eof_'' u = 0"
          using True by (simp add: u_def)
        have ru: "src_ok cs u \<and> inb_ok cs ((i + 7) div 8) u"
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
            have "rd_ok cs ((i + 7) div 8) t"
              using rd_ok_flush[OF ru mu e] w by simp
            moreover have "mem_ok t"
              using mu unfolding mem_ok_def valid_buf_def sel val .
            moreover have "src_eof_'' t = src_eof_'' s"
              using out_erase_sel2(6)[OF e] by (simp add: u_def)
            moreover have "gfr s t"
              using gfr_out[OF e] by (simp add: u_def)
            ultimately show ?thesis
              using w sel True e0 by (simp add: u_def)
          qed
          done
      qed
      done
  next
    case False
    show ?thesis
      unfolding gi_tail_def
      apply runs_to_vcg
      apply (rule runs_to_weaken[OF bk_loop_correct])
      apply clarsimp
      subgoal premises q for b p
      proof -
        define u where "u = s\<lparr>bk_'' := b, inptr_'' := p, fresh_'' := 0\<rparr>"
        have raw: "out_raw obs out u" and mu: "mem_ok u"
          using o m unfolding u_def by (simp_all add: out_ok_def out_raw_def out_hist_def mem_ok_def valid_buf_def)
        show ?thesis
          apply runs_to_vcg
          apply (fold u_def)
          apply (rule runs_to_weaken[OF flush_window'_correct[OF raw mu]])
          subgoal premises w for r t
          proof -
            have e: "out_erase t = out_erase u"
              using w by simp
            note sel = out_erase_sel[OF e]
            have "src_eof_'' t = src_eof_'' s"
              using out_erase_sel2(6)[OF e] by (simp add: u_def)
            then show ?thesis
              using sel False by (simp add: u_def)
          qed
          done
      qed
      done
  qed
qed

subsection \<open>One block\<close>

lemma block_stepT:
  fixes t :: lifted_globals
  assumes st: "dec_state cs obs i os t" and e0: "src_eof_'' t = 0" and lz: "lz_decode toks [] = Some os"
    and us: "unat (huft_used_'' t) = 0" and pv: "pool_valid t" and ct: "ctabs_ok t"
    and RL: "8 * length cs + 2 ^ 20 \<le> R" and bud: "length obs + length os + 258 * (R - i) \<le> out_lim"
    and sr: "\<forall>ts' iE. inflate_blocks (bytes_bits cs) i = Some (ts', iE) \<longrightarrow>
       inflate_blocks (bytes_bits cs) i0 = Some (toks @ ts', iE)"
    and ve: "IS_VALID(32 word) t (mptr ep)"
  shows "inflate_block' ep \<bullet> t \<lbrace>\<lambda>r t2. r \<noteq> Result 0 \<or> (dst_cap_'' t2 = dst_cap_'' t \<and> dst_'' t2 = dst_'' t \<and>
     pool_valid t2 \<and> ctabs_ok t2 \<and> gfr t t2 \<and>
     (\<exists>i2 os2 toks2. dec_state cs obs i2 os2 t2 \<and> i < i2 \<and> lz_decode toks2 [] = Some os2 \<and>
        length obs + length os2 + 258 * (R - i2) \<le> out_lim \<and>
        (src_eof_'' t2 = 0 \<longrightarrow>
          (heap_w32 t2 (mptr ep) = 0 \<longrightarrow> (\<forall>ts' iE. inflate_blocks (bytes_bits cs) i2 = Some (ts', iE) \<longrightarrow>
             inflate_blocks (bytes_bits cs) i0 = Some (toks2 @ ts', iE))) \<and>
          (heap_w32 t2 (mptr ep) \<noteq> 0 \<longrightarrow> inflate_blocks (bytes_bits cs) i0 = Some (toks2, i2)))))\<rbrace>"
proof -
  have i8: "i \<le> 8 * length cs"
    by (rule dec_state_eof_pos[OF st e0])
  have u0: "(0::nat) \<le> 4000"
    by simp
  show ?thesis
    apply (rule runs_to_weaken[OF inflate_block_total[OF st i8 us u0 pv ct RL bud ve]])
    subgoal premises p for r t2
    proof (cases "r = Result 0")
      case False
      then show ?thesis by simp
    next
      case True
      obtain i3 os2 tk where q: "dec_state cs obs i3 os2 t2" "i < i3" "src_eof_'' t2 = 0 \<longrightarrow> lz_decode tk os = Some os2"
        "length obs + length os2 + 258 * (R - i3) \<le> out_lim" "(heap_w32 t2 (mptr ep) = 0) \<longleftrightarrow> pbits cs i 1 = 0"
        "dst_cap_'' t2 = dst_cap_'' t" "pool_valid t2" "dst_'' t2 = dst_'' t" "ctabs_ok t2" "gfr t t2"
        "i3 \<le> 8 * length cs \<longrightarrow> blk_decT (pbits cs (i + 1) 2) (bytes_bits cs) (i + 3) = Some (tk, i3)"
      proof -
        from p True have "\<exists>i3 os2 ts. dec_state cs obs i3 os2 t2 \<and> i < i3 \<and> (src_eof_'' t2 = 0 \<longrightarrow> lz_decode ts os = Some os2) \<and>
          length obs + length os2 + 258 * (R - i3) \<le> out_lim \<and> (heap_w32 t2 (mptr ep) = 0) = (pbits cs i 1 = 0) \<and>
          dst_cap_'' t2 = dst_cap_'' t \<and> pool_valid t2 \<and> dst_'' t2 = dst_'' t \<and> ctabs_ok t2 \<and> gfr t t2 \<and>
          (i3 \<le> 8 * length cs \<longrightarrow> blk_decT (pbits cs (i + 1) 2) (bytes_bits cs) (i + 3) = Some (ts, i3))"
          by simp
        then show ?thesis
          by (elim exE conjE) (rule that)
      qed
      have lz2: "lz_decode (toks @ tk) [] = Some os2" if "src_eof_'' t2 = 0"
        using lz q(3) that by (simp add: lz_decode_append)
      define tk2 where "tk2 = (if src_eof_'' t2 = 0 then toks @ tk else map Lit os2)"
      have lz2': "lz_decode tk2 [] = Some os2"
        using lz2 lz_decode_lits[of os2 "[]"] by (simp add: tk2_def)
      have f2: "pbits cs i 1 < 2"
        using pbits_less[of cs i 1] by simp
      have sr2: "src_eof_'' t2 = 0 \<longrightarrow>
          (heap_w32 t2 (mptr ep) = 0 \<longrightarrow> (\<forall>ts' iE. inflate_blocks (bytes_bits cs) i3 = Some (ts', iE) \<longrightarrow>
             inflate_blocks (bytes_bits cs) i0 = Some ((toks @ tk) @ ts', iE))) \<and>
          (heap_w32 t2 (mptr ep) \<noteq> 0 \<longrightarrow> inflate_blocks (bytes_bits cs) i0 = Some (toks @ tk, i3))"
      proof
        assume e2: "src_eof_'' t2 = 0"
        have b3: "i3 \<le> 8 * length cs"
          by (rule dec_state_eof_pos[OF q(1) e2])
        have bd: "blk_dec (pbits cs (i + 1) 2) (bytes_bits cs) (i + 3) = Some (tk, i3)"
          using q(11) b3 by (simp add: blk_decT_eq)
        have i3b: "i + 3 \<le> 8 * length cs"
          using blk_dec_pos[OF bd] b3 by simp
        note IS = inflate_blocks_step[OF i3b bd]
        show "(heap_w32 t2 (mptr ep) = 0 \<longrightarrow> (\<forall>ts' iE. inflate_blocks (bytes_bits cs) i3 = Some (ts', iE) \<longrightarrow>
             inflate_blocks (bytes_bits cs) i0 = Some ((toks @ tk) @ ts', iE))) \<and>
          (heap_w32 t2 (mptr ep) \<noteq> 0 \<longrightarrow> inflate_blocks (bytes_bits cs) i0 = Some (toks @ tk, i3))"
        proof (intro conjI impI allI)
          fix ts' iE
          assume z: "heap_w32 t2 (mptr ep) = 0" and ib: "inflate_blocks (bytes_bits cs) i3 = Some (ts', iE)"
          have "pbits cs i 1 \<noteq> 1"
            using z q(5) by simp
          then have "inflate_blocks (bytes_bits cs) i = Some (tk @ ts', iE)"
            by (rule IS(2)[OF _ ib])
          then show "inflate_blocks (bytes_bits cs) i0 = Some ((toks @ tk) @ ts', iE)"
            using sr by simp
        next
          assume nz: "heap_w32 t2 (mptr ep) \<noteq> 0"
          have "pbits cs i 1 = 1"
            using nz q(5) f2 by simp
          then have "inflate_blocks (bytes_bits cs) i = Some (tk, i3)"
            by (rule IS(1))
          then show "inflate_blocks (bytes_bits cs) i0 = Some (toks @ tk, i3)"
            using sr by simp
        qed
      qed
      have sr2': "src_eof_'' t2 = 0 \<longrightarrow>
          (heap_w32 t2 (mptr ep) = 0 \<longrightarrow> (\<forall>ts' iE. inflate_blocks (bytes_bits cs) i3 = Some (ts', iE) \<longrightarrow>
             inflate_blocks (bytes_bits cs) i0 = Some (tk2 @ ts', iE))) \<and>
          (heap_w32 t2 (mptr ep) \<noteq> 0 \<longrightarrow> inflate_blocks (bytes_bits cs) i0 = Some (tk2, i3))"
        using sr2 by (simp add: tk2_def)
      show ?thesis
        apply (rule disjI2)
        apply (intro conjI)
        subgoal by (rule q(6))
        subgoal by (rule q(8))
        subgoal by (rule q(7))
        subgoal by (rule q(9))
        subgoal by (rule q(10))
        apply (rule exI[of _ i3], rule exI[of _ os2], rule exI[of _ tk2])
        using q(1,2,4) lz2' sr2' by blast
    qed
    done
qed


subsection \<open>\<open>gzip_inflate\<close>\<close>

lemma gi_main_total:
  fixes s :: lifted_globals
  assumes init: "dec_state cs obs i0 [] (s\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    and e0: "src_eof_'' s = 0" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and RL: "8 * length cs + 2 ^ 20 \<le> R" and bud: "length obs + 258 * (R - i0) \<le> out_lim"
    and ve: "IS_VALID(32 word) s (mptr ep)"
  shows "gi_main ep \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or> src_eof_'' t \<noteq> 0 \<or>
    (\<exists>ts iE out. inflate_blocks (bytes_bits cs) i0 = Some (ts, iE) \<and> lz_decode ts [] = Some out \<and>
     length obs + length out + 258 * (R - iE) \<le> out_lim \<and>
     dst_hold (obs @ out) t \<and> rd_ok cs ((iE + 7) div 8) t \<and> sint (bytes_out_'' t) = int (length obs + length out) \<and>
     crc_of (crc_'' t) out \<and> mem_ok t \<and> dst_'' t = dst_'' s \<and> dst_cap_'' t = dst_cap_'' s \<and> gfr s t)\<rbrace>"
proof -
  define SR where "SR = (\<lambda>(t :: lifted_globals) i toks. src_eof_'' t = 0 \<longrightarrow>
     (heap_w32 t (mptr ep) = 0 \<longrightarrow> (\<forall>ts' iE. inflate_blocks (bytes_bits cs) i = Some (ts', iE) \<longrightarrow>
        inflate_blocks (bytes_bits cs) i0 = Some (toks @ ts', iE))) \<and>
     (heap_w32 t (mptr ep) \<noteq> 0 \<longrightarrow> inflate_blocks (bytes_bits cs) i0 = Some (toks, i)))"
  define GI where "GI = (\<lambda>t :: lifted_globals. dst_cap_'' t = dst_cap_'' s \<and> dst_'' t = dst_'' s \<and> pool_valid t \<and> ctabs_ok t \<and>
     gfr s t \<and> (\<exists>i os toks. dec_state cs obs i os t \<and> lz_decode toks [] = Some os \<and>
        length obs + length os + 258 * (R - i) \<le> out_lim \<and> SR t i toks))"
  define \<mu> where "\<mu> = (\<lambda>t :: lifted_globals. if heap_w32 t (mptr ep) = 0 \<and> src_eof_'' t = 0 then Suc (8 * length cs - jpos t (bk_'' t)) else 0)"
  define LI where "LI = (\<lambda>(r :: (int option, unit) exception_or_result) (t :: lifted_globals).
    (\<forall>e. r = Exn e \<longrightarrow> e \<noteq> 0) \<and> (\<forall>v. r = Result v \<longrightarrow> GI t))"
  have step: "GI t2 \<and> \<mu> t2 < \<mu> t"
    if t: "heap_w32 t (mptr ep) = 0" "src_eof_'' t = 0" "dec_state cs obs i os t"
      and q: "dst_cap_'' t2 = dst_cap_'' s" "dst_'' t2 = dst_'' s" "pool_valid t2" "ctabs_ok t2" "gfr s t2"
        "dec_state cs obs i2 os2 t2" "i < i2" "lz_decode toks2 [] = Some os2"
        "length obs + length os2 + 258 * (R - i2) \<le> out_lim" "SR t2 i2 toks2"
    for t t2 i os i2 os2 toks2
  proof
    show "GI t2"
      unfolding GI_def using q by blast
    have ji: "jpos t (bk_'' t) = i"
      using dec_state_jpos[OF t(3,2)] by simp
    have i8: "i \<le> 8 * length cs"
      by (rule dec_state_eof_pos[OF t(3,2)])
    show "\<mu> t2 < \<mu> t"
    proof (cases "heap_w32 t2 (mptr ep) = 0 \<and> src_eof_'' t2 = 0")
      case True
      have "jpos t2 (bk_'' t2) = i2" "i2 \<le> 8 * length cs"
        using dec_state_jpos[OF q(6)] dec_state_eof_pos[OF q(6)] True by simp_all
      then show ?thesis
        unfolding \<mu>_def using True t(1,2) ji q(7) by simp
    next
      case False
      then show ?thesis
        unfolding \<mu>_def using t(1,2) by auto
    qed
  qed
  define S0 where "S0 = s\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>"
  have lz0: "lz_decode [] [] = Some []"
    by simp
  have sr0: "\<forall>ts' iE. inflate_blocks (bytes_bits cs) i0 = Some (ts', iE) \<longrightarrow>
      inflate_blocks (bytes_bits cs) i0 = Some ([] @ ts', iE)"
    by simp
  show ?thesis
    unfolding gi_main_def
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF block_stepT[where obs = obs and i = i0 and os = "[]" and toks = "[]" and i0 = i0, OF _ _ lz0 _ _ _ RL _ sr0]])
    subgoal using init by simp
    subgoal using e0 by simp
    subgoal by simp
    subgoal using pv by (simp add: pool_valid_def)
    subgoal using ct by (simp add: ctabs_ok_def tab16_def)
    subgoal using bud by simp
    subgoal using ve by simp
    subgoal premises p for r t1
    proof -
      from res_unit_ex[of r] obtain v where rv: "r = Result v" ..
      show ?thesis
        unfolding rv
        apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
        subgoal
        proof (cases "v = 0")
          case False
          show ?thesis
            apply (simp only: runs_to_condition_iff False simp_thms if_True)
            apply runs_to_vcg
            using False by simp
        next
          case True
          obtain i2 os2 toks2 where q: "dst_cap_'' t1 = dst_cap_'' s" "dst_'' t1 = dst_'' s" "pool_valid t1" "ctabs_ok t1"
            "gfr s t1" "dec_state cs obs i2 os2 t1" "lz_decode toks2 [] = Some os2"
            "length obs + length os2 + 258 * (R - i2) \<le> out_lim" "SR t1 i2 toks2"
          proof -
            from p rv True have "dst_cap_'' t1 = dst_cap_'' s \<and> dst_'' t1 = dst_'' s \<and> pool_valid t1 \<and> ctabs_ok t1 \<and>
                gfr s t1 \<and> (\<exists>i2 os2 toks2. dec_state cs obs i2 os2 t1 \<and> i0 < i2 \<and> lz_decode toks2 [] = Some os2 \<and>
                   length obs + length os2 + 258 * (R - i2) \<le> out_lim \<and> SR t1 i2 toks2)"
              unfolding SR_def by simp
            then show ?thesis
              by (elim exE conjE) (rule that)
          qed
          have L1: "LI (Result ()) t1"
            unfolding LI_def GI_def using q by (simp; blast)
          show ?thesis
            apply (simp only: runs_to_condition_iff True simp_thms if_False)
            apply runs_to_vcg
            apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: unit, t :: lifted_globals). \<mu> t)"])
            subgoal by simp
            subgoal by (rule L1)
            subgoal premises x for vv t
            proof -
              have g: "GI t" and nc: "\<not> (heap_w32 t (mptr ep) = 0 \<and> src_eof_'' t = 0)"
                using x unfolding LI_def by simp_all
              obtain i os toks where gi: "dec_state cs obs i os t" "lz_decode toks [] = Some os"
                "length obs + length os + 258 * (R - i) \<le> out_lim" "SR t i toks"
                and gd: "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s" and gs: "gfr s t"
                using g unfolding GI_def by blast
              show ?thesis
                apply (simp only: Result_eq_Result Result_neq_Exn simp_thms)
                apply (rule runs_to_weaken[OF gi_tailT[OF gi(1)]])
                subgoal premises w for rr tt
                proof (cases "src_eof_'' t = 0")
                  case False
                  then show ?thesis
                    using w by simp
                next
                  case True
                  have ne: "heap_w32 t (mptr ep) \<noteq> 0"
                    using nc True by simp
                  have ib: "inflate_blocks (bytes_bits cs) i0 = Some (toks, i)"
                    using gi(4) True ne unfolding SR_def by simp
                  show ?thesis
                    using w True ib gi(2,3) gd gfr_trans[OF gs] by (simp; blast)
                qed
                done
            qed
            subgoal premises x for e t
              using x unfolding LI_def by simp
            subgoal premises x for vv t
            proof -
              have c: "heap_w32 t (mptr ep) = 0" "src_eof_'' t = 0" and g: "GI t"
                using x unfolding LI_def by simp_all
              obtain i os toks where gi: "dec_state cs obs i os t" "lz_decode toks [] = Some os"
                "length obs + length os + 258 * (R - i) \<le> out_lim" "SR t i toks"
                and gf: "dst_cap_'' t = dst_cap_'' s" "dst_'' t = dst_'' s" "pool_valid t" "ctabs_ok t" "gfr s t"
                using g unfolding GI_def by blast
              define t0 where "t0 = huft_used_''_update (\<lambda>old. 0) t"
              have st0: "dec_state cs obs i os t0"
                using gi(1) unfolding t0_def by (simp add: dec_state_upd)
              have e00: "src_eof_'' t0 = 0"
                using c(2) by (simp add: t0_def)
              have us0: "unat (huft_used_'' t0) = 0"
                by (simp add: t0_def)
              have pv0: "pool_valid t0"
                using gf(3) by (simp add: t0_def pool_valid_upd)
              have ct0: "ctabs_ok t0"
                using gf(4) by (simp add: t0_def ctabs_ok_def tab16_def)
              have vt0: "IS_VALID(32 word) t0 (mptr ep)"
                using ve ble_sel(3)[OF gf(5)[unfolded gfr_def]] by (simp add: t0_def)
              have bud0: "length obs + length os + 258 * (R - i) \<le> out_lim"
                using gi(3) gf(1) by (simp add: t0_def)
              have sr: "\<forall>ts' iE. inflate_blocks (bytes_bits cs) i = Some (ts', iE) \<longrightarrow>
                  inflate_blocks (bytes_bits cs) i0 = Some (toks @ ts', iE)"
                using gi(4) c unfolding SR_def by simp
              note BS = block_stepT[OF st0 e00 gi(2) us0 pv0 ct0 RL bud0 sr vt0]
              show ?thesis
                unfolding gi_body_def
                apply runs_to_vcg
                apply (fold t0_def)
                apply (rule runs_to_weaken[OF BS])
                subgoal premises y for r2 t2
                proof -
                  from res_unit_ex[of r2] obtain v2 where rv2: "r2 = Result v2" ..
                  show ?thesis
                    unfolding rv2
                    apply (simp only: case_exception_or_result_Result Result_eq_Result Result_neq_Exn res_exc_triv simp_thms)
                    subgoal
                    proof (cases "v2 = 0")
                      case False
                      show ?thesis
                        using False by runs_to_vcg (simp_all add: LI_def)
                    next
                      case True
                      obtain i2 os2 toks2 where q2: "dst_cap_'' t2 = dst_cap_'' s" "dst_'' t2 = dst_'' s" "pool_valid t2"
                        "ctabs_ok t2" "gfr s t2" "dec_state cs obs i2 os2 t2" "i < i2" "lz_decode toks2 [] = Some os2"
                        "length obs + length os2 + 258 * (R - i2) \<le> out_lim" "SR t2 i2 toks2"
                      proof -
                        from y rv2 True gf(1,2) gfr_trans[OF gf(5)] have "dst_cap_'' t2 = dst_cap_'' s \<and> dst_'' t2 = dst_'' s \<and> pool_valid t2 \<and>
                            ctabs_ok t2 \<and> gfr s t2 \<and> (\<exists>i2 os2 toks2. dec_state cs obs i2 os2 t2 \<and> i < i2 \<and> lz_decode toks2 [] = Some os2 \<and>
                            length obs + length os2 + 258 * (R - i2) \<le> out_lim \<and> SR t2 i2 toks2)"
                          unfolding SR_def t0_def by simp
                        then show ?thesis
                          by (elim exE conjE) (rule that)
                      qed
                      have ST: "GI t2 \<and> \<mu> t2 < \<mu> t"
                        by (rule step[OF c gi(1) q2])
                      have L2: "LI (Result ()) t2"
                        unfolding LI_def using ST by simp
                      show ?thesis
                        unfolding True
                        apply runs_to_vcg
                        using L2 ST by simp_all
                    qed
                    done
                qed
                done
            qed
            done
        qed
        done
    qed
    done
qed

theorem gzip_inflate_total:
  fixes s :: lifted_globals
  assumes init: "dec_state cs obs i0 [] (s\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
    and e0: "src_eof_'' s = 0" and pv: "pool_valid s" and ct: "ctabs_ok s"
    and RL: "8 * length cs + 2 ^ 20 \<le> R" and bud: "length obs + 258 * (R - i0) \<le> out_lim"
  shows "gzip_inflate' \<bullet> s \<lbrace>\<lambda>r t. r \<noteq> Result 0 \<or> src_eof_'' t \<noteq> 0 \<or>
    (\<exists>ts iE out. inflate_blocks (bytes_bits cs) i0 = Some (ts, iE) \<and> lz_decode ts [] = Some out \<and>
     length obs + length out + 258 * (R - iE) \<le> out_lim \<and>
     dst_hold (obs @ out) t \<and> rd_ok cs ((iE + 7) div 8) t \<and> sint (bytes_out_'' t) = int (length obs + length out) \<and>
     crc_of (crc_'' t) out \<and> mem_ok t \<and> dst_'' t = dst_'' s \<and> dst_cap_'' t = dst_cap_'' s \<and> gfr s t)\<rbrace>"
proof -
  have "gzip_inflate' \<bullet> s \<lbrace>\<lambda>r t. (r \<noteq> Result 0 \<or> src_eof_'' t \<noteq> 0) \<or>
    ((\<exists>ts iE out. inflate_blocks (bytes_bits cs) i0 = Some (ts, iE) \<and> lz_decode ts [] = Some out \<and>
     length obs + length out + 258 * (R - iE) \<le> out_lim \<and>
     dst_hold (obs @ out) t \<and> rd_ok cs ((iE + 7) div 8) t \<and> sint (bytes_out_'' t) = int (length obs + length out) \<and>
     crc_of (crc_'' t) out \<and> mem_ok t \<and> dst_'' t = dst_'' s \<and> dst_cap_'' t = dst_cap_'' s) \<and> ble t = ble s)\<rbrace>"
    unfolding gzip_inflate_split
    apply (rule stack1_wrapT)
    subgoal premises Y for y ep
    proof -
      define upd where "upd = (\<lambda>z :: lifted_globals. z\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
      have e': "(upd y)\<lparr>heap_w32 := heap_w32 (upd s), heap_typing := heap_typing (upd s)\<rparr> = upd s"
        using Y(2) by (cases y, cases s) (simp add: upd_def)
      have sv': "same_valid (heap_typing (upd y)) (heap_typing (upd s))"
        using Y(1) by (simp add: upd_def)
      note T' = stk_transport[OF sv' e']
      note TY = stk_transport[OF Y(1) Y(2)]
      have init': "dec_state cs obs i0 [] (y\<lparr>outcnt_'' := 0, bk_'' := 0, bb_'' := 0, fresh_'' := 1, huft_used_'' := 0\<rparr>)"
        using init T'(1) by (simp add: upd_def)
      have sy: "pool_valid y" "ctabs_ok y" "dst_cap_'' y = dst_cap_'' s"
        using TY pv ct by simp_all
      have dy: "dst_'' y = dst_'' s" "src_eof_'' y = src_eof_'' s"
        using arg_cong[OF Y(2), of dst_''] arg_cong[OF Y(2), of src_eof_''] by simp_all
      have e0': "src_eof_'' y = 0"
        using e0 dy(2) by simp
      show ?thesis
        apply (rule runs_to_weaken[OF gi_main_total[OF init' e0' sy(1,2) RL bud Y(3)]])
        using sy(3) dy(1) by (auto simp: gfr_def)
    qed
    subgoal premises Q for r u u'
    proof -
      have "src_eof_'' u' = src_eof_'' u"
        using arg_cong[OF Q(2), of src_eof_''] by simp
      then show ?thesis
        using Q(1) by simp
    qed
    subgoal premises Q for r u u'
    proof -
      note TQ = stk_transport[OF Q(2) Q(3)] top_transport[OF Q(2) Q(3)]
      have "dst_'' u' = dst_'' u" "bytes_out_'' u' = bytes_out_'' u" "crc_'' u' = crc_'' u"
        using arg_cong[OF Q(3), of dst_''] arg_cong[OF Q(3), of bytes_out_''] arg_cong[OF Q(3), of crc_''] by simp_all
      then show ?thesis
        using Q(1) TQ by simp
    qed
    done
  then show ?thesis
    by (rule runs_to_weaken) (auto simp: gfr_def)
qed

end

end
