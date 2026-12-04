theory Zip_Output
  imports Gzip.Deflate_Blocks Gzip.Unzip_Output
begin

section \<open>The output of the compressor: bytes and bits\<close>

text \<open>
  \<open>ob_ok ob s\<close>: the compressor has produced the bytes \<open>ob\<close>: the first ones were written to
  \<open>dst\<close> (unless it overflowed), the last \<open>outcnt\<close> ones are still in \<open>outbuf\<close>.
  \<open>dst\<close> overflows only when the bytes flushed so far do not fit.
\<close>

definition obr :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "obr ob s \<longleftrightarrow> unat (outcnt_'' s) \<le> 32768 \<and> unat (outcnt_'' s) \<le> length ob \<and>
     unat (gz_dst_len_'' s) \<le> unat (dst_cap_'' s) \<and>
     (\<forall>j < unat (outcnt_'' s). heap_w8 s (outbuf_'' s +\<^sub>p int j) = ob ! (length ob - unat (outcnt_'' s) + j)) \<and>
     (gz_dst_overflow_'' s = 0 \<longrightarrow> unat (gz_dst_len_'' s) = length ob - unat (outcnt_'' s) \<and>
        (\<forall>j < length ob - unat (outcnt_'' s). heap_w8 s (dst_'' s +\<^sub>p int j) = ob ! j)) \<and>
     (gz_dst_overflow_'' s \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < length ob - unat (outcnt_'' s))"

definition ob_ok :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ob_ok ob s \<longleftrightarrow> obr ob s \<and> unat (outcnt_'' s) < 32768"

definition omem_ok :: "lifted_globals \<Rightarrow> bool" where
  "omem_ok s \<longleftrightarrow> valid_buf s (outbuf_'' s) 32768 \<and> valid_buf s (dst_'' s) (unat (dst_cap_'' s)) \<and>
     (\<forall>j < 32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (outbuf_'' s +\<^sub>p int j))"

text \<open>Producing output changes only the two buffers and the output counters.\<close>

definition oerase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "oerase y = y\<lparr>heap_w8 := (\<lambda>_. 0), outcnt_'' := 0, gz_dst_len_'' := 0, gz_dst_overflow_'' := 0\<rparr>"

definition oframe :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "oframe s t \<longleftrightarrow> oerase t = oerase s \<and>
     (\<forall>p. \<not> in_buf (outbuf_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow>
        heap_w8 t p = heap_w8 s p)"

lemma oframe_refl [simp]: "oframe s s"
  by (simp add: oframe_def)

lemma oerase_sel:
  assumes "oerase t = oerase s"
  shows "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
proof -
  have "outbuf_'' (oerase t) = outbuf_'' (oerase s)" "dst_'' (oerase t) = dst_'' (oerase s)"
    "dst_cap_'' (oerase t) = dst_cap_'' (oerase s)" "\<And>p. IS_VALID(8 word) (oerase t) p = IS_VALID(8 word) (oerase s) p"
    using assms by simp_all
  then show "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
    by (simp_all add: oerase_def)
qed

lemma oframe_trans: "oframe s u \<Longrightarrow> oframe u t \<Longrightarrow> oframe s t"
  unfolding oframe_def using oerase_sel by (metis (no_types, lifting))

lemma omem_ok_oframe: "omem_ok s \<Longrightarrow> oframe s t \<Longrightarrow> omem_ok t"
  unfolding omem_ok_def oframe_def valid_buf_def using oerase_sel by (metis (no_types, lifting))

lemma in_buf_offset: "j < n \<Longrightarrow> in_buf p n (p +\<^sub>p int j)"
  by (auto simp: in_buf_def)

context gzip_all_global_addresses
begin

subsection \<open>\<open>flush_outbuf\<close>\<close>

lemma flush_outbuf'_correct:
  fixes s :: lifted_globals
  assumes ob: "obr ob s" and m: "omem_ok s"
  shows "flush_outbuf' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> ob_ok ob t \<and> outcnt_'' t = 0 \<and> oframe s t\<rbrace>"
proof -
  let ?W = "unat (outcnt_'' s)" and ?D = "length ob - unat (outcnt_'' s)"
  have W: "?W \<le> 32768" "?W \<le> length ob"
    and ov: "\<forall>j < ?W. heap_w8 s (outbuf_'' s +\<^sub>p int j) = ob ! (?D + j)"
    and dd: "gz_dst_overflow_'' s = 0 \<longrightarrow> unat (gz_dst_len_'' s) = ?D \<and> (\<forall>j < ?D. heap_w8 s (dst_'' s +\<^sub>p int j) = ob ! j)"
    using ob by (simp_all add: obr_def)
  have vo: "valid_buf s (outbuf_'' s) 32768" and vd: "valid_buf s (dst_'' s) (unat (dst_cap_'' s))"
    and dj: "\<forall>j < 32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (outbuf_'' s +\<^sub>p int j)"
    using m by (simp_all add: omem_ok_def)
  have lc0: "unat (gz_dst_len_'' s) \<le> unat (dst_cap_'' s)"
    and do0: "gz_dst_overflow_'' s \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < ?D"
    using ob by (simp_all add: obr_def)
  define I where "I = (\<lambda>(i :: 32 word) (t :: lifted_globals). unat i \<le> ?W \<and> outcnt_'' t = outcnt_'' s \<and> oframe s t \<and>
    unat (gz_dst_len_'' t) \<le> unat (dst_cap_'' s) \<and>
    (\<forall>j < ?W. heap_w8 t (outbuf_'' s +\<^sub>p int j) = heap_w8 s (outbuf_'' s +\<^sub>p int j)) \<and>
    (gz_dst_overflow_'' t = 0 \<longrightarrow> unat (gz_dst_len_'' t) = ?D + unat i \<and>
       (\<forall>j < ?D + unat i. heap_w8 t (dst_'' s +\<^sub>p int j) = ob ! j)) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < ?D + unat i))"
  have fin: "ob_ok ob (t\<lparr>outcnt_'' := 0\<rparr>) \<and> oframe s (t\<lparr>outcnt_'' := 0\<rparr>)" if "I i t" "unat i = ?W" for i t
  proof -
    have fr: "oframe s t" and ot: "outcnt_'' t = outcnt_'' s" and lct: "unat (gz_dst_len_'' t) \<le> unat (dst_cap_'' s)"
      and dt: "gz_dst_overflow_'' t = 0 \<longrightarrow> unat (gz_dst_len_'' t) = length ob \<and>
         (\<forall>j < length ob. heap_w8 t (dst_'' s +\<^sub>p int j) = ob ! j)"
      and dto: "gz_dst_overflow_'' t \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < length ob"
      using that W unfolding I_def by auto
    have e: "oerase t = oerase s" and dst: "dst_'' t = dst_'' s"
      using fr oerase_sel(2) unfolding oframe_def by blast+
    have "oerase (t\<lparr>outcnt_'' := 0\<rparr>) = oerase s"
      using e by (simp add: oerase_def)
    then show ?thesis
      using dt dto dst fr lct oerase_sel(3)[OF e] unfolding ob_ok_def obr_def oframe_def by simp
  qed
  show ?thesis
    unfolding flush_outbuf'_def
    apply runs_to_vcg
    subgoal using ob by (simp add: ob_ok_def)
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i :: 32 word, t :: lifted_globals). ?W - unat i)"])
    subgoal by simp
    subgoal unfolding I_def using dd lc0 do0 by simp
    subgoal premises p for i t
    proof -
      have Ii: "I i t" and nl: "\<not> i < outcnt_'' t"
        using p by simp_all
      have ue: "unat i = ?W"
        using Ii nl unfolding I_def by (auto simp: word_less_nat_alt)
      show ?thesis
        apply runs_to_vcg
        using fin[OF Ii ue] by (simp add: runs_to_modify_iff)
    qed
    subgoal premises p for i t
    proof -
      have il: "i < outcnt_'' t" and I: "I i t"
        using p by simp_all
      have ui: "unat i < ?W"
        using il I unfolding I_def by (simp add: word_less_nat_alt)
      have fr: "oframe s t" and ot: "outcnt_'' t = outcnt_'' s" and lct: "unat (gz_dst_len_'' t) \<le> unat (dst_cap_'' s)"
        and ob_t: "\<forall>j < ?W. heap_w8 t (outbuf_'' s +\<^sub>p int j) = heap_w8 s (outbuf_'' s +\<^sub>p int j)"
        and dt: "gz_dst_overflow_'' t = 0 \<longrightarrow> unat (gz_dst_len_'' t) = ?D + unat i \<and>
           (\<forall>j < ?D + unat i. heap_w8 t (dst_'' s +\<^sub>p int j) = ob ! j)"
        and dto: "gz_dst_overflow_'' t \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < ?D + unat i"
        using I unfolding I_def by simp_all
      have e: "oerase t = oerase s"
        using fr unfolding oframe_def by blast
      note sel = oerase_sel[OF e]
      have ui32: "uint i = int (unat i)"
        by (rule uint_nat)
      have v0: "IS_VALID(8 word) s (outbuf_'' s +\<^sub>p int (unat i))"
        by (rule vo[unfolded valid_buf_def, rule_format]) (use ui W in simp)
      have vi: "IS_VALID(8 word) t (outbuf_'' t +\<^sub>p uint i)"
        unfolding ui32 using v0 sel by simp
      have c0: "heap_w8 t (outbuf_'' s +\<^sub>p int (unat i)) = ob ! (?D + unat i)"
        using ob_t[rule_format, OF ui] ov[rule_format, OF ui] by (rule trans)
      have c: "heap_w8 t (outbuf_'' t +\<^sub>p uint i) = ob ! (?D + unat i)"
        unfolding ui32 using c0 sel by simp
      have ui1: "unat (i + 1) = Suc (unat i)"
      proof -
        have "unat (i + 1) = unat i + unat (1 :: 32 word)"
          by (rule unat_add_lem[THEN iffD1]) (use ui W in simp)
        then show ?thesis by simp
      qed
      have m1: "?W - unat (i + 1) < ?W - unat i"
        using ui1 ui by simp
      have g4: "I (i + 1) (t\<lparr>gz_dst_overflow_'' := 1\<rparr>)" if nl: "\<not> gz_dst_len_'' t < dst_cap_'' t"
      proof -
        have "oframe s (t\<lparr>gz_dst_overflow_'' := 1\<rparr>)"
          using fr by (simp add: oframe_def oerase_def)
        moreover have "unat (dst_cap_'' s) < ?D + unat (i + 1)"
        proof (cases "gz_dst_overflow_'' t = 0")
          case True
          then have "unat (gz_dst_len_'' t) = ?D + unat i" using dt by simp
          moreover have "unat (dst_cap_'' s) \<le> unat (gz_dst_len_'' t)"
            using nl sel(3) by (simp add: word_less_nat_alt)
          ultimately show ?thesis using ui1 by simp
        next
          case False
          then show ?thesis using dto ui1 by simp
        qed
        ultimately show ?thesis
          unfolding I_def using ui1 ui ot ob_t lct by simp
      qed
      have g1: "IS_VALID(8 word) t (dst_'' t +\<^sub>p uint (gz_dst_len_'' t))" if lt: "gz_dst_len_'' t < dst_cap_'' t"
      proof -
        have Lc: "unat (gz_dst_len_'' t) < unat (dst_cap_'' s)"
          using lt sel by (simp add: word_less_nat_alt)
        have v: "IS_VALID(8 word) s (dst_'' s +\<^sub>p int (unat (gz_dst_len_'' t)))"
          by (rule vd[unfolded valid_buf_def, rule_format]) (use Lc in simp)
        have e: "uint (gz_dst_len_'' t) = int (unat (gz_dst_len_'' t))"
          by (rule uint_nat)
        show ?thesis
          unfolding e sel(2) sel(4) by (rule v)
      qed
      have g2: "I (i + 1) (gz_dst_len_''_update (\<lambda>a. a + 1) (heap_w8_update
          (\<lambda>a. a(dst_'' t +\<^sub>p uint (gz_dst_len_'' t) := heap_w8 t (outbuf_'' t +\<^sub>p uint i))) t))"
        if lt: "gz_dst_len_'' t < dst_cap_'' t"
      proof -
        define L where "L = unat (gz_dst_len_'' t)"
        define q where "q = dst_'' s +\<^sub>p int L"
        define t2 where "t2 = gz_dst_len_''_update (\<lambda>a. a + 1) (heap_w8_update
          (\<lambda>a. a(dst_'' t +\<^sub>p uint (gz_dst_len_'' t) := heap_w8 t (outbuf_'' t +\<^sub>p uint i))) t)"
        have Lc: "L < unat (dst_cap_'' s)"
          using lt sel by (simp add: word_less_nat_alt L_def)
        have uL: "uint (gz_dst_len_'' t) = int L"
          unfolding L_def by (rule uint_nat)
        have h2: "heap_w8 t2 = (heap_w8 t)(q := ob ! (?D + unat i))"
          unfolding t2_def q_def using c sel uL by simp
        have qin: "in_buf (dst_'' s) (unat (dst_cap_'' s)) q"
          unfolding q_def by (rule in_buf_offset[OF Lc])
        have len2: "unat (gz_dst_len_'' t2) = Suc L"
        proof -
          have "unat (gz_dst_len_'' t + 1) = unat (gz_dst_len_'' t) + unat (1 :: ulg)"
            by (rule unat_add_lem[THEN iffD1]) (use Lc unat_lt2p[of "dst_cap_'' s"] in \<open>simp add: L_def\<close>)
          then show ?thesis
            by (simp add: t2_def L_def)
        qed
        have fr2: "oframe s t2"
        proof -
          have "oerase t2 = oerase t"
            by (simp add: t2_def oerase_def)
          moreover have "heap_w8 t2 p = heap_w8 s p"
            if "\<not> in_buf (outbuf_'' s) 32768 p" "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p" for p
            using that fr qin h2 unfolding oframe_def by auto
          ultimately show ?thesis
            using fr unfolding oframe_def by simp
        qed
        have ob2: "\<forall>j < ?W. heap_w8 t2 (outbuf_'' s +\<^sub>p int j) = heap_w8 s (outbuf_'' s +\<^sub>p int j)"
        proof (intro allI impI)
          fix j assume j: "j < ?W"
          have "outbuf_'' s +\<^sub>p int j \<noteq> q"
            using dj j W qin by auto
          then show "heap_w8 t2 (outbuf_'' s +\<^sub>p int j) = heap_w8 s (outbuf_'' s +\<^sub>p int j)"
            using h2 ob_t j by simp
        qed
        have d2: "gz_dst_overflow_'' t2 = 0 \<longrightarrow> unat (gz_dst_len_'' t2) = ?D + unat (i + 1) \<and>
            (\<forall>j < ?D + unat (i + 1). heap_w8 t2 (dst_'' s +\<^sub>p int j) = ob ! j)"
        proof
          assume o0: "gz_dst_overflow_'' t2 = 0"
          then have dt': "L = ?D + unat i" "\<forall>j < ?D + unat i. heap_w8 t (dst_'' s +\<^sub>p int j) = ob ! j"
            using dt by (simp_all add: t2_def L_def)
          have "heap_w8 t2 (dst_'' s +\<^sub>p int j) = ob ! j" if j: "j < ?D + unat (i + 1)" for j
          proof (cases "j = L")
            case True
            then show ?thesis
              using h2 dt'(1) by (simp add: q_def)
          next
            case False
            have jl: "j < ?D + unat i"
              using j False dt'(1) ui1 by simp
            have "dst_'' s +\<^sub>p int j \<noteq> q"
            proof
              assume "dst_'' s +\<^sub>p int j = q"
              then have "j = L"
                using ptr_add_inj8[of "dst_'' s" j L] Lc jl unat_lt2p[of "dst_cap_'' s"] dt'(1)
                by (simp add: q_def)
              then show False
                using False by simp
            qed
            then show ?thesis
              using h2 dt'(2) jl by simp
          qed
          then show "unat (gz_dst_len_'' t2) = ?D + unat (i + 1) \<and>
              (\<forall>j < ?D + unat (i + 1). heap_w8 t2 (dst_'' s +\<^sub>p int j) = ob ! j)"
            using len2 dt'(1) ui1 by simp
        qed
        have dto2: "gz_dst_overflow_'' t \<noteq> 0 \<longrightarrow> unat (dst_cap_'' s) < ?D + unat (i + 1)"
          using dto ui1 by auto
        show ?thesis
          unfolding I_def t2_def[symmetric] using ui1 ui ot fr2 ob2 d2 len2 Lc dto2 by (simp add: t2_def L_def)
      qed
      show ?thesis
        apply runs_to_vcg
        subgoal by (rule vi)
        unfolding write_dst'_def
        apply runs_to_vcg
        subgoal by (rule g1)
        subgoal by (rule g2)
        subgoal by (rule m1)
        subgoal by (rule g4) (simp_all add: not_less)
        subgoal by (rule m1)
        done
    qed
    done
qed

subsection \<open>\<open>put_byte\<close> and \<open>put_short\<close>\<close>

lemma obr_push:
  fixes s :: lifted_globals and bv :: byte
  assumes ob: "obr ob s" and m: "omem_ok s" and lt: "unat (outcnt_'' s) < 32768"
  shows "obr (ob @ [bv]) (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s))"
    "oframe s (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s))"
    "unat (outcnt_'' (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s))) = Suc (unat (outcnt_'' s))"
    "IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s))"
proof -
  define t where "t = outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s)"
  let ?W = "unat (outcnt_'' s)"
  define q where "q = outbuf_'' s +\<^sub>p int ?W"
  have uW: "uint (outcnt_'' s) = int ?W"
    by (rule uint_nat)
  have vo: "valid_buf s (outbuf_'' s) 32768" and dj: "\<forall>j < 32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (outbuf_'' s +\<^sub>p int j)"
    using m by (simp_all add: omem_ok_def)
  have W: "?W \<le> length ob" and ov: "\<forall>j < ?W. heap_w8 s (outbuf_'' s +\<^sub>p int j) = ob ! (length ob - ?W + j)"
    and dd: "gz_dst_overflow_'' s = 0 \<longrightarrow> unat (gz_dst_len_'' s) = length ob - ?W \<and>
       (\<forall>j < length ob - ?W. heap_w8 s (dst_'' s +\<^sub>p int j) = ob ! j)"
    using ob by (simp_all add: obr_def)
  have h: "heap_w8 t = (heap_w8 s)(q := bv)"
    unfolding t_def q_def uW by simp
  have ut: "unat (outcnt_'' t) = Suc ?W"
  proof -
    have "unat (outcnt_'' s + 1) = ?W + unat (1 :: 32 word)"
      by (rule unat_add_lem[THEN iffD1]) (use lt in simp)
    then show ?thesis
      by (simp add: t_def)
  qed
  show "unat (outcnt_'' (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s))) = Suc ?W"
    using ut by (simp add: t_def)
  show "IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s))"
    unfolding uW by (rule vo[unfolded valid_buf_def, rule_format]) (rule lt)
  have qin: "in_buf (outbuf_'' s) 32768 q"
    unfolding q_def by (rule in_buf_offset[OF lt])
  show "oframe s (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s))"
    unfolding t_def[symmetric] oframe_def using h qin by (simp add: t_def oerase_def)
  have qne: "outbuf_'' s +\<^sub>p int j \<noteq> q" if "j < ?W" for j
  proof
    assume "outbuf_'' s +\<^sub>p int j = q"
    then have "j = ?W"
      using ptr_add_inj8[of "outbuf_'' s" j ?W] that lt by (simp add: q_def)
    then show False
      using that by simp
  qed
  have ob2: "\<forall>j < Suc ?W. heap_w8 t (outbuf_'' s +\<^sub>p int j) = (ob @ [bv]) ! (length (ob @ [bv]) - Suc ?W + j)"
  proof (intro allI impI)
    fix j assume j: "j < Suc ?W"
    show "heap_w8 t (outbuf_'' s +\<^sub>p int j) = (ob @ [bv]) ! (length (ob @ [bv]) - Suc ?W + j)"
    proof (cases "j = ?W")
      case True
      then show ?thesis
        using h W by (simp add: q_def nth_append)
    next
      case False
      then have jW: "j < ?W"
        using j by simp
      have a: "length ob - ?W + j < length ob" "length ob + j - ?W < length ob"
        using jW W by linarith+
      then show ?thesis
        using h qne[OF jW] ov W jW by (simp add: nth_append)
    qed
  qed
  have dd2: "gz_dst_overflow_'' t = 0 \<longrightarrow> unat (gz_dst_len_'' t) = length (ob @ [bv]) - unat (outcnt_'' t) \<and>
       (\<forall>j < length (ob @ [bv]) - unat (outcnt_'' t). heap_w8 t (dst_'' t +\<^sub>p int j) = (ob @ [bv]) ! j)"
  proof
    assume o0: "gz_dst_overflow_'' t = 0"
    then have d0: "unat (gz_dst_len_'' s) = length ob - ?W" "\<forall>j < length ob - ?W. heap_w8 s (dst_'' s +\<^sub>p int j) = ob ! j"
      using dd by (simp_all add: t_def)
    have "heap_w8 t (dst_'' s +\<^sub>p int j) = (ob @ [bv]) ! j" if "j < length ob - ?W" for j
    proof -
      have jc: "j < unat (dst_cap_'' s)"
        using that d0(1) ob by (simp add: obr_def)
      have "dst_'' s +\<^sub>p int j \<noteq> q"
      proof
        assume e: "dst_'' s +\<^sub>p int j = q"
        then have "in_buf (outbuf_'' s) 32768 (dst_'' s +\<^sub>p int j)"
          using qin by simp
        then show False
          using e dj lt jc by (metis in_buf_def)
      qed
      moreover have "j < length ob"
        using that by linarith
      ultimately show ?thesis
        using h d0(2) that by (simp add: nth_append)
    qed
    then show "unat (gz_dst_len_'' t) = length (ob @ [bv]) - unat (outcnt_'' t) \<and>
       (\<forall>j < length (ob @ [bv]) - unat (outcnt_'' t). heap_w8 t (dst_'' t +\<^sub>p int j) = (ob @ [bv]) ! j)"
      using d0(1) ut W by (simp add: t_def)
  qed
  have lc: "unat (gz_dst_len_'' t) \<le> unat (dst_cap_'' t)"
    using ob by (simp add: obr_def t_def)
  have do2: "gz_dst_overflow_'' t \<noteq> 0 \<longrightarrow> unat (dst_cap_'' t) < length (ob @ [bv]) - unat (outcnt_'' t)"
    using ob ut W by (simp add: obr_def t_def)
  show "obr (ob @ [bv]) (outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := bv)) s))"
    unfolding t_def[symmetric] obr_def using ut lt W ob2 dd2 lc do2 by (simp add: t_def)
qed

text \<open>The macros \<open>put_byte\<close> and \<open>put_short\<close> (inlined by the C parser), with the byte values as functions of the state.\<close>

definition PB :: "(lifted_globals \<Rightarrow> byte) \<Rightarrow> (unit, lifted_globals) res_monad" where
  "PB C = do {
     guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := C s)) s);
     modify (outcnt_''_update (\<lambda>a. a + 1));
     condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip
   }"

lemma PB_bind:
  "do {
     guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := C s)) s);
     modify (outcnt_''_update (\<lambda>a. a + 1));
     ret \<leftarrow> condition (\<lambda>s. outcnt_'' s = 0x8000) flush_outbuf' skip;
     f
   } = do { PB C; f }"
  by (simp add: PB_def bind_assoc)

definition PS :: "(lifted_globals \<Rightarrow> byte) \<Rightarrow> (lifted_globals \<Rightarrow> byte) \<Rightarrow> (unit, lifted_globals) res_monad" where
  "PS L H = condition (\<lambda>s. outcnt_'' s < 0x7FFE)
     (do {
        guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
        modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := L s)) s);
        modify (outcnt_''_update (\<lambda>a. a + 1));
        guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
        modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := H s)) s);
        modify (outcnt_''_update (\<lambda>a. a + 1))
      })
     (do { PB L; PB H })"

lemma PS_bind:
  "do {
     ret \<leftarrow> condition (\<lambda>s. outcnt_'' s < 0x7FFE)
       (do {
          guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
          modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := L s)) s);
          modify (outcnt_''_update (\<lambda>a. a + 1));
          guard (\<lambda>s. IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)));
          modify (\<lambda>s. heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := H s)) s);
          modify (outcnt_''_update (\<lambda>a. a + 1))
        })
       (do { PB L; PB H });
     f
   } = do { PS L H; f }"
  by (simp add: PS_def)

lemma PB_correct:
  fixes s :: lifted_globals
  assumes ob: "ob_ok ob s" and m: "omem_ok s"
  shows "PB C \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> ob_ok (ob @ [C s]) t \<and> oframe s t\<rbrace>"
proof -
  have obr: "obr ob s" and lt: "unat (outcnt_'' s) < 32768"
    using ob by (simp_all add: ob_ok_def)
  note P = obr_push(1-3)[where bv = "C s", OF obr m lt]
  note P4 = obr_push(4)[OF obr m lt]
  define t where "t = outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := C s)) s)"
  have mt: "omem_ok t"
    using omem_ok_oframe[OF m P(2)] unfolding t_def .
  show ?thesis
    unfolding PB_def
    apply runs_to_vcg
    subgoal by (rule P4)
    apply (fold t_def)
    subgoal
      apply (rule runs_to_weaken[OF flush_outbuf'_correct[OF P(1)[folded t_def] mt]])
      using P(2) oframe_trans by (fastforce simp: t_def)
    subgoal premises q
    proof -
      have "unat (outcnt_'' t) < 32768"
      proof -
        have "unat (outcnt_'' t) \<le> 32768"
          using P(3) lt by (simp add: t_def)
        moreover have "unat (outcnt_'' t) \<noteq> 32768"
        proof
          assume "unat (outcnt_'' t) = 32768"
          then have "outcnt_'' t = of_nat 32768"
            by (metis word_unat.Rep_inverse)
          then show False
            using q by (simp add: t_def)
        qed
        ultimately show ?thesis
          by simp
      qed
      then show ?thesis
        using P(1,2) unfolding ob_ok_def t_def by simp
    qed
    subgoal using P(2) by (simp add: t_def)
    done
qed

definition lo16 :: "16 word \<Rightarrow> byte" where
  "lo16 w = SCAST(32 signed \<rightarrow> 8) (UCAST(16 \<rightarrow> 32 signed) w && 0xFF)"

definition hi16 :: "16 word \<Rightarrow> byte" where
  "hi16 w = SCAST(32 signed \<rightarrow> 8) (UCAST(16 \<rightarrow> 32 signed) w >> 8)"

lemma oerase_bi_buf:
  assumes "oerase t = oerase s"
  shows "bi_buf_'' t = bi_buf_'' s"
proof -
  have "bi_buf_'' (oerase t) = bi_buf_'' (oerase s)"
    using assms by simp
  then show ?thesis
    by (simp add: oerase_def)
qed

lemma scast_sub16:
  assumes "sint (x::32 signed word) = int k" "k \<le> 16"
  shows "(0x10 :: ulg) - SCAST(32 signed \<rightarrow> addr_bitsize) x < 0x20"
  using assms
  apply (subgoal_tac "SCAST(32 signed \<rightarrow> addr_bitsize) x = of_nat k")
   apply (simp add: word_less_nat_alt unat_sub_if' unat_of_nat_eq)
  apply (simp add: scast_def word_of_int_eq_iff)
  done

lemma unat_scast_sub16:
  assumes "sint (x::32 signed word) = int k" "k \<le> 16"
  shows "unat ((0x10 :: ulg) - SCAST(32 signed \<rightarrow> addr_bitsize) x) = 16 - k"
  using assms
  apply (subgoal_tac "SCAST(32 signed \<rightarrow> addr_bitsize) x = of_nat k")
   apply (simp add: unat_sub_if' unat_of_nat_eq)
  apply (simp add: scast_def word_of_int_eq_iff)
  done

lemma bs16: "(0x10 * word_of_nat (size_of TYPE(8 word)) :: 32 signed word) = 0x10"
  "(0x10 * word_of_nat (size_of TYPE(8 word)) :: ulg) = 0x10" "sint (0x10 :: 32 signed word) = 16"
  by simp_all

lemma PS_correct:
  fixes s :: lifted_globals
  assumes ob: "ob_ok ob s" and m: "omem_ok s"
    and LH: "\<And>t. oerase t = oerase s \<Longrightarrow> L t = L s \<and> H t = H s"
  shows "PS L H \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> ob_ok (ob @ [L s, H s]) t \<and> oframe s t\<rbrace>"
proof -
  have obr: "obr ob s" and lt: "unat (outcnt_'' s) < 32768"
    using ob by (simp_all add: ob_ok_def)
  define u where "u = outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' s +\<^sub>p uint (outcnt_'' s) := L s)) s)"
  have "oerase u = oerase s"
    by (simp add: u_def oerase_def)
  then have Hu: "H u = H s"
    using LH[of u] by blast
  define V where "V = outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(outbuf_'' u +\<^sub>p uint (outcnt_'' u) := H s)) u)"
  have FF: "ob_ok (ob @ [L s, H s]) V \<and> oframe s V \<and> IS_VALID(8 word) s (outbuf_'' s +\<^sub>p uint (outcnt_'' s)) \<and>
      IS_VALID(8 word) u (outbuf_'' u +\<^sub>p uint (outcnt_'' u))"
    if f: "outcnt_'' s < 0x7FFE"
  proof -
    have f2: "unat (outcnt_'' s) < 32766"
      using f by (simp add: word_less_nat_alt)
    note A = obr_push(1-3)[where bv = "L s", OF obr m lt]
    note A4 = obr_push(4)[OF obr m lt]
    have mu: "omem_ok u"
      using omem_ok_oframe[OF m A(2)] unfolding u_def .
    have ltu: "unat (outcnt_'' u) < 32768"
      using A(3) f2 by (simp add: u_def)
    note B = obr_push(1-3)[where bv = "H s", OF A(1)[folded u_def] mu ltu]
    note B4 = obr_push(4)[OF A(1)[folded u_def] mu ltu]
    have okv: "ob_ok (ob @ [L s, H s]) V"
      using B(1,3) A(3) f2 unfolding ob_ok_def V_def u_def by simp
    have frv: "oframe s V"
      unfolding V_def using oframe_trans[OF A(2)[folded u_def] B(2)] .
    show ?thesis
      using okv frv A4 B4 by simp
  qed
  show ?thesis
    unfolding PS_def
    apply runs_to_vcg
    subgoal premises f using FF[OF f] by simp
    subgoal premises f using FF[OF f] by (simp add: u_def)
    subgoal premises f using FF[OF f] Hu by (simp add: V_def u_def comp_def)
    subgoal premises f using FF[OF f] Hu by (simp add: V_def u_def comp_def)
    subgoal premises f
      apply (rule runs_to_weaken[OF PB_correct[OF ob m]])
      subgoal premises q for r u'
      proof -
        have q1: "r = Result ()" "ob_ok (ob @ [L s]) u'" "oframe s u'"
          using q by simp_all
        have mu: "omem_ok u'"
          by (rule omem_ok_oframe[OF m q1(3)])
        have "oerase u' = oerase s"
          using q1(3) by (simp add: oframe_def)
        then have Hu': "H u' = H s"
          using LH[of u'] by blast
        show ?thesis
          unfolding q1(1)
          apply simp
          apply (rule runs_to_weaken[OF PB_correct[OF q1(2) mu]])
          subgoal premises q2 for r2 t2
          proof -
            have "oframe s t2"
              using q2 oframe_trans[OF q1(3)] by blast
            then show ?thesis
              using q2 Hu' by simp
          qed
          done
      qed
      done
    done
qed

subsection \<open>Bits of the C expressions\<close>

lemma m255: "(0xFF :: 32 signed word) = mask 8"
  by (simp add: mask_def)

lemma bit_lo16: "n < 8 \<Longrightarrow> bit (lo16 w) n = bit w n"
  by (auto simp: lo16_def bit_simps m255)

lemma bit_hi16: "n < 8 \<Longrightarrow> bit (hi16 w) n = bit w (n + 8)"
  by (auto simp: hi16_def bit_simps add.commute)

lemma bytes_bits_short: "bytes_bits [lo16 w, hi16 w] = map (bit w) [0..<16]"
  by (simp add: bytes_bits_def byte_bits_def bit_lo16 bit_hi16 upt_rec) (simp add: numeral_eq_Suc)

lemma bit_or_shift:
  fixes a :: "16 word" and vl :: int
  assumes "k < 32"
  shows "bit (SCAST(32 signed \<rightarrow> 16) (UCAST(16 \<rightarrow> 32 signed) a || (word_of_int vl << k))) n \<longleftrightarrow>
    n < 16 \<and> (bit a n \<or> (k \<le> n \<and> bit vl (n - k)))"
  using assms by (auto simp: bit_simps)

lemma bit_val_shift:
  fixes vl :: int
  assumes "j < 16"
  shows "bit (SCAST(32 signed \<rightarrow> 16) (UCAST(16 \<rightarrow> 32 signed) (SCAST(32 signed \<rightarrow> 16) (word_of_int vl)) >> j)) n \<longleftrightarrow>
    n + j < 16 \<and> bit vl (n + j)"
  using assms by (auto simp: bit_simps add.commute)

end

text \<open>
  The compressor writes the gzip header before the DEFLATE stream. The bit-level invariants of
  the DEFLATE stream are relative to the bytes \<open>pre\<close> written before it.
\<close>

locale zip_pre = gzip_all_global_addresses +
  fixes pre :: "byte list"

context zip_pre
begin

subsection \<open>\<open>send_bits\<close>\<close>

definition pend :: "lifted_globals \<Rightarrow> bool list" where
  "pend s = map (bit (bi_buf_'' s)) [0..<nat (sint (bi_valid_'' s))]"

definition bw_ok :: "bool list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bw_ok B s \<longleftrightarrow> (\<exists>ob. ob_ok (pre @ ob) s \<and> B = bytes_bits ob @ pend s) \<and>
     0 \<le> sint (bi_valid_'' s) \<and> sint (bi_valid_'' s) \<le> 16 \<and>
     (\<forall>n. nat (sint (bi_valid_'' s)) \<le> n \<longrightarrow> \<not> bit (bi_buf_'' s) n)"

lemma ob_ok_bi [simp]:
  "ob_ok ob (bi_buf_''_update f s) = ob_ok ob s" "ob_ok ob (bi_valid_''_update g s) = ob_ok ob s"
  by (simp_all add: ob_ok_def obr_def)

lemma omem_ok_bi [simp]:
  "omem_ok (bi_buf_''_update f s) = omem_ok s" "omem_ok (bi_valid_''_update g s) = omem_ok s"
  by (simp_all add: omem_ok_def valid_buf_def)

text \<open>Sending bits may also change the bit buffer.\<close>

definition berase :: "lifted_globals \<Rightarrow> lifted_globals" where
  "berase y = y\<lparr>heap_w8 := (\<lambda>_. 0), outcnt_'' := 0, gz_dst_len_'' := 0, gz_dst_overflow_'' := 0,
     bi_buf_'' := 0, bi_valid_'' := 0\<rparr>"

definition bframe :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "bframe s t \<longleftrightarrow> berase t = berase s \<and>
     (\<forall>p. \<not> in_buf (outbuf_'' s) 32768 p \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) p \<longrightarrow>
        heap_w8 t p = heap_w8 s p)"

lemma berase_oerase: "berase y = (oerase y)\<lparr>bi_buf_'' := 0, bi_valid_'' := 0\<rparr>"
  by (simp add: berase_def oerase_def)

lemma berase_sel:
  assumes "berase t = berase s"
  shows "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
proof -
  have "outbuf_'' (berase t) = outbuf_'' (berase s)" "dst_'' (berase t) = dst_'' (berase s)"
    "dst_cap_'' (berase t) = dst_cap_'' (berase s)" "\<And>p. IS_VALID(8 word) (berase t) p = IS_VALID(8 word) (berase s) p"
    using assms by simp_all
  then show "outbuf_'' t = outbuf_'' s" "dst_'' t = dst_'' s" "dst_cap_'' t = dst_cap_'' s"
    "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
    by (simp_all add: berase_def)
qed

lemma bframe_refl [simp]: "bframe s s"
  by (simp add: bframe_def)

lemma berase_bi [simp]:
  "berase (bi_buf_''_update f t) = berase t" "berase (bi_valid_''_update g t) = berase t"
  by (simp_all add: berase_def)

lemma bframe_bi [simp]:
  "bframe s (bi_buf_''_update f t) = bframe s t" "bframe s (bi_valid_''_update g t) = bframe s t"
  "bframe (bi_buf_''_update f s) t = bframe s t" "bframe (bi_valid_''_update g s) t = bframe s t"
  by (simp_all add: bframe_def)

lemma oframe_bframe: "oframe s t \<Longrightarrow> bframe s t"
  unfolding oframe_def bframe_def berase_oerase by simp

lemma bframe_trans: "bframe s u \<Longrightarrow> bframe u t \<Longrightarrow> bframe s t"
  unfolding bframe_def using berase_sel by (metis (no_types, lifting))

lemma omem_ok_bframe: "omem_ok s \<Longrightarrow> bframe s t \<Longrightarrow> omem_ok t"
  unfolding omem_ok_def bframe_def valid_buf_def using berase_sel by (metis (no_types, lifting))

lemma int_high_bit: "0 \<le> v \<Longrightarrow> v < 2 ^ m \<Longrightarrow> m \<le> n \<Longrightarrow> \<not> bit (v :: int) n"
proof -
  assume a: "0 \<le> v" "v < 2 ^ m" "m \<le> n"
  have p2: "(2::int) ^ m \<le> 2 ^ n"
    using a(3) by (intro power_increasing) simp_all
  have vn: "v < 2 ^ n"
    using a(2) p2 by linarith
  have "v div 2 ^ n = 0"
    by (rule div_pos_pos_trivial[OF a(1) vn])
  then show ?thesis
    by (simp add: bit_iff_odd)
qed

lemma lsb_bits_int: "0 \<le> v \<Longrightarrow> lsb_bits n (nat v) = map (bit v) [0..<n]"
  by (simp add: lsb_bits_def bit_nat_iff)

lemma unat_sint:
  assumes "0 \<le> sint (w :: 32 signed word)"
  shows "unat w = nat (sint w)"
proof -
  have "\<not> msb w"
    using assms by (simp add: word_msb_sint)
  then have e: "sint w = uint w"
    by (rule sint_eq_uint)
  show ?thesis
    unfolding e by (rule unat_eq_nat_uint)
qed

lemma sint_add_small:
  fixes w :: "32 signed word"
  assumes "0 \<le> sint w + x" "sint w + x < 2 ^ 31"
  shows "sint (w + word_of_int x) = sint w + x"
proof -
  have e1: "(word_of_int (sint w + x) :: 32 signed word) = word_of_int (sint w) + word_of_int x"
    by (rule of_int_add)
  have e2: "(word_of_int (sint w) :: 32 signed word) = w"
    by (rule word_sint.Rep_inverse)
  have "w + word_of_int x = word_of_int (sint w + x)"
    unfolding e1 e2 ..
  moreover have "sint (word_of_int (sint w + x) :: 32 signed word) = sint w + x"
    using assms by (intro sint_of_int_eq) simp_all
  ultimately show ?thesis
    by simp
qed

lemma sint_16_minus:
  fixes w :: "32 signed word"
  assumes "0 \<le> sint w" "sint w \<le> 16"
  shows "sint (0x10 - w) = 16 - sint w"
proof -
  have e1: "(word_of_int (16 - sint w) :: 32 signed word) = word_of_int 16 - word_of_int (sint w)"
    by (rule of_int_diff)
  have e2: "(word_of_int (sint w) :: 32 signed word) = w"
    by (rule word_sint.Rep_inverse)
  have "0x10 - w = (word_of_int (16 - sint w) :: 32 signed word)"
    unfolding e1 e2 by simp
  moreover have "sint (word_of_int (16 - sint w) :: 32 signed word) = 16 - sint w"
    using assms by (intro sint_of_int_eq) simp_all
  ultimately show ?thesis
    by simp
qed

lemma bytes_bits_app: "bytes_bits (xs @ ys) = bytes_bits xs @ bytes_bits ys"
  by (simp add: bytes_bits_def)

lemma send_bits'_correct:
  fixes s :: lifted_globals and vl ln :: int
  assumes bw: "bw_ok B s" and m: "omem_ok s" and v: "0 \<le> vl" "vl < 2 ^ nat ln" and l: "1 \<le> ln" "ln \<le> 15"
  shows "send_bits' vl ln \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ lsb_bits (nat ln) (nat vl)) t \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  obtain ob where ob: "ob_ok (pre @ ob) s" and B: "B = bytes_bits ob @ pend s"
    using bw unfolding bw_ok_def by blast
  define k where "k = nat (sint (bi_valid_'' s))"
  define L where "L = nat ln"
  have k: "0 \<le> sint (bi_valid_'' s)" "sint (bi_valid_'' s) \<le> 16" and hz: "\<forall>n. k \<le> n \<longrightarrow> \<not> bit (bi_buf_'' s) n"
    using bw unfolding bw_ok_def k_def by simp_all
  have k16: "k \<le> 16" and sk: "sint (bi_valid_'' s) = int k"
    using k by (simp_all add: k_def)
  have uk: "unat (bi_valid_'' s) = k"
    using unat_sint[OF k(1)] by (simp add: k_def)
  have L: "1 \<le> L" "L \<le> 15" "ln = int L"
    using l by (simp_all add: L_def)
  have vL: "vl < 2 ^ L"
    using v(2) by (simp add: L_def)
  have vhi: "\<And>n. L \<le> n \<Longrightarrow> \<not> bit vl n"
    using int_high_bit[OF v(1) vL] by blast
  have vb: "nat vl * 2 ^ k < 2147483648"
  proof -
    have "nat vl < 2 ^ 15"
    proof -
      have "vl < 2 ^ 15"
        using vL L power_increasing[of L 15 "2::int"] by linarith
      then show ?thesis
        using v(1) by (simp add: nat_less_iff)
    qed
    moreover have "(2::nat) ^ k \<le> 2 ^ 16"
      using k16 by (intro power_increasing) simp_all
    ultimately have "nat vl * 2 ^ k < 2 ^ 15 * 2 ^ 16"
      by (intro mult_less_le_imp_less) simp_all
    then show ?thesis
      by simp
  qed
  define W where "W = SCAST(32 signed \<rightarrow> 16) (UCAST(16 \<rightarrow> 32 signed) (bi_buf_'' s) || (word_of_int vl << k))"
  have bW: "bit W n \<longleftrightarrow> n < 16 \<and> (bit (bi_buf_'' s) n \<or> (k \<le> n \<and> bit vl (n - k)))" for n
    unfolding W_def using bit_or_shift[of k "bi_buf_'' s" vl n] k16 by simp
  have lsbv: "lsb_bits L (nat vl) = map (bit vl) [0..<L]"
    by (rule lsb_bits_int[OF v(1)])
  show ?thesis
    unfolding send_bits'_def
    apply (simp only: bs16 PB_bind PS_bind PB_def[symmetric] PS_def[symmetric])
    apply runs_to_vcg
    subgoal using L by simp
    subgoal using L by simp
    subgoal using L by (simp add: INT_MAX_def)
    subgoal using L by (simp add: INT_MAX_def)
    subgoal using k by (simp add: word_sle_eq)
    subgoal using vb uk by simp
    subgoal using v by simp
    subgoal premises c
    proof -
      have kL: "16 < k + L"
        using c sk L by simp
      have k1: "16 - k < 16"
        using kL L by linarith
      have kmin: "sint (0x10 - bi_valid_'' s) = int (16 - k)"
        using sint_16_minus[OF k] sk k16 by simp
      have uj: "unat (0x10 - bi_valid_'' s) = 16 - k"
        using unat_sint[of "0x10 - bi_valid_'' s"] kmin by simp
      define N where "N = SCAST(32 signed \<rightarrow> 16) (UCAST(16 \<rightarrow> 32 signed) (SCAST(32 signed \<rightarrow> 16) (word_of_int vl)) >> (16 - k))"
      have bN: "bit N n \<longleftrightarrow> n + (16 - k) < 16 \<and> bit vl (n + (16 - k))" for n
        unfolding N_def using bit_val_shift[of "16 - k" vl n] k1 by simp
      have nv: "sint (bi_valid_'' s + (word_of_int ln - 0x10)) = int (k + L - 16)"
      proof -
        have "word_of_int ln - (0x10 :: 32 signed word) = word_of_int (ln - 16)"
          by (simp add: of_int_diff)
        then have "sint (bi_valid_'' s + (word_of_int ln - 0x10)) = sint (bi_valid_'' s) + (ln - 16)"
          using sint_add_small[of "bi_valid_'' s" "ln - 16"] sk L kL k16 by simp
        then show ?thesis
          using sk L kL by simp
      qed
      have bits: "pend s @ map (bit vl) [0..<L] = map (bit W) [0..<16] @ map (bit N) [0..<k + L - 16]"
      proof (rule nth_equalityI)
        show "length (pend s @ map (bit vl) [0..<L]) = length (map (bit W) [0..<16] @ map (bit N) [0..<k + L - 16])"
          using kL by (simp add: pend_def k_def)
        fix n assume n: "n < length (pend s @ map (bit vl) [0..<L])"
        then have nk: "n < k + L"
          by (simp add: pend_def k_def)
        show "(pend s @ map (bit vl) [0..<L]) ! n = (map (bit W) [0..<16] @ map (bit N) [0..<k + L - 16]) ! n"
        proof (cases "n < k")
          case True
          then show ?thesis
            using bW k16 by (simp add: pend_def k_def nth_append)
        next
          case False
          show ?thesis
          proof (cases "n < 16")
            case True
            then show ?thesis
              using bW hz False nk by (simp add: pend_def k_def nth_append)
          next
            case F2: False
            have e: "n - 16 + (16 - k) = n - k"
              using F2 False k16 by simp
            have nl: "n - k < 16"
              using nk L by linarith
            show ?thesis
              using bN F2 False nk k16 nl by (simp add: pend_def k_def nth_append e)
          qed
        qed
      qed
      have hzN: "\<forall>n. k + L - 16 \<le> n \<longrightarrow> \<not> bit N n"
        using bN vhi kL by (auto simp: add.commute)
      have post: "bw_ok (B @ lsb_bits (nat ln) (nat vl)) (bi_valid_''_update (\<lambda>a. a + (word_of_int ln - 0x10)) (t\<lparr>bi_buf_'' := N\<rparr>))"
        if okt: "ob_ok (pre @ ob @ [lo16 W, hi16 W]) t" and bvt: "bi_valid_'' t = bi_valid_'' s" for t
      proof -
        have "B @ lsb_bits (nat ln) (nat vl) = bytes_bits (ob @ [lo16 W, hi16 W]) @
            pend (bi_valid_''_update (\<lambda>a. a + (word_of_int ln - 0x10)) (t\<lparr>bi_buf_'' := N\<rparr>))"
          using B bits lsbv nv bvt by (simp add: bytes_bits_app bytes_bits_short pend_def L_def)
        then show ?thesis
          unfolding bw_ok_def using okt nv hzN kL L k16 bvt by auto
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF PS_correct[where ob = "pre @ ob"]])
        subgoal using ob by simp
        subgoal using m by simp
        subgoal premises e for t using oerase_bi_buf[OF e] by simp
        subgoal premises q for r t
        proof -
          have q1: "r = Result ()" "ob_ok (pre @ ob @ [lo16 W, hi16 W]) t"
            and fr: "oframe (bi_buf_''_update (\<lambda>a. SCAST(32 signed \<rightarrow> 16) (UCAST(16 \<rightarrow> 32 signed) a ||
              (word_of_int vl << unat (bi_valid_'' s)))) s) t"
            using q by (simp_all add: W_def uk lo16_def hi16_def)
          have bvt: "bi_valid_'' t = bi_valid_'' s"
            using arg_cong[OF conjunct1[OF fr[unfolded oframe_def]], of bi_valid_''] by (simp add: oerase_def)
          have bft: "bframe s t"
            using oframe_bframe[OF fr] by simp
          have mt: "omem_ok t"
            using omem_ok_oframe[OF _ fr] m by simp
          show ?thesis
            unfolding q1(1)
            apply simp
            apply runs_to_vcg
            subgoal using scast_sub16[OF sk k16] bvt by simp
            using post[OF q1(2) bvt] bft mt bvt unat_scast_sub16[OF sk k16] by (simp_all add: N_def)
        qed
        done
    qed
    subgoal using k by (simp add: word_sle_eq)
    subgoal using vb uk by simp
    subgoal using v by simp
    subgoal using sk L k16 by (simp add: INT_MAX_def)
    subgoal using sk L k16 by (simp add: INT_MAX_def)
    subgoal premises c
    proof -
      have kL: "k + L \<le> 16"
        using c sk L by simp
      have nv: "sint (bi_valid_'' s + word_of_int ln) = int (k + L)"
        using sint_add_small[of "bi_valid_'' s" ln] sk L kL by simp
      have bits: "pend s @ map (bit vl) [0..<L] = map (bit W) [0..<k + L]"
      proof (rule nth_equalityI)
        show "length (pend s @ map (bit vl) [0..<L]) = length (map (bit W) [0..<k + L])"
          by (simp add: pend_def k_def)
        fix n assume n: "n < length (pend s @ map (bit vl) [0..<L])"
        then have nk: "n < k + L"
          by (simp add: pend_def k_def)
        show "(pend s @ map (bit vl) [0..<L]) ! n = map (bit W) [0..<k + L] ! n"
        proof (cases "n < k")
          case True
          then show ?thesis
            using bW k16 by (simp add: pend_def k_def nth_append)
        next
          case False
          then show ?thesis
            using bW hz nk kL by (simp add: pend_def k_def nth_append)
        qed
      qed
      have hzW: "\<forall>n. k + L \<le> n \<longrightarrow> \<not> bit W n"
        using bW hz vhi by auto
      define t where "t = bi_valid_''_update (\<lambda>a. a + word_of_int ln) (bi_buf_''_update
        (\<lambda>a. SCAST(32 signed \<rightarrow> 16) (UCAST(16 \<rightarrow> 32 signed) a || (word_of_int vl << k))) s)"
      have "B @ lsb_bits (nat ln) (nat vl) = bytes_bits ob @ pend t"
        using B bits lsbv nv L(3) by (simp add: pend_def t_def W_def) (metis nat_int of_nat_add)
      then have "bw_ok (B @ lsb_bits (nat ln) (nat vl)) t"
        unfolding bw_ok_def using ob nv hzW kL by (auto simp: t_def W_def)
      then show ?thesis
        by (simp add: t_def uk)
    qed
    subgoal using m by simp
    done
qed

subsection \<open>\<open>bi_windup\<close>\<close>

lemma bit_ucast8: "bit (UCAST(16 \<rightarrow> 8) w) n \<longleftrightarrow> n < 8 \<and> bit w n"
  by (auto simp: bit_simps)

lemma bytes_bits_byte: "bytes_bits [b] = map (bit b) [0..<8]"
  by (simp add: bytes_bits_def byte_bits_def)

lemma bi_windup'_correct:
  fixes s :: lifted_globals
  assumes bw: "bw_ok B s" and m: "omem_ok s"
  shows "bi_windup' \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> bw_ok (B @ replicate ((8 - length B mod 8) mod 8) False) t \<and>
    bi_valid_'' t = 0 \<and> bframe s t \<and> omem_ok t\<rbrace>"
proof -
  obtain ob where ob: "ob_ok (pre @ ob) s" and B: "B = bytes_bits ob @ pend s"
    using bw unfolding bw_ok_def by blast
  define k where "k = nat (sint (bi_valid_'' s))"
  have k: "0 \<le> sint (bi_valid_'' s)" "sint (bi_valid_'' s) \<le> 16" and hz: "\<forall>n. k \<le> n \<longrightarrow> \<not> bit (bi_buf_'' s) n"
    using bw unfolding bw_ok_def k_def by simp_all
  have sk: "sint (bi_valid_'' s) = int k" and k16: "k \<le> 16"
    using k by (simp_all add: k_def)
  have lB: "length B mod 8 = k mod 8"
    using B by (simp add: pend_def k_def length_concat bytes_bits_def byte_bits_def comp_def sum_list_triv)
  have pb: "pend s = map (bit (bi_buf_'' s)) [0..<k]"
    by (simp add: pend_def k_def)
  have zero: "bw_ok C (bi_valid_''_update (\<lambda>_. 0) (bi_buf_''_update (\<lambda>_. 0) t))" if "ob_ok (pre @ ob') t" "C = bytes_bits ob'" for C ob' t
    using that unfolding bw_ok_def by (auto simp: pend_def)
  show ?thesis
    unfolding bi_windup'_def
    apply (simp only: PB_bind PS_bind PB_def[symmetric] PS_def[symmetric])
    apply runs_to_vcg
    subgoal premises c
      apply (rule runs_to_weaken[OF PS_correct[OF ob m]])
      subgoal premises e for t using oerase_bi_buf[OF e] by simp
      subgoal premises q for r t
      proof -
        have k8: "8 < k"
          using c sk by (simp add: word_sless_alt)
        have pad: "(8 - length B mod 8) mod 8 = 16 - k"
          using lB k8 k16 by (cases "k = 16") (simp_all add: mod_if)
        have "map (bit (bi_buf_'' s)) [0..<16] = pend s @ replicate (16 - k) False"
        proof (rule nth_equalityI)
          show "length (map (bit (bi_buf_'' s)) [0..<16]) = length (pend s @ replicate (16 - k) False)"
            using k16 by (simp add: pb)
          fix n assume "n < length (map (bit (bi_buf_'' s)) [0..<16])"
          then show "map (bit (bi_buf_'' s)) [0..<16] ! n = (pend s @ replicate (16 - k) False) ! n"
            using hz k16 by (simp add: pb nth_append)
        qed
        then have "B @ replicate ((8 - length B mod 8) mod 8) False = bytes_bits (ob @ [lo16 (bi_buf_'' s), hi16 (bi_buf_'' s)])"
          using B pad by (simp add: bytes_bits_app bytes_bits_short)
        then show ?thesis
          apply (simp add: runs_to_iff)
          using q zero[of "ob @ [lo16 (bi_buf_'' s), hi16 (bi_buf_'' s)]" t] oframe_bframe omem_ok_oframe[OF m]
          by (auto simp: lo16_def hi16_def)
      qed
      done
    subgoal premises c
      apply (rule runs_to_weaken[OF PB_correct[OF ob m]])
      subgoal premises q for r t
      proof -
        have k8: "0 < k" "k \<le> 8"
          using c sk by (simp_all add: word_sless_alt)
        have pad: "(8 - length B mod 8) mod 8 = 8 - k"
          using lB k8 by (cases "k = 8") simp_all
        have "map (bit (UCAST(16 \<rightarrow> 8) (bi_buf_'' s))) [0..<8] = pend s @ replicate (8 - k) False"
        proof (rule nth_equalityI)
          show "length (map (bit (UCAST(16 \<rightarrow> 8) (bi_buf_'' s))) [0..<8]) = length (pend s @ replicate (8 - k) False)"
            using k8 by (simp add: pb)
          fix n assume "n < length (map (bit (UCAST(16 \<rightarrow> 8) (bi_buf_'' s))) [0..<8])"
          then show "map (bit (UCAST(16 \<rightarrow> 8) (bi_buf_'' s))) [0..<8] ! n = (pend s @ replicate (8 - k) False) ! n"
            using hz k8 by (simp add: pb nth_append bit_ucast8)
        qed
        then have "B @ replicate ((8 - length B mod 8) mod 8) False = bytes_bits (ob @ [UCAST(16 \<rightarrow> 8) (bi_buf_'' s)])"
          using B pad by (simp add: bytes_bits_app bytes_bits_byte)
        then show ?thesis
          apply (simp add: runs_to_iff)
          using q zero[of "ob @ [UCAST(16 \<rightarrow> 8) (bi_buf_'' s)]" t] oframe_bframe omem_ok_oframe[OF m] by auto
      qed
      done
    subgoal premises c
    proof -
      have k0: "k = 0"
        using c sk by (simp add: word_sless_alt)
      have "B @ replicate ((8 - length B mod 8) mod 8) False = bytes_bits ob"
        using B lB k0 by (simp add: pend_def k_def)
      then show ?thesis
        apply (simp add: runs_to_iff)
        using zero[OF ob] m by simp
    qed
    subgoal using m by simp
    done
qed

end

end
