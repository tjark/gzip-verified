theory Zip_Rsync
  imports Zip_Ct_Tally
begin

section \<open>The rolling checksum of \<open>--rsyncable\<close>: \<open>rsync_roll\<close>\<close>

text \<open>
  \<open>rsync_roll\<close> only updates the rolling sum \<open>rsync_sum\<close> and possibly the next sequence point
  \<open>rsync_chunk_end\<close>.  The value of the sum does not matter for correctness; what matters is
  that \<open>rsync_roll start num\<close> reads only the window and sets \<open>rsync_chunk_end\<close>, if it was
  unset (\<open>0xFFFFFFFF\<close>), to a position in \<open>[start, start + num)\<close>.
\<close>

context zip_pre
begin

definition rr1 :: "32 word \<Rightarrow> 32 word \<Rightarrow> (unit, 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "rr1 start num = do { i::32 word \<leftarrow> whileLoop (\<lambda>(i::32 word) s::lifted_globals. i < (0x1000::32 word)) (\<lambda>i::32 word. do { when (i = start + num) (throw ()); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint i)); modify (\<lambda>s::lifted_globals. rsync_sum_''_update (\<lambda>a::ulg. a + UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (window_'' s +\<^sub>p uint i))) s); return (i + 1) }) }) start; return (num - ((0x1000::32 word) - start), 0x1000::32 word) }"

definition rr2 :: "32 word \<Rightarrow> 32 word \<Rightarrow> (unit, lifted_globals) res_monad" where
  "rr2 start num = do { i::32 word \<leftarrow> whileLoop (\<lambda>(i::32 word) s::lifted_globals. i < start + num) (\<lambda>i::32 word. do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint i)); modify (\<lambda>s::lifted_globals. rsync_sum_''_update (\<lambda>a::ulg. a + UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (window_'' s +\<^sub>p uint i))) s); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (i - (0x1000::32 word)))); modify (\<lambda>s::lifted_globals. rsync_sum_''_update (\<lambda>a::ulg. a - UCAST(8 \<rightarrow> addr_bitsize) (heap_w8 s (window_'' s +\<^sub>p uint (i - (0x1000::32 word))))) s); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. rsync_chunk_end_'' s = (0xFFFFFFFF::ulg)); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret) (gets (\<lambda>s::lifted_globals. if rsync_sum_'' s mod (0x1000::ulg) = 0 then 1 else 0)) (return 0); unless (ret = 0) (modify (rsync_chunk_end_''_update (\<lambda>old::ulg. ulg_of_u32 i))); return (i + 1) }) start; skip }"

lemma rsync_roll'_split:
  "rsync_roll' start num = finally (do { (num, start) \<leftarrow> condition (\<lambda>s. start < 0x1000) (rr1 start num) (return (num, start)); liftE (rr2 start num) })"
  unfolding rsync_roll'_def rr1_def rr2_def by (rule refl)

text \<open>The states reachable by updating the two rsync variables, with a sequence point in
  \<open>[lo, hi)\<close> if there was none.\<close>

definition rr_upd :: "nat \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "rr_upd lo hi s t \<longleftrightarrow> (\<exists>sm ce. t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. ce) s) \<and>
     (rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> ce = rsync_chunk_end_'' s) \<and>
     (rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> ce = 0xFFFFFFFF \<or> (lo \<le> unat ce \<and> unat ce < hi)))"

lemma rs_upd_id: "rsync_sum_''_update (\<lambda>_. rsync_sum_'' s) (rsync_chunk_end_''_update (\<lambda>_. rsync_chunk_end_'' s) s) = s"
  by (cases s) simp

lemma rs_upd_sum: "rsync_sum_''_update f (rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)) =
    rsync_sum_''_update (\<lambda>_. f sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
  by (cases s) simp

lemma rr_upd_refl: "rr_upd lo hi s s"
  unfolding rr_upd_def
  by (rule exI[of _ "rsync_sum_'' s"], rule exI[of _ "rsync_chunk_end_'' s"]) (simp only: rs_upd_id simp_thms, blast)

lemma rr_upd_sum:
  assumes r: "rr_upd lo hi s t"
  shows "rr_upd lo hi s (rsync_sum_''_update f t)"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    and h1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c = rsync_chunk_end_'' s"
    and h2: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (lo \<le> unat c \<and> unat c < hi)"
    using r unfolding rr_upd_def by blast
  show ?thesis
    unfolding rr_upd_def t rs_upd_sum
    by (rule exI[of _ "f sm"], rule exI[of _ c]) (use h1 h2 in blast)
qed

lemma rr_upd_mono:
  assumes r: "rr_upd lo hi s t" and h: "hi \<le> hi'"
  shows "rr_upd lo hi' s t"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    and h1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c = rsync_chunk_end_'' s"
    and h2: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (lo \<le> unat c \<and> unat c < hi)"
    using r unfolding rr_upd_def by blast
  have h2': "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (lo \<le> unat c \<and> unat c < hi')"
    using h2 h by auto
  show ?thesis
    unfolding rr_upd_def
    by (rule exI[of _ sm], rule exI[of _ c]) (use t h1 h2' in blast)
qed

lemma rr_upd_cases:
  assumes "rr_upd lo hi s t"
  shows "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_chunk_end_'' t = rsync_chunk_end_'' s"
    "rsync_chunk_end_'' s = 0xFFFFFFFF \<Longrightarrow> rsync_chunk_end_'' t = 0xFFFFFFFF \<or>
       (lo \<le> unat (rsync_chunk_end_'' t) \<and> unat (rsync_chunk_end_'' t) < hi)"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    and h1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c = rsync_chunk_end_'' s"
    and h2: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (lo \<le> unat c \<and> unat c < hi)"
    using assms unfolding rr_upd_def by blast
  have ct: "rsync_chunk_end_'' t = c" unfolding t by simp
  show "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<Longrightarrow> rsync_chunk_end_'' t = rsync_chunk_end_'' s"
    using h1 ct by simp
  show "rsync_chunk_end_'' s = 0xFFFFFFFF \<Longrightarrow> rsync_chunk_end_'' t = 0xFFFFFFFF \<or>
       (lo \<le> unat (rsync_chunk_end_'' t) \<and> unat (rsync_chunk_end_'' t) < hi)"
    using h2 ct by simp
qed

lemma rr_upd_fun:
  assumes r: "rr_upd lo hi s t"
    and f: "\<And>y sm c. f (rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) y)) =
      rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) (f y))"
    and fc: "\<And>y. rsync_chunk_end_'' (f y) = rsync_chunk_end_'' y"
  shows "rr_upd lo hi (f s) (f t)"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    and h1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c = rsync_chunk_end_'' s"
    and h2: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (lo \<le> unat c \<and> unat c < hi)"
    using r unfolding rr_upd_def by blast
  show ?thesis
    unfolding rr_upd_def t f fc
    by (rule exI[of _ sm], rule exI[of _ c]) (use h1 h2 in simp)
qed

lemma rr_upd_sel:
  assumes "rr_upd lo hi s t"
  shows "window_'' t = window_'' s" "heap_w8 t = heap_w8 s" "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    using assms unfolding rr_upd_def by blast
  show "window_'' t = window_'' s" "heap_w8 t = heap_w8 s" "\<And>p. IS_VALID(8 word) t p = IS_VALID(8 word) s p"
    unfolding t by simp_all
qed

lemma unat_inc32:
  fixes w :: "32 word"
  assumes "unat w < 65536"
  shows "unat (w + 1) = unat w + 1"
proof -
  have a: "unat w + unat (1::32 word) < 2 ^ LENGTH(32)"
    using assms by simp
  show ?thesis
    using unat_add_lem[THEN iffD1, OF a] by simp
qed

lemma unat_add32:
  fixes a b :: "32 word"
  assumes "unat a + unat b \<le> 65536"
  shows "unat (a + b) = unat a + unat b"
proof -
  have "unat a + unat b < 2 ^ LENGTH(32)"
    using assms by simp
  then show ?thesis
    by (rule unat_add_lem[THEN iffD1])
qed

lemma unat_sub32:
  fixes a b :: "32 word"
  assumes "unat b \<le> unat a"
  shows "unat (a - b) = unat a - unat b"
  using assms by (simp add: unat_sub word_le_nat_alt)

lemma rr1_correct:
  fixes s :: lifted_globals and start num :: "32 word"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and b: "unat start + unat num \<le> 65536" and st: "unat start < 4096"
  shows "rr1 start num \<bullet> s \<lbrace>\<lambda>r t. rr_upd 0 0 s t \<and>
    (\<forall>n' st'. r = Result (n', st') \<longrightarrow> unat st' = 4096 \<and> unat st' + unat n' = unat start + unat num)\<rbrace>"
proof -
  define LI where "LI = (\<lambda>(r :: (unit option, 32 word) exception_or_result) (t :: lifted_globals). rr_upd 0 0 s t \<and>
    (\<forall>i. r = Result i \<longrightarrow> unat start \<le> unat i \<and> unat i \<le> 4096 \<and> unat i \<le> unat start + unat num))"
  show ?thesis
    unfolding rr1_def
    apply (rule runs_to_bind)
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(i :: 32 word, t :: lifted_globals). 4096 - unat i)"])
    subgoal by simp
    subgoal unfolding LI_def using st b by (simp add: rr_upd_refl)
    subgoal premises p for i t
    proof -
      have r: "rr_upd 0 0 s t" and i: "unat start \<le> unat i" "unat i \<le> 4096" "unat i \<le> unat start + unat num"
        using p unfolding LI_def by (timed 60 \<open>auto\<close>)
      have i4: "unat i = 4096"
        using p i by (timed 60 \<open>auto simp: word_less_nat_alt not_less\<close>)
      have e1: "unat ((0x1000::32 word) - start) = 4096 - unat start"
        using unat_sub32[of start "0x1000"] st by simp
      have e: "unat (num - (0x1000 - start)) = unat start + unat num - 4096"
        using unat_sub32[of "0x1000 - start" num] e1 i i4 st by simp
      show ?thesis
        apply runs_to_vcg
        using r e st i i4 by simp_all
    qed
    subgoal premises p for e t
      using p unfolding LI_def by (timed 60 \<open>auto\<close>)
    subgoal premises p for i t
    proof -
      have r: "rr_upd 0 0 s t" and i: "unat start \<le> unat i" "unat i \<le> 4096" "unat i \<le> unat start + unat num"
        using p unfolding LI_def by (timed 60 \<open>auto\<close>)
      have lt: "unat i < 4096"
        using p by (timed 60 \<open>auto simp: word_less_nat_alt\<close>)
      have ui: "unat (i + 1) = unat i + 1"
        by (rule unat_inc32) (use lt in simp)
      have sn: "unat (start + num) = unat start + unat num"
        using unat_add32[OF b] .
      note sel = rr_upd_sel[OF r]
      have vi: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint i)"
        using v8[rule_format, of "unat i"] lt sel by simp
      have ne: "i \<noteq> start + num \<Longrightarrow> unat i + 1 \<le> unat start + unat num"
      proof -
        assume a: "i \<noteq> start + num"
        have "unat i \<noteq> unat (start + num)"
        proof
          assume "unat i = unat (start + num)"
          then have "i = start + num" by (rule word_unat_eq_iff[THEN iffD2])
          then show False using a by simp
        qed
        then show ?thesis using sn i(3) by simp
      qed
      show ?thesis
        apply runs_to_vcg
        using r i lt ui vi sn ne unfolding LI_def
        by (timed 60 \<open>auto simp: rr_upd_sum\<close>)
    qed
    done
qed

lemma unat_ucast_ulg: "unat (UCAST(32 \<rightarrow> addr_bitsize) i) = unat i"
  by (rule unat_ucast_up_simp) simp

lemma rr_upd_ce:
  assumes r: "rr_upd lo hi s t" and ce: "rsync_chunk_end_'' t = 0xFFFFFFFF"
    and i: "lo \<le> unat i" "unat i < hi'" and h: "hi \<le> hi'"
  shows "rr_upd lo hi' s (rsync_chunk_end_''_update (\<lambda>_. ulg_of_u32 i) t)"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    and c1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c = rsync_chunk_end_'' s"
    using r unfolding rr_upd_def by blast
  have cF: "c = 0xFFFFFFFF" using ce unfolding t by simp
  have sF: "rsync_chunk_end_'' s = 0xFFFFFFFF" using c1 cF by blast
  have e: "rsync_chunk_end_''_update (\<lambda>_. ulg_of_u32 i) t =
      rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. ulg_of_u32 i) s)"
    unfolding t by simp
  have u: "lo \<le> unat (ulg_of_u32 i)" "unat (ulg_of_u32 i) < hi'"
    using i h unat_ulg_of_u32[of i] by simp_all
  show ?thesis
    unfolding rr_upd_def e
    by (rule exI[of _ sm], rule exI[of _ "ulg_of_u32 i"]) (use sF u in simp)
qed

lemma rr2_correct:
  fixes s :: lifted_globals and st n :: "32 word"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and b: "unat st + unat n \<le> 65536" and st: "4096 \<le> unat st"
  shows "rr2 st n \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rr_upd (unat st) (unat st + unat n) s t\<rbrace>"
proof -
  define I where "I = (\<lambda>(i :: 32 word) (t :: lifted_globals). unat st \<le> unat i \<and> unat i \<le> unat st + unat n \<and>
    rr_upd (unat st) (unat i) s t)"
  have sn: "unat (st + n) = unat st + unat n"
    using unat_add32[OF b] .
  show ?thesis
    unfolding rr2_def
    apply (rule runs_to_bind)
    apply (rule runs_to_whileLoop_res'[where I = I and R = "measure (\<lambda>(i :: 32 word, t :: lifted_globals). 65536 - unat i)"])
    subgoal by simp
    subgoal unfolding I_def by (simp add: rr_upd_refl)
    subgoal premises p for i t
    proof -
      have "unat i = unat st + unat n"
        using p sn unfolding I_def by (simp add: word_less_nat_alt)
      then show ?thesis
        using p unfolding I_def by runs_to_vcg simp
    qed
    subgoal premises p for i t
    proof -
      have r: "rr_upd (unat st) (unat i) s t" and i: "unat st \<le> unat i" "unat i \<le> unat st + unat n"
        using p unfolding I_def by (timed 60 \<open>auto\<close>)
      have lt: "unat i < unat st + unat n"
        using p sn by (timed 60 \<open>auto simp: word_less_nat_alt\<close>)
      have ui: "unat (i + 1) = unat i + 1"
        by (rule unat_inc32) (use lt b in simp)
      have um: "unat (i - 0x1000) = unat i - 4096"
        using unat_sub32[of "0x1000" i] i st by simp
      note sel = rr_upd_sel[OF r]
      have vi: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint i)"
        using v8[rule_format, of "unat i"] lt b sel by simp
      have vm: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint (i - 0x1000))"
      proof -
        have "IS_VALID(8 word) s (window_'' s +\<^sub>p int (unat (i - 0x1000)))"
          using v8[rule_format, of "unat i - 4096"] lt b um by simp
        then show ?thesis using sel by simp
      qed
      have K1: "\<And>f. rr_upd (unat st) (unat i + 1) s (rsync_sum_''_update f t)"
        using rr_upd_sum[OF rr_upd_mono[OF r]] by simp
      have K2: "\<And>f. rsync_chunk_end_'' t = 0xFFFFFFFF \<Longrightarrow>
          rr_upd (unat st) (unat i + 1) s (rsync_chunk_end_''_update (\<lambda>_. ulg_of_u32 i) (rsync_sum_''_update f t))"
        by (rule rr_upd_ce[OF rr_upd_sum[OF r]]) (use i in simp_all)
      show ?thesis
        apply runs_to_vcg
        using i lt ui vi vm b K1 K2 unfolding I_def
        by (timed 60 \<open>auto\<close>)
    qed
    done
qed

lemma cond_TF:
  "condition (\<lambda>s. True) a b = a" "condition (\<lambda>s. False) a b = b"
  by (timed 60 \<open>(rule spec_monad_eqI; simp add: runs_to_iff)+\<close>)

lemma rr_upd_00:
  assumes r: "rr_upd 0 0 s t"
  shows "rr_upd lo hi s t"
proof -
  obtain sm c where t: "t = rsync_sum_''_update (\<lambda>_. sm) (rsync_chunk_end_''_update (\<lambda>_. c) s)"
    and h1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c = rsync_chunk_end_'' s"
    and h2: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (0 \<le> unat c \<and> unat c < 0)"
    using r unfolding rr_upd_def by blast
  have h2': "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c = 0xFFFFFFFF \<or> (lo \<le> unat c \<and> unat c < hi)"
    using h2 by simp
  show ?thesis
    unfolding rr_upd_def
    by (rule exI[of _ sm], rule exI[of _ c]) (use t h1 h2' in blast)
qed

lemma rr_upd_trans:
  assumes r1: "rr_upd 0 0 s t" and r2: "rr_upd a b t u" and ab: "lo \<le> a" "b \<le> hi"
  shows "rr_upd lo hi s u"
proof -
  obtain sm1 c1 where t: "t = rsync_sum_''_update (\<lambda>_. sm1) (rsync_chunk_end_''_update (\<lambda>_. c1) s)"
    and h1: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c1 = rsync_chunk_end_'' s"
    and h2: "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c1 = 0xFFFFFFFF \<or> (0 \<le> unat c1 \<and> unat c1 < 0)"
    using r1 unfolding rr_upd_def by blast
  obtain sm2 c2 where u: "u = rsync_sum_''_update (\<lambda>_. sm2) (rsync_chunk_end_''_update (\<lambda>_. c2) t)"
    and h3: "rsync_chunk_end_'' t \<noteq> 0xFFFFFFFF \<longrightarrow> c2 = rsync_chunk_end_'' t"
    and h4: "rsync_chunk_end_'' t = 0xFFFFFFFF \<longrightarrow> c2 = 0xFFFFFFFF \<or> (a \<le> unat c2 \<and> unat c2 < b)"
    using r2 unfolding rr_upd_def by blast
  have ct: "rsync_chunk_end_'' t = c1" unfolding t by simp
  have c1s: "c1 = rsync_chunk_end_'' s"
    using h1 h2 by (cases "rsync_chunk_end_'' s = 0xFFFFFFFF") simp_all
  have e: "u = rsync_sum_''_update (\<lambda>_. sm2) (rsync_chunk_end_''_update (\<lambda>_. c2) s)"
    unfolding u t by simp
  have c2: "rsync_chunk_end_'' s \<noteq> 0xFFFFFFFF \<longrightarrow> c2 = rsync_chunk_end_'' s"
    "rsync_chunk_end_'' s = 0xFFFFFFFF \<longrightarrow> c2 = 0xFFFFFFFF \<or> (lo \<le> unat c2 \<and> unat c2 < hi)"
    using h3 h4 ct c1s ab by auto
  show ?thesis
    unfolding rr_upd_def e
    by (rule exI[of _ sm2], rule exI[of _ c2]) (use c2 in simp)
qed

lemma rr_cond_correct:
  fixes s :: lifted_globals and start num :: "32 word"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and b: "unat start + unat num \<le> 65536"
  shows "condition (\<lambda>s. start < 0x1000) (rr1 start num) (return (num, start)) \<bullet> s \<lbrace>\<lambda>r t. rr_upd 0 0 s t \<and>
    (\<forall>n' st'. r = Result (n', st') \<longrightarrow> 4096 \<le> unat st' \<and> unat st' + unat n' = unat start + unat num \<and>
       unat start \<le> unat st')\<rbrace>"
proof (cases "start < 0x1000")
  case True
  have st: "unat start < 4096"
    using True by (simp add: word_less_nat_alt)
  show ?thesis
    apply (simp only: True simp_thms cond_TF)
    apply (rule runs_to_weaken[OF rr1_correct[OF v8 b st]])
    using st by (timed 60 \<open>auto\<close>)
next
  case False
  have st: "4096 \<le> unat start"
    using False by (simp add: word_less_nat_alt not_less)
  show ?thesis
    apply (simp only: False simp_thms cond_TF)
    apply (timed 60 \<open>runs_to_vcg\<close>)
    using st by (timed 60 \<open>simp_all add: rr_upd_refl\<close>)
qed

theorem rsync_roll'_correct:
  fixes s :: lifted_globals and start num :: "32 word"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and b: "unat start + unat num \<le> 65536"
  shows "rsync_roll' start num \<bullet> s \<lbrace>\<lambda>r t. r = Result () \<and> rr_upd (unat start) (unat start + unat num) s t\<rbrace>"
  unfolding rsync_roll'_split
  apply (rule runs_to_finally)
  apply (rule runs_to_bind)
  apply (rule runs_to_weaken[OF rr_cond_correct[OF v8 b]])
  apply (intro conjI allI impI)
  subgoal premises p for r t v
  proof -
    obtain n' st' where v: "v = (n', st')"
      by (cases v)
    have r: "rr_upd 0 0 s t" and a: "4096 \<le> unat st'" "unat st' + unat n' = unat start + unat num"
      "unat start \<le> unat st'"
      using p v by (timed 60 \<open>auto\<close>)
    note sel = rr_upd_sel[OF r]
    have v8t: "\<forall>j < 65536. IS_VALID(8 word) t (window_'' t +\<^sub>p int j)"
      using v8 sel by simp
    have bt: "unat st' + unat n' \<le> 65536"
      using a b by simp
    show ?thesis
      unfolding v
      apply (simp only: prod.case)
      apply (timed 60 \<open>runs_to_vcg\<close>)
      apply (rule runs_to_weaken[OF rr2_correct[OF v8t bt a(1)]])
      using rr_upd_trans[OF r] a by (timed 60 \<open>auto\<close>)
  qed
  by (timed 60 \<open>auto intro: rr_upd_00\<close>)

end

end
