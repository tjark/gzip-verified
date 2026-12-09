theory Unzip_Total
  imports Unzip_Member
begin

section \<open>\<open>unzip\<close>: files of several members\<close>

subsection \<open>The specification, member by member\<close>

text \<open>The data of the members from position \<open>p\<close> on, the first of them at \<open>p\<close>.\<close>

definition gunzip_from :: "byte list \<Rightarrow> nat \<Rightarrow> byte list option" where
  "gunzip_from cs p = do {
     (out, e) \<leftarrow> gunzip_at cs p;
     out' \<leftarrow> gunzip_rest cs e;
     Some (out @ out')
   }"

lemma map_option_Nil_append [simp]: "map_option ((@) []) x = x"
  by (cases x) simp_all

lemma gunzip_all_from: "gunzip_all cs = gunzip_from cs 0"
  by (simp add: gunzip_all_def gunzip_from_def gunzip_def)

lemma gunzip_from_step:
  assumes "gz_header cs p = Some h" "member_body cs h = Some (out, e)"
  shows "gunzip_from cs p = map_option ((@) out) (gunzip_rest cs e)"
  using assms by (cases "gunzip_rest cs e") (simp_all add: gunzip_from_def gunzip_at_body)

lemma gunzip_from_none:
  assumes "gz_header cs p = Some h" "member_body cs h = None"
  shows "gunzip_from cs p = None"
  using assms by (simp add: gunzip_from_def gunzip_at_body)

lemma gunzip_from_no_header: "gz_header cs p = None \<Longrightarrow> gunzip_from cs p = None"
  by (simp add: gunzip_from_def gunzip_at_body)

lemma gunzip_rest_end: "length cs \<le> e \<Longrightarrow> gunzip_rest cs e = Some []"
  by (subst gunzip_rest.simps) simp

lemma gunzip_rest_one: "length cs = e + 1 \<Longrightarrow> gunzip_rest cs e = (if cs ! e = 0 then Some [] else None)"
  by (subst gunzip_rest.simps) simp

lemma gunzip_rest_magic:
  "e + 2 \<le> length cs \<Longrightarrow> gz_magic (cs ! e) (cs ! (e + 1)) \<Longrightarrow> gunzip_rest cs e = gunzip_from cs e"
  by (subst gunzip_rest.simps) (simp add: gunzip_from_def)

lemma gunzip_rest_other:
  "e + 2 \<le> length cs \<Longrightarrow> \<not> gz_magic (cs ! e) (cs ! (e + 1)) \<Longrightarrow> other_magic (cs ! e) (cs ! (e + 1)) \<Longrightarrow>
    gunzip_rest cs e = None"
  by (subst gunzip_rest.simps) simp

lemma gunzip_rest_garbage:
  "e + 2 \<le> length cs \<Longrightarrow> \<not> gz_magic (cs ! e) (cs ! (e + 1)) \<Longrightarrow> \<not> other_magic (cs ! e) (cs ! (e + 1)) \<Longrightarrow>
    gunzip_rest cs e = Some []"
  by (subst gunzip_rest.simps) simp

context gzip_all_global_addresses
begin

lemma hfP_ge: "10 \<le> hfP cs f"
proof -
  define p1 where "p1 = (if bit f 2 then 12 + le_nat [pbyte8 cs 10, pbyte8 cs 11] else 10)"
  define p2 where "p2 = (if bit f 3 then zstrP cs p1 else p1)"
  define p3 where "p3 = (if bit f 4 then zstrP cs p2 else p2)"
  have "10 \<le> p1" "p1 \<le> p2" "p2 \<le> p3"
    using zstrP_ge[of p1 cs] zstrP_ge[of p2 cs] by (simp_all add: p1_def p2_def p3_def)
  moreover have "hfP cs f = p3"
    by (simp add: hfP_def Let_def p1_def p2_def p3_def)
  ultimately show ?thesis
    by simp
qed

lemma gz_headerP_ge: "gz_headerP cs = Some h \<Longrightarrow> 10 \<le> h"
  using hfP_ge[of cs "pbyte8 cs 3"]
  by (auto simp: gz_headerP_def gz_fieldsP_def split: if_splits)

lemma gz_header_bounds:
  assumes "gz_header cs p = Some e"
  shows "p < e" "e \<le> length cs"
proof -
  obtain h where "gz_headerP (drop p cs) = Some h" "e = p + h"
    using gz_header_P[OF assms] by blast
  moreover have "10 \<le> h"
    by (rule gz_headerP_ge[OF calculation(1)])
  ultimately show "p < e"
    by simp
  show "e \<le> length cs"
    using assms by (auto simp: gz_header_def gz_fields_def Option.bind_eq_Some_conv split: if_splits)
qed

text \<open>The bytes after a member, as \<open>get_method\<close> reads them.\<close>

lemma pbyte8_drop_nz: "pbyte8 (drop e cs) k \<noteq> 0 \<Longrightarrow> e + k < length cs \<and> pbyte8 (drop e cs) k = cs ! (e + k)"
  by (auto simp: pbyte8_def split: if_splits)

text \<open>
  After a member that ends at \<open>e\<close>, within the input: what \<open>get_method\<close> finds there decides the
  rest of the specification.
\<close>

lemma rest_magic_header:
  assumes e: "e < length cs" and m: "gz_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1)"
  shows "e + 2 \<le> length cs" "gunzip_rest cs e = gunzip_from cs e"
proof -
  have nz: "pbyte8 (drop e cs) 1 \<noteq> 0" "pbyte8 (drop e cs) 0 \<noteq> 0"
    using m by (auto simp: gz_magic_def)
  then show l: "e + 2 \<le> length cs"
    using pbyte8_drop_nz[of e cs 1] by simp
  have "gz_magic (cs ! e) (cs ! (e + 1))"
    using m pbyte8_drop_nz[of e cs 0] pbyte8_drop_nz[of e cs 1] nz by simp
  then show "gunzip_rest cs e = gunzip_from cs e"
    by (rule gunzip_rest_magic[OF l])
qed

lemma rest_bad_header:
  assumes e: "e < length cs" and g: "gz_headerP (drop e cs) = None"
    and m: "gz_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1) \<or> other_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1)"
  shows "gunzip_rest cs e = None"
proof -
  have nz: "pbyte8 (drop e cs) 1 \<noteq> 0" "pbyte8 (drop e cs) 0 \<noteq> 0"
    using m by (auto simp: gz_magic_def other_magic_def)
  then have l: "e + 2 \<le> length cs"
    using pbyte8_drop_nz[of e cs 1] by simp
  have b: "pbyte8 (drop e cs) 0 = cs ! e" "pbyte8 (drop e cs) 1 = cs ! (e + 1)"
    using pbyte8_drop_nz[of e cs 0] pbyte8_drop_nz[of e cs 1] nz by simp_all
  show ?thesis
  proof (cases "gz_magic (cs ! e) (cs ! (e + 1))")
    case True
    have "gz_header cs e = None"
    proof (rule ccontr)
      assume "gz_header cs e \<noteq> None"
      then obtain x where "gz_header cs e = Some x"
        by blast
      then show False
        using gz_header_P[of cs e x] g by auto
    qed
    then show ?thesis
      using gunzip_rest_magic[OF l True] gunzip_from_no_header by simp
  next
    case False
    then show ?thesis
      using gunzip_rest_other[OF l False] m b by simp
  qed
qed

lemma rest_garbage_header:
  assumes e: "e < length cs" and nm: "\<not> gz_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1)"
    and no: "\<not> other_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1)"
  shows "gunzip_rest cs e = (if pbyte8 (drop e cs) 0 \<noteq> 0 \<and> length cs = e + 1 then None else Some [])"
proof (cases "length cs = e + 1")
  case True
  have "pbyte8 (drop e cs) 0 = cs ! e"
    using True by (simp add: pbyte8_def)
  then show ?thesis
    using gunzip_rest_one[OF True] True by simp
next
  case False
  then have l: "e + 2 \<le> length cs"
    using e by simp
  have b: "pbyte8 (drop e cs) 0 = cs ! e" "pbyte8 (drop e cs) 1 = cs ! (e + 1)"
    using l by (auto simp: pbyte8_def)
  show ?thesis
    using gunzip_rest_garbage[OF l] nm no b False by simp
qed

text \<open>Arithmetic of the output bound.\<close>

lemma out_bound_add:
  fixes a b h e :: nat
  assumes "a \<le> 258 * (8 * h)" "b \<le> 258 * (8 * e - 8 * h)" "h \<le> e"
  shows "a + b \<le> 258 * (8 * e)"
proof -
  obtain k where "e = h + k"
    using assms(3) le_iff_add by blast
  then show ?thesis
    using assms by (simp add: algebra_simps)
qed

lemma out_bound_sub:
  fixes a h X c :: nat
  assumes "a \<le> 258 * (8 * h)" "8 * h \<le> X" "258 * X \<le> c"
  shows "a + 258 * (X - 8 * h) \<le> c"
proof -
  obtain k where "X = 8 * h + k"
    using assms(2) le_iff_add by blast
  then show ?thesis
    using assms by (simp add: algebra_simps)
qed

lemma out_bound_rest:
  fixes a b p h e L :: nat
  assumes "a \<le> 258 * (8 * e - 8 * h)" "b \<le> 258 * (8 * (L - e))" "p \<le> h" "h \<le> e" "e \<le> L"
  shows "a + b \<le> 258 * (8 * (L - p))"
proof -
  obtain x y z where "h = p + x" "e = h + y" "L = e + z"
    using assms(3-5) le_iff_add by metis
  then show ?thesis
    using assms(1,2) by (simp add: algebra_simps)
qed

lemma gunzip_rest_length:
  "gunzip_rest cs p = Some Y \<Longrightarrow> length Y \<le> 258 * (8 * (length cs - p))"
proof (induction "length cs - p" arbitrary: p Y rule: less_induct)
  case less
  show ?case
  proof (cases "length cs \<le> p \<or> length cs = p + 1")
    case True
    then show ?thesis
      using less.prems by (auto simp: gunzip_rest_end gunzip_rest_one split: if_splits)
  next
    case False
    then have l: "p + 2 \<le> length cs"
      by simp
    show ?thesis
    proof (cases "gz_magic (cs ! p) (cs ! (p + 1))")
      case True
      have "gunzip_from cs p = Some Y"
        using less.prems gunzip_rest_magic[OF l True] by simp
      then obtain h out e Z where gh: "gz_header cs p = Some h" and mb: "member_body cs h = Some (out, e)"
        and gr: "gunzip_rest cs e = Some Z" and Y: "Y = out @ Z"
        by (auto simp: gunzip_from_def gunzip_at_body bind_eq_Some_conv)
      have ph: "p < h"
        using gz_header_bounds[OF gh] by simp
      have mo: "length out \<le> 258 * (8 * e - 8 * h)" "h < e" "e \<le> length cs"
        using member_body_length[OF mb] by simp_all
      have "length Z \<le> 258 * (8 * (length cs - e))"
        using less.hyps[of e Z] gr mo ph by simp
      then show ?thesis
        using Y out_bound_rest[OF mo(1) _ less_imp_le[OF ph] less_imp_le[OF mo(2)] mo(3), of "length Z"] by simp
    next
      case False
      then show ?thesis
        using less.prems gunzip_rest_other[OF l] gunzip_rest_garbage[OF l]
        by (cases "other_magic (cs ! p) (cs ! (p + 1))") auto
    qed
  qed
qed

lemma gunzip_all_length:
  assumes "gunzip_all cs = Some X"
  shows "length X \<le> 258 * (8 * length cs)"
proof -
  obtain h out e Z where gh: "gz_header cs 0 = Some h" and mb: "member_body cs h = Some (out, e)"
    and gr: "gunzip_rest cs e = Some Z" and X: "X = out @ Z"
    using assms by (auto simp: gunzip_all_from gunzip_from_def gunzip_at_body bind_eq_Some_conv)
  have mo: "length out \<le> 258 * (8 * e - 8 * h)" "h < e" "e \<le> length cs"
    using member_body_length[OF mb] by simp_all
  have "length Z \<le> 258 * (8 * (length cs - e))"
    by (rule gunzip_rest_length[OF gr])
  then show ?thesis
    using X out_bound_rest[OF mo(1) _ _ less_imp_le[OF mo(2)] mo(3), of "length Z" 0] by simp
qed

text \<open>A file of one member followed by the end of the input.\<close>

lemma gunzip_all_single: "gunzip cs = Some (out, length cs) \<Longrightarrow> gunzip_all cs = Some out"
  by (simp add: gunzip_all_def gunzip_rest_end)

subsection \<open>The loop over the members\<close>

definition ubody :: "(int + unit, unit, lifted_globals) exn_monad" where
  "ubody = do {
     res \<leftarrow> liftE unzip_member';
     unless (res = 0) (throw (Inl res));
     r1 \<leftarrow> liftE input_eof';
     unless (r1 = 0) (throw (Inr ()));
     method \<leftarrow> liftE (get_method' 0);
     condition (\<lambda>s. src_eof_'' s \<noteq> 0) (throw (Inl 4)) skip;
     when (method = - 1) (throw (Inl (- 1)));
     when (method < 0) (throw (Inr ()))
   }"

text \<open>
  The output so far is \<open>X\<close>: the buffer \<open>outp\<close> of \<open>cap\<close> bytes holds as much of it as fits, and the
  overflow flag says whether all of it fits.
\<close>

definition outfacts :: "byte list \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "outfacts X outp cap t \<longleftrightarrow> unat (gz_dst_len_'' t) = min (length X) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length X) \<and>
     (\<forall>j < min (length X) (unat cap). heap_w8 t (outp +\<^sub>p int j) = X ! j)"

lemma ust_outfacts: "ust cs X t \<Longrightarrow> outfacts X (dst_'' t) (dst_cap_'' t) t"
  by (simp add: ust_def outfacts_def dst_hold_def)

text \<open>
  The invariant of the loop, before the member that starts at \<open>p\<close>, whose header ends at \<open>h\<close>:
  the output \<open>obs\<close> so far, and the rest of the specification.
\<close>

definition jinv :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "jinv cs S1 t \<longleftrightarrow> (\<exists>p h obs. gz_header cs p = Some h \<and> rd_ok cs h t \<and> ust cs obs t \<and> length obs \<le> 258 * (8 * p) \<and>
     gfr S1 t \<and> gunzip_all cs = map_option ((@) obs) (gunzip_from cs p))"

definition upost :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> nat \<Rightarrow> ((int + unit) option, unit) exception_or_result \<Rightarrow>
    lifted_globals \<Rightarrow> bool" where
  "upost cs S1 h r t \<longleftrightarrow> (\<forall>v. r = Result v \<longrightarrow> jinv cs S1 t \<and> h < rd_pos t \<and> rd_pos t \<le> length cs) \<and>
     (\<forall>res. r = Exn (Inl res) \<longrightarrow> res \<noteq> 0 \<and> gunzip_all cs = None) \<and>
     (\<forall>u. r = Exn (Inr u) \<longrightarrow> (\<exists>X. gunzip_all cs = Some X \<and> outfacts X (dst_'' S1) (dst_cap_'' S1) t))"

lemma jinv_pos:
  assumes "jinv cs S1 t"
  shows "\<exists>h. rd_pos t = h \<and> h \<le> length cs"
proof -
  obtain p h where gh: "gz_header cs p = Some h" and rd: "rd_ok cs h t"
    using assms unfolding jinv_def by blast
  have "h \<le> length cs"
    using gz_header_bounds[OF gh] by simp
  then show ?thesis
    using rd_pos_eq[OF rd] by simp
qed

text \<open>The tests of \<open>unzip\<close> after \<open>get_method\<close>.\<close>

lemma tail_runs:
  fixes m :: int
  assumes "src_eof_'' t \<noteq> 0 \<Longrightarrow> Q (Exn (Inl 4)) t" "src_eof_'' t = 0 \<Longrightarrow> m = - 1 \<Longrightarrow> Q (Exn (Inl (- 1))) t"
    "src_eof_'' t = 0 \<Longrightarrow> m \<noteq> - 1 \<Longrightarrow> m < 0 \<Longrightarrow> Q (Exn (Inr ())) t"
    "src_eof_'' t = 0 \<Longrightarrow> 0 \<le> m \<Longrightarrow> Q (Result ()) t"
  shows "(do {
     condition (\<lambda>s. src_eof_'' s \<noteq> 0) (throw (Inl 4)) skip;
     when (m = - 1) (throw (Inl (- 1)));
     when (m < 0) (throw (Inr ()))
   }) \<bullet> t \<lbrace>Q\<rbrace>"
proof (cases "src_eof_'' t = 0")
  case True
  show ?thesis
    apply (rule runs_to_bind_exception)
    apply (simp only: runs_to_condition_iff True simp_thms if_False)
    apply runs_to_vcg
    using assms True by (auto simp: not_less)
next
  case False
  show ?thesis
    apply (rule runs_to_bind_exception)
    apply (simp only: runs_to_condition_iff False simp_thms if_True)
    apply runs_to_vcg
    using assms False by auto
qed

text \<open>After a member that ends at \<open>e\<close>: \<open>input_eof\<close>, \<open>get_method\<close> and the tests of \<open>unzip\<close>.\<close>

lemma after_member:
  assumes rd: "rd_ok cs e t" and us: "ust cs obs t" and g1: "gfr S1 t" and he: "h < e"
    and lo: "length obs \<le> 258 * (8 * e)"
    and ga: "gunzip_all cs = map_option ((@) obs) (gunzip_rest cs e)"
  shows "(do {
     r1 \<leftarrow> liftE input_eof';
     unless (r1 = 0) (throw (Inr ()));
     method \<leftarrow> liftE (get_method' 0);
     condition (\<lambda>s. src_eof_'' s \<noteq> 0) (throw (Inl 4)) skip;
     when (method = - 1) (throw (Inl (- 1)));
     when (method < 0) (throw (Inr ()))
   }) \<bullet> t \<lbrace>\<lambda>r t'. upost cs S1 h r t'\<rbrace>"
proof -
  have e0: "0 < e"
    using he by simp
  have hd: "hdr_ok cs t" and dst: "dst_'' t = dst_'' S1"
    using us gfr_sel(6)[OF g1] by (simp_all add: ust_def)
  show ?thesis
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_liftE)
    apply (rule runs_to_weaken[OF input_eof'_correct[OF rd e0]])
    subgoal premises w for r t2
    proof -
      have f2: "dec_frame t t2" and ee: "src_eof_'' t2 = src_eof_'' t"
        using w by simp_all
      have us2: "ust cs obs t2"
        by (rule ust_dec_frame[OF us f2])
      have g2: "gfr S1 t2"
        by (rule gfr_trans[OF g1 dec_frame_gfr[OF f2]])
      have dst2: "dst_'' t2 = dst_'' S1" "dst_cap_'' t2 = dst_cap_'' S1"
        using gfr_sel(6,7)[OF g2] by simp_all
      show ?thesis
      proof (cases "length cs \<le> e")
        case True
        have r: "r = Result 1"
          using w True by simp
        have "gunzip_all cs = Some obs"
          using ga gunzip_rest_end[OF True] by simp
        then show ?thesis
          unfolding r using us2 dst2 ust_outfacts[OF us2] by runs_to_vcg (auto simp: upost_def)
      next
        case False
        have r: "r = Result 0" and rd2: "rd_ok cs e t2"
          using w False by simp_all
        have hd2: "hdr_ok cs t2"
          using us2 by (simp add: ust_def)
        have el: "e < length cs"
          using False by simp
        show ?thesis
          unfolding r
          apply simp
          apply (rule runs_to_bind_exception)
          apply (rule runs_to_liftE)
          apply (rule runs_to_weaken[OF get_methodT[OF rd2 hd2, where first = 0]])
          subgoal premises z for r3 t3
          proof (cases "gz_headerP (drop e cs)")
            case (Some h')
            have r3: "r3 = Result 8" and hs: "hst cs e t2 h' t3"
              using z Some by simp_all
            have rd3: "rd_ok cs (e + h') t3" and hd3: "hdr_ok cs t3" and f3: "hd_frame t2 t3"
              using hs by (simp_all add: hst_def)
            have mg: "gz_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1)"
              using Some by (simp add: gz_headerP_def gz_magic_def split: if_splits)
            have rest: "gunzip_rest cs e = gunzip_from cs e"
              using rest_magic_header[OF el mg] by simp
            show ?thesis
            proof (cases "src_eof_'' t3 = 0")
              case False
              have lt: "length cs < e + h'"
                using rd3 False by (auto simp: rd_ok_def inb_ok_def eof_ok_def)
              have "gz_header cs e = None"
              proof (rule ccontr)
                assume "gz_header cs e \<noteq> None"
                then obtain x where gx: "gz_header cs e = Some x"
                  by blast
                then obtain h2 where "gz_headerP (drop e cs) = Some h2" "x = e + h2"
                  using gz_header_P by blast
                then have "x = e + h'"
                  using Some by simp
                then show False
                  using gz_header_bounds(2)[OF gx] lt by simp
              qed
              then have "gunzip_all cs = None"
                using ga rest gunzip_from_no_header by simp
              then show ?thesis
                unfolding r3
                apply (simp only: case_exception_or_result_Result)
                apply (rule exn_bind_goal)
                apply (rule tail_runs)
                using False by (simp_all add: upost_def)
            next
              case True
              have l3: "e + h' \<le> length cs"
                using rd3 True by (auto simp: rd_ok_def inb_ok_def eof_ok_def not_less)
              have gh3: "gz_header cs e = Some (e + h')"
                by (rule gz_headerP_real[OF Some l3])
              have us3: "ust cs obs t3"
                by (rule ust_hd_frame[OF us2 f3])
              have g3: "gfr S1 t3"
                by (rule gfr_trans[OF g2 hd_frame_gfr[OF f3]])
              have "gz_header cs e = Some (e + h') \<and> rd_ok cs (e + h') t3 \<and> ust cs obs t3 \<and>
                  length obs \<le> 258 * (8 * e) \<and> gfr S1 t3 \<and> gunzip_all cs = map_option ((@) obs) (gunzip_from cs e)"
                using gh3 rd3 us3 lo g3 ga rest by simp
              then have "jinv cs S1 t3"
                unfolding jinv_def by blast
              moreover have "rd_pos t3 = e + h'"
                using rd_pos_eq[OF rd3 l3] .
              moreover have "e < e + h'"
                using gz_header_bounds(1)[OF gh3] .
              ultimately show ?thesis
                unfolding r3
                apply (simp only: case_exception_or_result_Result)
                apply (rule exn_bind_goal)
                apply (rule tail_runs)
                using True he l3 by (simp_all add: upost_def)
            qed
          next
            case None
            show ?thesis
            proof (cases "gz_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1) \<or>
                other_magic (pbyte8 (drop e cs) 0) (pbyte8 (drop e cs) 1)")
              case True
              have r3: "r3 = Result (- 1)"
                using z None True by auto
              have "gunzip_all cs = None"
                using ga rest_bad_header[OF el None True] by simp
              then show ?thesis
                unfolding r3
                apply (simp only: case_exception_or_result_Result)
                apply (rule exn_bind_goal)
                apply (rule tail_runs)
                by (simp_all add: upost_def)
            next
              case False
              have r3: "r3 = Result (- 2) \<or> r3 = Result (- 3)" and f3: "hd_frame t2 t3"
                and eo: "src_eof_'' t3 \<noteq> 0 \<longleftrightarrow> (length cs \<le> e \<or> pbyte8 (drop e cs) 0 \<noteq> 0 \<and> length cs \<le> e + 1)"
                using z None False by auto
              have rest: "gunzip_rest cs e = (if pbyte8 (drop e cs) 0 \<noteq> 0 \<and> length cs = e + 1 then None else Some [])"
                using rest_garbage_header[OF el] False by simp
              have us3: "ust cs obs t3"
                by (rule ust_hd_frame[OF us2 f3])
              have dst3: "dst_'' t3 = dst_'' S1" "dst_cap_'' t3 = dst_cap_'' S1"
                using gfr_sel(6,7)[OF gfr_trans[OF g2 hd_frame_gfr[OF f3]]] by simp_all
              show ?thesis
              proof (cases "src_eof_'' t3 = 0")
                case True
                have "gunzip_all cs = Some obs"
                  using ga rest eo True el by (auto split: if_splits)
                then show ?thesis
                  using r3 True ust_outfacts[OF us3] dst3
                  apply (elim disjE)
                   apply (simp only: case_exception_or_result_Result)
                   apply (rule exn_bind_goal)
                   apply (rule tail_runs)
                      apply (auto simp: upost_def)[4]
                  apply (simp only: case_exception_or_result_Result)
                  apply (rule exn_bind_goal)
                  apply (rule tail_runs)
                  apply (auto simp: upost_def)
                  done
              next
                case nz: False
                have "gunzip_all cs = None"
                  using ga rest eo nz el by (auto split: if_splits)
                then show ?thesis
                  using r3 nz
                  apply (elim disjE)
                   apply (simp only: case_exception_or_result_Result)
                   apply (rule exn_bind_goal)
                   apply (rule tail_runs)
                      apply (auto simp: upost_def)[4]
                  apply (simp only: case_exception_or_result_Result)
                  apply (rule exn_bind_goal)
                  apply (rule tail_runs)
                  apply (auto simp: upost_def)
                  done
              qed
            qed
          qed
          done
      qed
    qed
    done
qed

text \<open>One iteration of the loop.\<close>

lemma ubody_correct:
  assumes j: "jinv cs S1 t"
    and bn: "gunzip_all cs = None \<Longrightarrow> 258 * (8 * length cs + 2 ^ 20) \<le> out_lim"
    and bs: "\<And>X. gunzip_all cs = Some X \<Longrightarrow> length X \<le> out_lim"
  shows "ubody \<bullet> t \<lbrace>\<lambda>r t'. upost cs S1 (rd_pos t) r t'\<rbrace>"
proof -
  obtain p h obs where gh: "gz_header cs p = Some h" and rd: "rd_ok cs h t" and us: "ust cs obs t"
    and lo: "length obs \<le> 258 * (8 * p)" and g1: "gfr S1 t"
    and ga: "gunzip_all cs = map_option ((@) obs) (gunzip_from cs p)"
    using j unfolding jinv_def by blast
  have ph: "p < h" "h \<le> length cs"
    using gz_header_bounds[OF gh] by simp_all
  have e0: "src_eof_'' t = 0"
    by (rule rd_ok_eof0[OF rd ph(2)])
  have pos: "rd_pos t = h"
    by (rule rd_pos_eq[OF rd ph(2)])
  have cap: "dst_cap_'' t = dst_cap_'' S1"
    using gfr_sel(7)[OF g1] .
  have loh: "length obs \<le> 258 * (8 * h)"
    using lo ph by simp
  have bud: "length obs + 258 * (8 * length cs + 2 ^ 20 - 8 * h) \<le> out_lim"
    if mb: "member_body cs h = None"
  proof -
    have "gunzip_all cs = None"
      using ga gunzip_from_none[OF gh mb] by simp
    then have c: "258 * (8 * length cs + 2 ^ 20) \<le> out_lim"
      using bn cap by simp
    have "8 * h \<le> 8 * length cs + 2 ^ 20"
      using ph by simp
    then show ?thesis
      using out_bound_sub[OF loh _ c] by simp
  qed
  have room: "length obs + length out \<le> out_lim"
    if mb: "member_body cs h = Some (out, e)" for out e
  proof (cases "gunzip_all cs")
    case None
    have mo: "length out \<le> 258 * (8 * e - 8 * h)" "h < e" "e \<le> length cs"
      using member_body_length[OF mb] by simp_all
    have c: "258 * (8 * length cs + 2 ^ 20) \<le> out_lim"
      using bn[OF None] cap by simp
    have "length obs + length out \<le> 258 * (8 * e)"
      using out_bound_add[OF loh mo(1)] mo(2) by simp
    also have "\<dots> \<le> 258 * (8 * length cs + 2 ^ 20)"
      using mo by simp
    finally show ?thesis
      using c by simp
  next
    case (Some X)
    obtain Z where "gunzip_rest cs e = Some Z" "X = obs @ out @ Z"
      using Some ga gunzip_from_step[OF gh mb] by auto
    then show ?thesis
      using bs[OF Some] cap by simp
  qed
  have M: "liftE unzip_member' \<bullet> t \<lbrace>\<lambda>r t1. \<exists>v. r = Result v \<and> (v = 0 \<longleftrightarrow> member_body cs h \<noteq> None) \<and>
      (\<forall>out e. member_body cs h = Some (out, e) \<longrightarrow> rd_ok cs e t1 \<and> ust cs (obs @ out) t1 \<and> gfr t t1)\<rbrace>"
    apply (rule liftE_res)
    apply (rule runs_to_weaken[OF unzip_member'_iff[OF rd e0 us bud room]])
    by auto
  show ?thesis
    unfolding ubody_def pos
    apply (rule runs_to_bind_exception)
    apply (rule runs_to_weaken[OF M])
    subgoal premises w for r t1
    proof (cases "member_body cs h")
      case None
      obtain v where rv: "r = Result v" and v0: "v \<noteq> 0"
        using w None by auto
      have "gunzip_all cs = None"
        using ga gunzip_from_none[OF gh None] by simp
      then show ?thesis
        unfolding rv using v0 by runs_to_vcg (simp_all add: upost_def)
    next
      case (Some x)
      obtain out e where x: "x = (out, e)"
        by (cases x)
      have mb: "member_body cs h = Some (out, e)"
        using Some x by simp
      have r: "r = Result 0" and rd1: "rd_ok cs e t1" and us1: "ust cs (obs @ out) t1" and g: "gfr t t1"
        using w mb by auto
      have mo: "length out \<le> 258 * (8 * e - 8 * h)" "h < e"
        using member_body_length[OF mb] by simp_all
      have lo1: "length (obs @ out) \<le> 258 * (8 * e)"
        using out_bound_add[OF loh mo(1)] mo(2) by simp
      have ga1: "gunzip_all cs = map_option ((@) (obs @ out)) (gunzip_rest cs e)"
        using ga gunzip_from_step[OF gh mb] by (cases "gunzip_rest cs e") simp_all
      show ?thesis
        unfolding r
        apply simp
        apply (rule after_member[OF rd1 us1 gfr_trans[OF g1 g] mo(2) lo1 ga1])
        done
    qed
    done
qed

text \<open>
  The decompressor on any input: it returns 0 exactly for the files that the specification
  \<^const>\<open>gunzip_all\<close> accepts; then the output buffer holds as much of their data as fits, and the
  overflow flag says whether all of it fits. The output must stay below \<open>2^62\<close> bytes (Gzip's byte
  count \<open>bytes_out\<close> is a signed 64-bit number): for invalid input, the bound of 258 bytes per input
  bit (plus a margin), for valid input, the data.
\<close>

theorem unzip'_gen:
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
        \<not> in_buf inp (length cs) (hb +\<^sub>p int j) \<and> \<not> in_buf outp (unat cap) (hb +\<^sub>p int j)"
    and pool: "\<forall>x < 0x40000. IS_VALID(huft_C) s (hpl +\<^sub>p int x)"
    and bn: "gunzip_all cs = None \<Longrightarrow> 258 * (8 * length cs + 2 ^ 20) \<le> 2 ^ 62"
    and bs: "\<And>X. gunzip_all cs = Some X \<Longrightarrow> length X \<le> 2 ^ 62"
    and ct: "ctabs_ok s"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<longleftrightarrow> gunzip_all cs \<noteq> None) \<and>
    (\<forall>X. gunzip_all cs = Some X \<longrightarrow> outfacts X outp cap t)\<rbrace>"
proof -
  define S1 where "S1 = s\<lparr>inbuf_'' := ib, window_'' := wd, huft_pool_'' := hpl, hdr_'' := hb, src_'' := inp,
    src_len_'' := n, src_pos_'' := 0, src_eof_'' := 0, dst_'' := outp, dst_cap_'' := cap, gz_dst_len_'' := 0,
    gz_dst_overflow_'' := 0, exit_code_'' := 0, outcnt_'' := 0, insize_'' := 0, inptr_'' := 0, bytes_in_'' := 0, bytes_out_'' := 0\<rparr>"
  have rd1: "rd_ok cs 0 S1"
    using src bufs unfolding S1_def
    by (simp add: rd_ok_def src_ok_def inb_ok_def inb_hist_def eof_ok_def bytes_at_def valid_buf_def not_in_buf_swap)
  have hd1: "hdr_ok cs S1"
    using hdr unfolding S1_def by (simp add: hdr_ok_def)
  have us1: "ust cs [] S1"
    unfolding ust_def
  proof (intro conjI)
    show "mem_ok S1"
      using bufs disj src(2) by (simp add: mem_ok_def valid_buf_def S1_def)
    show "pool_valid S1"
      using pool by (simp add: pool_valid_def S1_def)
    show "ctabs_ok S1"
      using ct ctabs_ok_cong[of S1 s] by (simp add: S1_def)
    show "hdr_ok cs S1"
      by (rule hd1)
    show "\<forall>j<13. \<not> in_buf (dst_'' S1) (unat (dst_cap_'' S1)) (hdr_'' S1 +\<^sub>p int j)"
      using hdr by (simp add: S1_def)
  qed (simp_all add: S1_def dst_hold_def)
  have dS: "dst_'' S1 = outp" "dst_cap_'' S1 = cap"
    by (simp_all add: S1_def)
  have nh: "gz_header cs 0 = None" if "gz_headerP cs = None"
  proof (rule ccontr)
    assume "gz_header cs 0 \<noteq> None"
    then obtain x where "gz_header cs 0 = Some x"
      by blast
    then show False
      using gz_header_P[of cs 0 x] that by auto
  qed
  show ?thesis
    unfolding unzip'_def ubody_def[symmetric]
    apply runs_to_vcg
    subgoal by (rule wv)
    apply (fold ib_def wd_def hpl_def hb_def)
    apply (fold S1_def)
    apply (rule runs_to_weaken[OF get_methodT[OF rd1 hd1, where first = 1]])
    subgoal premises p for r t
    proof (cases "gz_headerP cs")
      case None
      have r: "r = Result (- 1)"
        using p None by simp
      have "gunzip_all cs = None"
        using nh[OF None] by (simp add: gunzip_all_from gunzip_from_no_header)
      then show ?thesis
        unfolding r
        apply (simp only: case_exception_or_result_Result)
        apply (rule runs_to_condition)
        subgoal by (runs_to_vcg; (simp_all)?)
        apply (rule runs_to_condition)
        subgoal by (runs_to_vcg; (simp_all)?)
        apply (simp)?
        done
    next
      case (Some h)
      have r: "r = Result 8" and hs: "hst cs 0 S1 h t"
        using p Some by simp_all
      have rd: "rd_ok cs h t" and f: "hd_frame S1 t"
        using hs by (simp_all add: hst_def)
      show ?thesis
      proof (cases "src_eof_'' t = 0")
        case False
        have "length cs < h"
          using rd False by (auto simp: rd_ok_def inb_ok_def eof_ok_def)
        have "gz_header cs 0 = None"
        proof (rule ccontr)
          assume "gz_header cs 0 \<noteq> None"
          then obtain x where gx: "gz_header cs 0 = Some x"
            by blast
          then obtain h2 where "gz_headerP (drop 0 cs) = Some h2" "x = 0 + h2"
            using gz_header_P by blast
          then have "x = h"
            using Some by simp
          then show False
            using gz_header_bounds(2)[OF gx] \<open>length cs < h\<close> by simp
        qed
        then have "gunzip_all cs = None"
          by (simp add: gunzip_all_from gunzip_from_no_header)
        then show ?thesis
          unfolding r
          apply (simp only: case_exception_or_result_Result)
          apply (rule runs_to_condition)
          subgoal by (runs_to_vcg; (simp_all)?)
          using False by simp
      next
        case True
        have hl: "h \<le> length cs"
          using rd True by (auto simp: rd_ok_def inb_ok_def eof_ok_def not_less)
        have gh: "gz_header cs 0 = Some h"
          using gz_headerP_real[of 0 cs h] Some hl by simp
        have "gz_header cs 0 = Some h \<and> rd_ok cs h t \<and> ust cs [] t \<and> length ([] :: byte list) \<le> 258 * (8 * 0) \<and>
            gfr S1 t \<and> gunzip_all cs = map_option ((@) []) (gunzip_from cs 0)"
          using gh rd ust_hd_frame[OF us1 f] hd_frame_gfr[OF f] by (simp add: gunzip_all_from option.map_ident)
        then have J: "jinv cs S1 t"
          unfolding jinv_def by blast
        define LI where "LI = (\<lambda>(r :: ((int + unit) option, unit) exception_or_result) t'.
          (\<forall>v. r = Result v \<longrightarrow> jinv cs S1 t') \<and>
          (\<forall>res. r = Exn (Inl res) \<longrightarrow> res \<noteq> 0 \<and> gunzip_all cs = None) \<and>
          (\<forall>u. r = Exn (Inr u) \<longrightarrow> (\<exists>X. gunzip_all cs = Some X \<and> outfacts X outp cap t')))"
        show ?thesis
          unfolding r
          apply (simp only: case_exception_or_result_Result)
          apply (rule runs_to_condition)
          subgoal using True by simp
          apply (rule runs_to_condition)
          subgoal by simp
          apply (simp only: runs_to_finally_iff)
          apply (rule runs_to_bind_exception)
          apply (rule runs_to_try)
          apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v :: unit, t' :: lifted_globals). Suc (length cs) - rd_pos t')"])
          subgoal by simp
          subgoal using J by (simp add: LI_def)
          subgoal by simp
          subgoal premises q for a t'
          proof (cases a)
            case (Inl res)
            then show ?thesis
              using q unfolding LI_def by simp
          next
            case (Inr u)
            then obtain X where X: "gunzip_all cs = Some X" "outfacts X outp cap t'"
              using q unfolding LI_def by auto
            then show ?thesis
              using Inr by (simp; runs_to_vcg; simp)
          qed
          subgoal premises q for a t'
          proof -
            have jt: "jinv cs S1 t'"
              using q unfolding LI_def by simp
            obtain hp where hp: "rd_pos t' = hp" "hp \<le> length cs"
              using jinv_pos[OF jt] by blast
            show ?thesis
              apply (rule runs_to_weaken[OF ubody_correct[OF jt]])
              subgoal using bn by (simp add: out_lim_def)
              subgoal using bs by (simp add: out_lim_def)
              using hp dS by (auto simp: upost_def LI_def)
          qed
          done
      qed
    qed
    done
qed

text \<open>Valid input: \<open>unzip\<close> decompresses all members into the buffer, as far as they fit.\<close>

corollary unzip'_correct:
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
        \<not> in_buf inp (length cs) (hb +\<^sub>p int j) \<and> \<not> in_buf outp (unat cap) (hb +\<^sub>p int j)"
    and pool: "\<forall>x < 0x40000. IS_VALID(huft_C) s (hpl +\<^sub>p int x)"
    and sp: "gunzip_all cs = Some out" and sz: "length out \<le> 2 ^ 62"
    and ct: "ctabs_ok s"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
     (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j))\<rbrace>"
  apply (rule runs_to_weaken[OF unzip'_gen[OF wv src[unfolded ib_def] bufs[unfolded ib_def wd_def]
      disj[unfolded ib_def wd_def] hdr[unfolded ib_def hb_def] pool[unfolded hpl_def] _ _ ct]])
  using sp sz by (auto simp: outfacts_def)

text \<open>Any input: \<open>unzip\<close> returns 0 exactly for the files that the specification accepts.\<close>

theorem unzip'_iff:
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
        \<not> in_buf inp (length cs) (hb +\<^sub>p int j) \<and> \<not> in_buf outp (unat cap) (hb +\<^sub>p int j)"
    and pool: "\<forall>x < 0x40000. IS_VALID(huft_C) s (hpl +\<^sub>p int x)"
    and sz: "258 * (8 * length cs + 2 ^ 20) \<le> 2 ^ 62"
    and ct: "ctabs_ok s"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<longleftrightarrow> gunzip_all cs \<noteq> None) \<and>
    (\<forall>out. gunzip_all cs = Some out \<longrightarrow> unat (gz_dst_len_'' t) = min (length out) (unat cap) \<and>
       (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length out) \<and>
       (\<forall>j < min (length out) (unat cap). heap_w8 t (outp +\<^sub>p int j) = out ! j))\<rbrace>"
proof -
  have bs: "length X \<le> 2 ^ 62" if "gunzip_all cs = Some X" for X
    using gunzip_all_length[OF that] sz by simp
  show ?thesis
    apply (rule runs_to_weaken[OF unzip'_gen[OF wv src[unfolded ib_def] bufs[unfolded ib_def wd_def]
        disj[unfolded ib_def wd_def] hdr[unfolded ib_def hb_def] pool[unfolded hpl_def] _ bs ct]])
    subgoal using sz by simp
    by (auto simp: outfacts_def)
qed

end

end
