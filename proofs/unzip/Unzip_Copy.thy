theory Unzip_Copy
  imports Unzip_Codes_Tables
begin

section \<open>Copying from the window\<close>

context gzip_all_global_addresses
begin

definition putw :: "8 word \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals" where
  "putw c s = outcnt_''_update (\<lambda>a. a + 1) (heap_w8_update (\<lambda>a. a(window_'' s +\<^sub>p uint (outcnt_'' s) := c)) s)"

lemma put_raw:
  assumes raw: "out_raw obs os s" and mem: "mem_ok s" and W: "unat (outcnt_'' s) < 32768"
    and room: "length obs + length os < unat (dst_cap_'' s)"
  shows "out_raw obs (os @ [c]) (putw c s)" "unat (outcnt_'' (putw c s)) = unat (outcnt_'' s) + 1"
    "mem_ok (putw c s)" "out_frame s (putw c s)" "fresh_'' (putw c s) = fresh_'' s"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (outcnt_'' s))"
proof -
  let ?W = "unat (outcnt_'' s)"
  let ?s1 = "putw c s"
  have Wl: "?W \<le> length os" and h: "out_hist os s"
    using raw by (simp_all add: out_raw_def Let_def)
  have ovf: "gz_dst_overflow_'' s = 0"
    and dl: "unat (gz_dst_len_'' s) = length obs + (length os - ?W)"
    and dv: "\<forall>j<length obs + (length os - ?W). heap_w8 s (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
    and bo: "sint (bytes_out_'' s) = int (length obs + (length os - ?W))" and cr: "crc_of (crc_'' s) (take (length os - ?W) os)"
    if E: "src_eof_'' s = 0"
    using raw E by (simp_all add: out_raw_def Let_def)
  have vw: "valid_buf s (window_'' s) 32768"
    using mem by (simp add: mem_ok_def)
  have "IS_VALID(8 word) s (window_'' s +\<^sub>p int ?W)"
    using valid_bufD[OF vw W] .
  then show "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (outcnt_'' s))"
    by simp
  show w1: "unat (outcnt_'' ?s1) = ?W + 1"
  proof -
    have "unat (outcnt_'' s + 1) = ?W + unat (1 :: 32 word)"
      using W by (intro unat_add_lem[THEN iffD1]) simp
    then show ?thesis by (simp add: putw_def)
  qed
  have h1: "out_hist (os @ [c]) ?s1"
    unfolding putw_def by (rule out_hist_put[OF h W Wl vw])
  have wd: "\<forall>j<unat (dst_cap_'' s). dst_'' s +\<^sub>p int j \<noteq> window_'' s +\<^sub>p uint (outcnt_'' s)"
  proof (intro allI impI notI)
    fix j assume j: "j < unat (dst_cap_'' s)" and e: "dst_'' s +\<^sub>p int j = window_'' s +\<^sub>p uint (outcnt_'' s)"
    have "\<forall>j<32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)"
      using mem by (simp add: mem_ok_def)
    then have "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int ?W)"
      using W by blast
    moreover have "in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int ?W)"
      unfolding in_buf_def using e j by (intro exI[of _ j]) simp
    ultimately show False
      by blast
  qed
  have dv1: "\<forall>j<length obs + (length os - ?W). heap_w8 ?s1 (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
    if E: "src_eof_'' s = 0"
  proof (intro allI impI)
    fix j assume j: "j < length obs + (length os - ?W)"
    then have "j < unat (dst_cap_'' s)"
      using room by simp
    then have "dst_'' s +\<^sub>p int j \<noteq> window_'' s +\<^sub>p uint (outcnt_'' s)"
      using wd by blast
    then show "heap_w8 ?s1 (dst_'' s +\<^sub>p int j) = (obs @ os) ! j"
      using dv[OF E] j by (simp add: putw_def)
  qed
  have sel1: "gz_dst_overflow_'' ?s1 = gz_dst_overflow_'' s" "dst_'' ?s1 = dst_'' s"
    "dst_cap_'' ?s1 = dst_cap_'' s" "gz_dst_len_'' ?s1 = gz_dst_len_'' s" "window_'' ?s1 = window_'' s"
    "fresh_'' ?s1 = fresh_'' s" "src_eof_'' ?s1 = src_eof_'' s"
    by (simp_all add: putw_def)
  then show "fresh_'' ?s1 = fresh_'' s"
    by simp
  show "out_raw obs (os @ [c]) ?s1"
    unfolding out_raw_def Let_def
    apply (simp add: w1 h1 sel1)
    apply (intro conjI allI impI)
    subgoal using W by simp
    subgoal using Wl by simp
    subgoal using room by simp
    subgoal using ovf by simp
    subgoal using dl by simp
    subgoal for j
    proof -
      assume E: "src_eof_'' s = 0" and j: "j < length obs + (length os - unat (outcnt_'' s))"
      then have jl: "j < length (obs @ os)" by simp
      have "(obs @ os @ [c]) ! j = (obs @ os) ! j"
        using nth_append[of "obs @ os" "[c]" j] jl by simp
      then show ?thesis using dv1[OF E] j by simp
    qed
    subgoal using bo by (simp add: putw_def)
    subgoal using cr by (simp add: putw_def)
    done
  have er1: "out_erase ?s1 = out_erase s"
    by (simp add: putw_def out_erase_def)
  have hp1: "\<forall>p. \<not> in_buf (window_'' s) 32768 p \<longrightarrow> heap_w8 ?s1 p = heap_w8 s p"
  proof (intro allI impI)
    fix p assume "\<not> in_buf (window_'' s) 32768 p"
    moreover have "in_buf (window_'' s) 32768 (window_'' s +\<^sub>p uint (outcnt_'' s))"
      using in_bufI[OF W, of "window_'' s"] by simp
    ultimately have "p \<noteq> window_'' s +\<^sub>p uint (outcnt_'' s)"
      by blast
    then show "heap_w8 ?s1 p = heap_w8 s p"
      by (simp add: putw_def)
  qed
  show "mem_ok ?s1"
    using mem by (simp add: putw_def mem_ok_def valid_buf_def)
  show "out_frame s ?s1"
    unfolding out_frame_def using er1 hp1 by blast
qed

text \<open>The byte at distance \<open>dist\<close> back in the output.\<close>

lemma hist_lookup:
  assumes h: "out_hist os s" and dist: "1 \<le> dist" "dist \<le> 32768" "dist \<le> length os"
    and W: "unat (outcnt_'' s) < 32768"
    and dw: "unat dw = (unat (outcnt_'' s) + 32768 - dist) mod 32768"
  shows "heap_w8 s (window_'' s +\<^sub>p uint dw) = os ! (length os - dist)"
proof -
  let ?W = "unat (outcnt_'' s)"
  have k: "dist - 1 < min 32768 (length os)"
    using dist by linarith
  have A: "heap_w8 s (window_'' s +\<^sub>p int ((?W + 32767 - (dist - 1)) mod 32768)) =
      os ! (length os - Suc (dist - 1))"
    using h k unfolding out_hist_def by blast
  have B: "?W + 32767 - (dist - 1) = ?W + 32768 - dist"
    using dist by linarith
  have C: "int ((?W + 32768 - dist) mod 32768) = uint dw"
    by (metis dw uint_nat)
  have D: "Suc (dist - 1) = dist"
    using dist by linarith
  show ?thesis
    using A unfolding B C D .
qed

lemma flush_full:
  assumes raw: "out_raw obs os s" and mem: "mem_ok s" and full: "unat (outcnt_'' s) = 32768"
  shows "flush_window' \<bullet> (s\<lparr>fresh_'' := 0\<rparr>)
    \<lbrace>\<lambda>r t. r = Result () \<and> out_ok obs os t \<and> out_frame s t \<and> mem_ok t \<and> outcnt_'' t = 0 \<and> fresh_'' t = 0\<rbrace>"
proof -
  define s2 where "s2 = s\<lparr>fresh_'' := 0\<rparr>"
  have raw2: "out_raw obs os s2"
    using raw by (simp add: s2_def out_raw_def out_hist_def Let_def)
  have mem2: "mem_ok s2"
    using mem by (simp add: s2_def mem_ok_def valid_buf_def)
  have h: "out_hist os s" and cap: "length obs + length os \<le> unat (dst_cap_'' s)"
    and Wl: "unat (outcnt_'' s) \<le> length os"
    using raw by (simp_all add: out_raw_def Let_def)
  have ovf: "src_eof_'' s = 0 \<Longrightarrow> gz_dst_overflow_'' s = 0"
    using raw by (simp add: out_raw_def Let_def)
  show ?thesis
    apply (fold s2_def)
    apply (rule runs_to_weaken[OF flush_window'_correct[OF raw2 mem2]])
    apply (elim conjE)
    subgoal premises p for r t
    proof -
      have t0: "outcnt_'' t = 0" and er: "out_erase t = out_erase s2"
        and ft: "fresh_'' t = fresh_'' s2"
        and ht: "\<forall>p. \<not> in_buf (dst_'' s2) (unat (dst_cap_'' s2)) p \<longrightarrow> heap_w8 t p = heap_w8 s2 p"
        and et: "src_eof_'' t = src_eof_'' s2"
        using p by simp_all
      have dlt: "unat (gz_dst_len_'' t) = length obs + length os"
        and dvt: "\<forall>j<length obs + length os. heap_w8 t (dst_'' s2 +\<^sub>p int j) = (obs @ os) ! j"
        and bot: "sint (bytes_out_'' t) = int (length obs + length os)" and crt: "crc_of (crc_'' t) os"
        if E: "src_eof_'' t = 0"
        using p E et by (simp_all add: s2_def)
      note sel = out_erase_sel[OF er]
      have sel2: "window_'' s2 = window_'' s" "dst_'' s2 = dst_'' s" "dst_cap_'' s2 = dst_cap_'' s"
        "gz_dst_overflow_'' s2 = gz_dst_overflow_'' s" "heap_w8 s2 = heap_w8 s" "fresh_'' s2 = 0"
        by (simp_all add: s2_def)
      have hist: "out_hist os t"
        unfolding out_hist_def
      proof (intro allI impI)
        fix k assume k: "k < min 32768 (length os)"
        have nd: "\<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int ((32767 - k) mod 32768))"
        proof -
          have "\<forall>j<32768. \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) (window_'' s +\<^sub>p int j)"
            using mem by (simp add: mem_ok_def)
          moreover have "(32767 - k) mod 32768 < 32768"
            by simp
          ultimately show ?thesis by blast
        qed
        have "heap_w8 s (window_'' s +\<^sub>p int ((unat (outcnt_'' s) + 32767 - k) mod 32768)) =
              os ! (length os - Suc k)"
          using h k by (simp add: out_hist_def)
        moreover have "(unat (outcnt_'' s) + 32767 - k) mod 32768 = (32767 - k) mod 32768"
        proof -
          have "k < 32768" using k by simp
          then have "unat (outcnt_'' s) + 32767 - k = (32767 - k) + 32768"
            using full by simp
          then show ?thesis by simp
        qed
        ultimately show "heap_w8 t (window_'' t +\<^sub>p int ((unat (outcnt_'' t) + 32767 - k) mod 32768)) =
              os ! (length os - Suc k)"
          using t0 sel sel2 ht nd by simp
      qed
      have ok: "out_ok obs os t"
        unfolding out_ok_def out_raw_def Let_def
        using t0 sel sel2 ovf cap hist dlt dvt ft full Wl bot crt et by (simp add: s2_def)
      have fr: "out_frame s t"
        unfolding out_frame_def
      proof (intro conjI allI impI)
        show "out_erase t = out_erase s"
          using er by (simp add: s2_def out_erase_def)
        fix q assume "\<not> in_buf (window_'' s) 32768 q \<and> \<not> in_buf (dst_'' s) (unat (dst_cap_'' s)) q"
        then show "heap_w8 t q = heap_w8 s q"
          using ht sel2 by simp
      qed
      show ?thesis
        using p ok fr mem_ok_out_frame[OF mem fr] t0 ft sel2 by simp
    qed
    done
qed

text \<open>The state of the output while copying: \<open>os\<close> is the output, \<open>dw\<close> points \<open>dist\<close> bytes back.\<close>

definition cp_ok :: "byte list \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "cp_ok obs os dist dw s \<longleftrightarrow> out_raw obs os s \<and> mem_ok s \<and> unat (outcnt_'' s) < 32768 \<and> unat dw < 32768 \<and>
     1 \<le> dist \<and> dist \<le> 32768 \<and> dist \<le> length os \<and>
     unat dw = (unat (outcnt_'' s) + 32768 - dist) mod 32768"

lemma out_frame_trans: "out_frame s t \<Longrightarrow> out_frame t u \<Longrightarrow> out_frame s u"
proof -
  assume st: "out_frame s t" and tu: "out_frame t u"
  have e: "out_erase t = out_erase s"
    using st unfolding out_frame_def by blast
  note a = out_erase_sel[OF e]
  show ?thesis
    using st tu unfolding out_frame_def a(1,2,3) by simp
qed

lemma valid_buf_outcnt [simp]: "valid_buf (s\<lparr>outcnt_'' := w\<rparr>) p n = valid_buf s p n"
  by (simp add: valid_buf_def)

lemma res_exc_triv: "(\<forall>ea. Result x = Exception ea \<longrightarrow> ea \<noteq> default \<longrightarrow> P ea) = True"
  by simp

lemma mem_ok_outcnt [simp]: "mem_ok (s\<lparr>outcnt_'' := w\<rparr>) = mem_ok s"
  unfolding mem_ok_def valid_buf_def by simp

lemma out_erase_outcnt [simp]: "out_erase (s\<lparr>outcnt_'' := w\<rparr>) = out_erase s"
  by (simp add: out_erase_def)

lemma out_frame_outcnt [simp]:
  "out_frame (s\<lparr>outcnt_'' := a\<rparr>) t = out_frame s t" "out_frame s (t\<lparr>outcnt_'' := b\<rparr>) = out_frame s t"
  by (simp_all add: out_frame_def)

lemma mod_add_small:
  fixes a k m :: nat
  assumes "a mod m + k < m"
  shows "(a + k) mod m = a mod m + k"
proof -
  have "(a + k) mod m = (a mod m + k) mod m"
    by (simp add: mod_add_left_eq)
  then show ?thesis
    using assms by simp
qed

lemma lz_copy_1: "lz_copy 1 d out = out @ [out ! (length out - d)]"
  by simp

lemma lz_copy_plus1: "lz_copy n d (lz_copy 1 d out) = lz_copy (Suc n) d out"
  by simp

lemma lz_copy_add: "lz_copy a d (lz_copy b d out) = lz_copy (b + a) d out"
proof (induction b arbitrary: out)
  case (Suc b)
  show ?case
    using Suc.IH[of "out @ [out ! (length out - d)]"] by simp
qed simp

text \<open>One byte of the copy loop, with the window position in the local \<open>w\<close>.\<close>

definition cstep :: "32 word \<times> 32 word \<times> 32 word \<Rightarrow> (32 word \<times> 32 word \<times> 32 word, lifted_globals) res_monad" where
  "cstep = (\<lambda>(d, e, w). do {
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint w));
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint d));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(window_'' s +\<^sub>p uint w := a (window_'' s +\<^sub>p uint d))) s);
     return (d + 1, e - 1, w + 1)
   })"

lemma cstep_correct:
  assumes cp: "cp_ok obs os dist d (t\<lparr>outcnt_'' := w\<rparr>)" and room: "length obs + length os < unat (dst_cap_'' t)"
  shows "cstep (d, e, w) \<bullet> t \<lbrace>\<lambda>r t'. r = Result (d + 1, e - 1, w + 1) \<and>
    t'\<lparr>outcnt_'' := w + 1\<rparr> = putw (os ! (length os - dist)) (t\<lparr>outcnt_'' := w\<rparr>) \<and> fresh_'' t' = fresh_'' t\<rbrace>"
proof -
  define V where "V = t\<lparr>outcnt_'' := w\<rparr>"
  have raw: "out_raw obs os V" and mem: "mem_ok V" and W: "unat (outcnt_'' V) < 32768" and dl: "unat d < 32768"
    and dist: "1 \<le> dist" "dist \<le> 32768" "dist \<le> length os"
    and dw: "unat d = (unat (outcnt_'' V) + 32768 - dist) mod 32768"
    using cp by (simp_all add: cp_ok_def V_def)
  have h: "out_hist os V"
    using raw by (simp add: out_raw_def)
  have vw: "valid_buf t (window_'' t) 32768"
    using mem by (simp add: mem_ok_def V_def)
  have rmV: "length obs + length os < unat (dst_cap_'' V)"
    using room by (simp add: V_def)
  have v1: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint w)"
    using put_raw(6)[OF raw mem W rmV] by (simp add: V_def)
  have v2: "IS_VALID(8 word) t (window_'' t +\<^sub>p uint d)"
  proof -
    have u: "uint d = int (unat d)"
      by (rule uint_nat)
    show ?thesis
      unfolding u by (rule valid_bufD[OF vw dl])
  qed
  have c: "heap_w8 t (window_'' t +\<^sub>p uint d) = os ! (length os - dist)"
    using hist_lookup[OF h dist W dw] by (simp add: V_def)
  show ?thesis
    unfolding cstep_def prod.case
    apply runs_to_vcg
    using v1 v2 c by (simp_all add: putw_def)
qed

lemma cloopl:
  assumes raw: "out_raw obs os (s\<lparr>outcnt_'' := w0\<rparr>)" and mem: "mem_ok s"
    and dist: "1 \<le> dist" "dist \<le> 32768" "dist \<le> length os"
    and dw: "0 < ke \<Longrightarrow> unat dw = (unat w0 + 32768 - dist) mod 32768"
    and ke: "unat k0 = ke" and room: "length obs + length os + ke \<le> unat (dst_cap_'' s)"
    and wb: "unat w0 + ke \<le> 32768" "unat dw + ke \<le> 32768"
  shows "whileLoop (\<lambda>(d, e, w) s. e \<noteq> 0) cstep (dw, k0, w0) \<bullet> s
    \<lbrace>\<lambda>r t. (\<exists>d w. r = Result (d, 0, w) \<and> unat d = unat dw + ke \<and> unat w = unat w0 + ke \<and>
      out_raw obs (lz_copy ke dist os) (t\<lparr>outcnt_'' := w\<rparr>)) \<and> mem_ok t \<and> out_frame s t \<and> fresh_'' t = fresh_'' s\<rbrace>"
proof -
  define I where "I = (\<lambda>(v :: 32 word \<times> 32 word \<times> 32 word) (t :: lifted_globals). case v of (d, e, w) \<Rightarrow>
    \<exists>k. k + unat e = ke \<and> unat d = unat dw + k \<and> unat w = unat w0 + k \<and>
    out_raw obs (lz_copy k dist os) (t\<lparr>outcnt_'' := w\<rparr>) \<and> mem_ok t \<and> out_frame s t \<and> fresh_'' t = fresh_'' s)"
  show ?thesis
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>(v :: 32 word \<times> 32 word \<times> 32 word, t :: lifted_globals). unat (fst (snd v)))"])
    subgoal by simp
    subgoal unfolding I_def prod.case using raw mem ke by (intro exI[of _ 0]) simp
    subgoal premises p for v t
    proof -
      obtain d e w where v: "v = (d, e, w)"
        by (cases v)
      obtain k where k: "k + unat e = ke" "unat d = unat dw + k" "unat w = unat w0 + k"
        "out_raw obs (lz_copy k dist os) (t\<lparr>outcnt_'' := w\<rparr>)" "mem_ok t" "out_frame s t" "fresh_'' t = fresh_'' s"
        using p(2) v unfolding I_def by auto
      have "e = 0"
        using p(1) v by simp
      then show ?thesis
        using k v by (intro conjI exI[of _ d] exI[of _ w]) simp_all
    qed
    subgoal premises p for v t
    proof -
      obtain d e w where v: "v = (d, e, w)"
        by (cases v)
      obtain k where k: "k + unat e = ke" "unat d = unat dw + k" "unat w = unat w0 + k"
        "out_raw obs (lz_copy k dist os) (t\<lparr>outcnt_'' := w\<rparr>)" "mem_ok t" "out_frame s t" "fresh_'' t = fresh_'' s"
        using p(2) v unfolding I_def by auto
      have e0: "e \<noteq> 0"
        using p(1) v by simp
      then have ue: "0 < unat e"
        by (simp add: unat_gt_0)
      let ?cur = "lz_copy k dist os"
      let ?c = "?cur ! (length ?cur - dist)"
      define V where "V = t\<lparr>outcnt_'' := w\<rparr>"
      have ert: "out_erase t = out_erase s"
        using k(6) by (simp add: out_frame_def)
      have cap: "dst_cap_'' t = dst_cap_'' s"
        using out_erase_sel(3)[OF ert] .
      have Wt: "unat w < 32768" and dt: "unat d < 32768"
        using k ue wb by simp_all
      have dmod: "unat d = (unat w + 32768 - dist) mod 32768"
      proof -
        have kp: "0 < ke"
          using k(1) ue by simp
        note dw = dw[OF kp]
        have "(unat w0 + 32768 - dist) mod 32768 + k < 32768"
          using dw dt k(2) by simp
        then have "(unat w0 + 32768 - dist + k) mod 32768 = (unat w0 + 32768 - dist) mod 32768 + k"
          by (rule mod_add_small)
        moreover have "unat w0 + 32768 - dist + k = unat w + 32768 - dist"
          using k(3) dist by simp
        ultimately show ?thesis
          using k(2) dw by simp
      qed
      have cp: "cp_ok obs ?cur dist d V"
        unfolding cp_ok_def V_def using k Wt dt dist dmod by simp
      have rm: "length obs + length ?cur < unat (dst_cap_'' t)"
        using room k ue cap by simp
      have rmV: "length obs + length ?cur < unat (dst_cap_'' V)"
        using rm by (simp add: V_def)
      have WV: "unat (outcnt_'' V) < 32768"
        using Wt by (simp add: V_def)
      have rawV: "out_raw obs ?cur V" and memV: "mem_ok V"
        using k(4,5) by (simp_all add: V_def)
      have nx: "lz_copy (Suc k) dist os = ?cur @ [?c]"
        by (rule lz_copy_Suc')
      note pr = put_raw(1-5)[OF rawV memV WV rmV, of ?c]
      have uw1: "unat (w + 1) = unat w + 1"
        using Wt by (simp add: unat_add_lem[THEN iffD1])
      have ud1: "unat (d + 1) = unat d + 1"
        using dt by (simp add: unat_add_lem[THEN iffD1])
      have ue1: "unat (e - 1) = unat e - 1"
        using e0 by (simp add: unat_minus_one)
      show ?thesis
        unfolding v
        apply (rule runs_to_weaken[OF cstep_correct[OF cp[unfolded V_def] rm]])
        subgoal premises q for r t'
        proof -
          have r: "r = Result (d + 1, e - 1, w + 1)" and eq: "t'\<lparr>outcnt_'' := w + 1\<rparr> = putw ?c V"
            and fr: "fresh_'' t' = fresh_'' t"
            using q by (simp_all add: V_def)
          have raw': "out_raw obs (lz_copy (Suc k) dist os) (t'\<lparr>outcnt_'' := w + 1\<rparr>)"
            unfolding eq nx by (rule pr(1))
          have mem': "mem_ok t'"
            using pr(3) eq mem_ok_outcnt[of "w + 1" t'] by simp
          have "out_frame (t\<lparr>outcnt_'' := w\<rparr>) (t'\<lparr>outcnt_'' := w + 1\<rparr>)"
            using pr(4) eq by (simp add: V_def)
          then have fr': "out_frame t t'"
            by simp
          have "I (d + 1, e - 1, w + 1) t'"
            unfolding I_def prod.case using k raw' mem' out_frame_trans[OF k(6) fr'] fr uw1 ud1 ue1 ue
            by (intro exI[of _ "Suc k"]) simp
          then show ?thesis
            using r ue1 ue by simp
        qed
        done
    qed
    done
qed

text \<open>One chunk of the copy: up to the end of the window or of the source.\<close>

definition CHUNK :: "32 word \<times> 32 word \<times> 32 word \<Rightarrow> (32 word \<times> 32 word \<times> 32 word, lifted_globals) res_monad" where
  "CHUNK = (\<lambda>(d, n, w). do {
     d \<leftarrow> return (d && 0x7FFF);
     e \<leftarrow> return (if n < 0x8000 - (if w < d then d else w) then n else 0x8000 - (if w < d then d else w));
     v \<leftarrow> cstep (d, e, w);
     (d, ea, w) \<leftarrow> whileLoop (\<lambda>(d, e, w) s. e \<noteq> 0) cstep v;
     w \<leftarrow> condition (\<lambda>s. w = 0x8000)
       (do {
          modify (fresh_''_update (\<lambda>old. 0));
          modify (outcnt_''_update (\<lambda>old. 0x8000));
          ret \<leftarrow> flush_window';
          return 0
        })
       (return w);
     return (d, n - e, w)
   })"

lemma chunk_correct:
  assumes ok: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s"
    and dist: "1 \<le> dist" "dist \<le> 32768" "dist \<le> length os"
    and dm: "unat d mod 32768 = (unat w + 32768 - dist) mod 32768"
    and n0: "0 < unat n" and room: "length obs + length os + unat n \<le> unat (dst_cap_'' s)"
  shows "CHUNK (d, n, w) \<bullet> s \<lbrace>\<lambda>r t. \<exists>d' e w'. r = Result (d', n - e, w') \<and> 1 \<le> unat e \<and> unat e \<le> unat n \<and>
    out_ok obs (lz_copy (unat e) dist os) (t\<lparr>outcnt_'' := w'\<rparr>) \<and> mem_ok t \<and> out_frame s t \<and>
    unat d' mod 32768 = (unat w' + 32768 - dist) mod 32768\<rbrace>"
proof -
  define V where "V = s\<lparr>outcnt_'' := w\<rparr>"
  let ?W = "unat w"
  have raw: "out_raw obs os V" and W: "?W < 32768"
    and fr1: "fresh_'' s \<noteq> 0 \<longrightarrow> length os = ?W" and fr0: "fresh_'' s = 0 \<longrightarrow> 32768 + ?W \<le> length os"
    using ok by (simp_all add: out_ok_def V_def)
  define d0 where "d0 = d && 0x7FFF"
  have m15: "(0x7FFF :: 32 word) = mask 15"
    by (simp add: mask_def)
  have ud0: "unat d0 = (?W + 32768 - dist) mod 32768"
    unfolding d0_def m15 unat_and_mask_mod using dm by simp
  have D0: "unat d0 < 32768"
    unfolding ud0 by simp
  define e1 where "e1 = (0x8000 :: 32 word) - (if w < d0 then d0 else w)"
  have ue1: "unat e1 = 32768 - max ?W (unat d0)"
  proof -
    have mx: "unat (if w < d0 then d0 else w) = max ?W (unat d0)"
      by (simp add: word_less_nat_alt max_def)
    have "unat (if w < d0 then d0 else w) \<le> unat (0x8000 :: 32 word)"
      using W D0 mx by simp
    then show ?thesis
      unfolding e1_def using mx by (simp add: unat_sub word_le_nat_alt)
  qed
  define e where "e = (if n < e1 then n else e1)"
  have ue: "unat e = min (unat n) (32768 - max ?W (unat d0))"
    unfolding e_def using ue1 by (simp add: word_less_nat_alt min_def)
  have e1b: "1 \<le> unat e" "unat e \<le> unat n" "?W + unat e \<le> 32768" "unat d0 + unat e \<le> 32768"
    using ue n0 W D0 by auto
  have c1: "cp_ok obs os dist d0 V"
    unfolding cp_ok_def using raw mem W D0 dist ud0 by (simp add: V_def)
  have rm1: "length obs + length os < unat (dst_cap_'' s)"
    using room e1b by simp
  let ?c = "os ! (length os - dist)"
  let ?os1 = "lz_copy 1 dist os"
  have rmV: "length obs + length os < unat (dst_cap_'' V)"
    using rm1 by (simp add: V_def)
  have WV: "unat (outcnt_'' V) < 32768"
    using W by (simp add: V_def)
  have memV: "mem_ok V"
    using mem by (simp add: V_def)
  note pr1 = put_raw(1-5)[OF raw memV WV rmV, of ?c]
  have uw1: "unat (w + 1) = ?W + 1"
    using W by (simp add: unat_add_lem[THEN iffD1])
  have ud1: "unat (d0 + 1) = unat d0 + 1"
    using D0 by (simp add: unat_add_lem[THEN iffD1])
  have ue1': "unat (e - 1) = unat e - 1"
    using e1b(1) by (simp add: unat_minus_one unat_gt_0[symmetric])
  have dw1: "unat (d0 + 1) = (unat (w + 1) + 32768 - dist) mod 32768" if "0 < unat e - 1"
  proof -
    have "(?W + 32768 - dist) mod 32768 + 1 < 32768"
      using ud0 e1b(4) that by simp
    then have "(?W + 32768 - dist + 1) mod 32768 = (?W + 32768 - dist) mod 32768 + 1"
      by (rule mod_add_small)
    moreover have "?W + 32768 - dist + 1 = unat (w + 1) + 32768 - dist"
      using uw1 dist by simp
    ultimately show ?thesis
      using ud1 ud0 by simp
  qed
  have m2: "(65536 - dist) mod 32768 = (32768 - dist) mod 32768"
  proof -
    have e: "65536 - dist = (32768 - dist) + 32768"
      using dist by simp
    show ?thesis
      by (subst e) (rule mod_add_self2)
  qed
  have dd: "(unat d0 + unat e) mod 32768 = (?W + unat e + 32768 - dist) mod 32768"
  proof -
    have "(unat d0 + unat e) mod 32768 = (?W + 32768 - dist + unat e) mod 32768"
      unfolding ud0 by (simp add: mod_add_left_eq)
    moreover have "?W + 32768 - dist + unat e = ?W + unat e + 32768 - dist"
      using dist by simp
    ultimately show ?thesis
      by simp
  qed
  have len2: "length (lz_copy (unat e) dist os) = length os + unat e"
    by simp
  have os2: "lz_copy (unat e - 1) dist ?os1 = lz_copy (unat e) dist os"
    using lz_copy_plus1[of "unat e - 1" dist os] e1b(1) by simp
  show ?thesis
    unfolding CHUNK_def prod.case
    apply (simp only: return_bind)
    apply (fold d0_def)
    apply (fold e1_def)
    apply (fold e_def)
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF cstep_correct[OF c1[unfolded V_def] rm1]])
    subgoal premises q for r t1
    proof -
      have r: "r = Result (d0 + 1, e - 1, w + 1)" and eq: "t1\<lparr>outcnt_'' := w + 1\<rparr> = putw ?c V"
        and f1: "fresh_'' t1 = fresh_'' s"
        using q by (simp_all add: V_def)
      have raw1: "out_raw obs ?os1 (t1\<lparr>outcnt_'' := w + 1\<rparr>)"
        using pr1(1) eq by simp
      have mem1: "mem_ok t1"
        using pr1(3) eq mem_ok_outcnt[of "w + 1" t1] by simp
      have "out_frame (s\<lparr>outcnt_'' := w\<rparr>) (t1\<lparr>outcnt_'' := w + 1\<rparr>)"
        using pr1(4) eq by (simp add: V_def)
      then have fr1': "out_frame s t1"
        by simp
      have er1: "out_erase t1 = out_erase s"
        using fr1' by (simp add: out_frame_def)
      have cap1: "dst_cap_'' t1 = dst_cap_'' s"
        by (rule out_erase_sel(3)[OF er1])
      note cl = cloopl[OF raw1 mem1 dist(1,2) _ dw1 ue1', of]
      show ?thesis
        unfolding r
        apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case)
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF cl])
        subgoal using dist by simp
        subgoal by assumption
        subgoal using room cap1 e1b by simp
        subgoal using uw1 e1b by simp
        subgoal using ud1 e1b by simp
        subgoal premises q2 for r2 t
        proof -
          obtain d2 w2 where r2: "r2 = Result (d2, 0, w2)" and ud2: "unat d2 = unat d0 + unat e"
            and uw2: "unat w2 = ?W + unat e"
            and raw2': "out_raw obs (lz_copy (unat e - 1) dist ?os1) (t\<lparr>outcnt_'' := w2\<rparr>)"
            using q2 ud1 uw1 e1b(1) by auto
          have raw2: "out_raw obs (lz_copy (unat e) dist os) (t\<lparr>outcnt_'' := w2\<rparr>)"
            using raw2' os2 by simp
          have mem2: "mem_ok t" and fr2: "out_frame s t" and f2: "fresh_'' t = fresh_'' s"
            using q2 f1 out_frame_trans[OF fr1'] by auto
          show ?thesis
            unfolding r2
            apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case)
            apply runs_to_vcg
            subgoal premises full
            proof -
              have w2: "w2 = 0x8000"
                using full .
              have fu: "unat (outcnt_'' (t\<lparr>outcnt_'' := 0x8000\<rparr>)) = 32768"
                by simp
              have raw3: "out_raw obs (lz_copy (unat e) dist os) (t\<lparr>outcnt_'' := 0x8000\<rparr>)"
                using raw2 w2 by simp
              have mem3: "mem_ok (t\<lparr>outcnt_'' := 0x8000\<rparr>)"
                using mem2 by simp
              have st: "outcnt_''_update (\<lambda>old. 0x8000) (fresh_''_update (\<lambda>old. 0) t) =
                  (t\<lparr>outcnt_'' := 0x8000\<rparr>)\<lparr>fresh_'' := 0\<rparr>"
                by simp
              show ?thesis
                unfolding st
                apply (rule runs_to_weaken[OF flush_full[OF raw3 mem3 fu]])
                subgoal premises z for r' t'
                proof -
                  have z1: "out_ok obs (lz_copy (unat e) dist os) t'" "out_frame t t'" "mem_ok t'" "outcnt_'' t' = 0"
                    using z by simp_all
                  have we: "?W + unat e = 32768"
                    using uw2 w2 by simp
                  have md: "unat d2 mod 32768 = (unat (0 :: 32 word) + 32768 - dist) mod 32768"
                  proof -
                    have "unat d2 mod 32768 = (?W + unat e + 32768 - dist) mod 32768"
                      using ud2 dd by simp
                    also have "\<dots> = (65536 - dist) mod 32768"
                      using we by simp
                    also have "\<dots> = (32768 - dist) mod 32768"
                      by (rule m2)
                    finally show ?thesis
                      by simp
                  qed
                  have ok3: "out_ok obs (lz_copy (unat e) dist os) (t'\<lparr>outcnt_'' := 0\<rparr>)"
                    using z1(1) out_ok_outcnt_same[OF z1(4)] by simp
                  show ?thesis
                    using z ok3 z1 md out_frame_trans[OF fr2 z1(2)] e1b by auto
                qed
                done
            qed
            subgoal using e1b by simp
            subgoal using e1b by simp
            subgoal premises nf
            proof -
              have lt: "unat w2 < 32768"
                using nf uw2 e1b(3) by (simp add: word_unat_eq_iff)
              show ?thesis
                unfolding out_ok_def using raw2 lt f2 uw2 fr1 fr0 len2 by auto
            qed
            subgoal by (rule mem2)
            subgoal by (rule fr2)
            subgoal using dd uw2 ud2 by simp
            done
        qed
        done
    qed
    done
qed

definition COPY :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "COPY d n w = do {
     (d, n, w) \<leftarrow> CHUNK (d, n, w);
     (d, n, w) \<leftarrow> whileLoop (\<lambda>(d, n, w) s. n \<noteq> 0) CHUNK (d, n, w);
     return w
   }"

lemma COPY_correct:
  assumes ok: "out_ok obs os (s\<lparr>outcnt_'' := w\<rparr>)" and mem: "mem_ok s"
    and dist: "1 \<le> dist" "dist \<le> 32768" "dist \<le> length os"
    and dm: "unat d mod 32768 = (unat w + 32768 - dist) mod 32768"
    and n0: "0 < unat n" and room: "length obs + length os + unat n \<le> unat (dst_cap_'' s)"
  shows "COPY d n w \<bullet> s \<lbrace>\<lambda>r t. \<exists>w'. r = Result w' \<and> out_ok obs (lz_copy (unat n) dist os) (t\<lparr>outcnt_'' := w'\<rparr>) \<and>
    mem_ok t \<and> out_frame s t\<rbrace>"
proof -
  define I where "I = (\<lambda>(v :: 32 word \<times> 32 word \<times> 32 word) (t :: lifted_globals). case v of (d', n', w') \<Rightarrow>
    \<exists>k. k + unat n' = unat n \<and> out_ok obs (lz_copy k dist os) (t\<lparr>outcnt_'' := w'\<rparr>) \<and> mem_ok t \<and> out_frame s t \<and>
    unat d' mod 32768 = (unat w' + 32768 - dist) mod 32768)"
  have step: "CHUNK (d', n', w') \<bullet> t \<lbrace>\<lambda>r u. \<exists>d'' e w''. r = Result (d'', n' - e, w'') \<and> 1 \<le> unat e \<and>
      unat e \<le> unat n' \<and> I (d'', n' - e, w'') u\<rbrace>" if it: "I (d', n', w') t" and nz: "n' \<noteq> 0" for d' n' w' t
  proof -
    obtain k where k: "k + unat n' = unat n" "out_ok obs (lz_copy k dist os) (t\<lparr>outcnt_'' := w'\<rparr>)" "mem_ok t"
      "out_frame s t" "unat d' mod 32768 = (unat w' + 32768 - dist) mod 32768"
      using it unfolding I_def by auto
    have er: "out_erase t = out_erase s"
      using k(4) by (simp add: out_frame_def)
    have cap: "dst_cap_'' t = dst_cap_'' s"
      using out_erase_sel(3)[OF er] .
    have n0': "0 < unat n'"
      using nz by (simp add: unat_gt_0)
    have dist': "dist \<le> length (lz_copy k dist os)"
      using dist by simp
    have room': "length obs + length (lz_copy k dist os) + unat n' \<le> unat (dst_cap_'' t)"
      using room k(1) cap by simp
    show ?thesis
      apply (rule runs_to_weaken[OF chunk_correct[OF k(2,3) dist(1,2) dist' k(5) n0' room']])
      subgoal premises p for r u
      proof -
        obtain d'' e w'' where q: "r = Result (d'', n' - e, w'')" "1 \<le> unat e" "unat e \<le> unat n'"
          "out_ok obs (lz_copy (unat e) dist (lz_copy k dist os)) (u\<lparr>outcnt_'' := w''\<rparr>)" "mem_ok u" "out_frame t u"
          "unat d'' mod 32768 = (unat w'' + 32768 - dist) mod 32768"
          using p by blast
        have lz: "lz_copy (unat e) dist (lz_copy k dist os) = lz_copy (k + unat e) dist os"
          by (rule lz_copy_add)
        have un: "unat (n' - e) = unat n' - unat e"
          using q(3) by (simp add: unat_sub word_le_nat_alt)
        have ka: "k + unat e + unat (n' - e) = unat n"
          using k(1) un q(3) by simp
        have "I (d'', n' - e, w'') u"
          unfolding I_def prod.case using q(4,5,7) ka lz out_frame_trans[OF k(4) q(6)]
          by (intro exI[of _ "k + unat e"]) simp
        then show ?thesis
          using q by blast
      qed
      done
  qed
  have loop: "whileLoop (\<lambda>(d, n, w) s. n \<noteq> 0) CHUNK v \<bullet> t
      \<lbrace>\<lambda>r u. \<exists>d'' w''. r = Result (d'', 0, w'') \<and> out_ok obs (lz_copy (unat n) dist os) (u\<lparr>outcnt_'' := w''\<rparr>) \<and>
        mem_ok u \<and> out_frame s u\<rbrace>"
    if "I v t" for v t
    apply (rule runs_to_whileLoop_res'[where I = I and
          R = "measure (\<lambda>(v :: 32 word \<times> 32 word \<times> 32 word, t :: lifted_globals). unat (fst (snd v)))"])
    subgoal by simp
    subgoal by (rule that)
    subgoal premises p for v' t'
    proof -
      obtain d' n' w' where v: "v' = (d', n', w')"
        by (cases v')
      have "n' = 0"
        using p(1) v by simp
      then show ?thesis
        using p(2) v unfolding I_def by auto
    qed
    subgoal premises p for v' t'
    proof -
      obtain d' n' w' where v: "v' = (d', n', w')"
        by (cases v')
      have nz: "n' \<noteq> 0" and it: "I (d', n', w') t'"
        using p v by simp_all
      show ?thesis
        unfolding v
        apply (rule runs_to_weaken[OF step[OF it nz]])
        subgoal premises q for r u
        proof -
          obtain d'' e w'' where q1: "r = Result (d'', n' - e, w'')" "1 \<le> unat e" "unat e \<le> unat n'"
            "I (d'', n' - e, w'') u"
            using q by blast
          have "unat (n' - e) < unat n'"
            using q1(2,3) by (simp add: unat_sub word_le_nat_alt)
          then show ?thesis
            using q1 by simp
        qed
        done
    qed
    done
  show ?thesis
    unfolding COPY_def
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF chunk_correct[OF ok mem dist dm n0 room]])
    subgoal premises p for r t
    proof -
      obtain d1 e w1 where q: "r = Result (d1, n - e, w1)" "1 \<le> unat e" "unat e \<le> unat n"
        "out_ok obs (lz_copy (unat e) dist os) (t\<lparr>outcnt_'' := w1\<rparr>)" "mem_ok t" "out_frame s t"
        "unat d1 mod 32768 = (unat w1 + 32768 - dist) mod 32768"
        using p by blast
      have un: "unat (n - e) = unat n - unat e"
        using q(3) by (simp add: unat_sub word_le_nat_alt)
      have it: "I (d1, n - e, w1) t"
        unfolding I_def prod.case using q un by (intro exI[of _ "unat e"]) simp
      show ?thesis
        unfolding q(1)
        apply (simp only: Result_eq_Result res_exc_triv simp_thms prod.case)
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF loop[OF it]])
        by auto
    qed
    done
qed

end

end
