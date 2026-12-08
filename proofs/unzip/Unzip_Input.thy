theory Unzip_Input
  imports Unzip_Bits
begin

section \<open>Reading the compressed input\<close>

definition bytes_at :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> bool" where
  "bytes_at s p xs \<longleftrightarrow>
     (\<forall>j<length xs. IS_VALID(8 word) s (p +\<^sub>p int j) \<and> heap_w8 s (p +\<^sub>p int j) = xs ! j)"

definition valid_buf :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> nat \<Rightarrow> bool" where
  "valid_buf s p n \<longleftrightarrow> (\<forall>j<n. IS_VALID(8 word) s (p +\<^sub>p int j))"

definition in_buf :: "8 word ptr \<Rightarrow> nat \<Rightarrow> 8 word ptr \<Rightarrow> bool" where
  "in_buf p n q \<longleftrightarrow> (\<exists>j<n. q = p +\<^sub>p int j)"

text \<open>The \<open>q\<close>-th byte of the compressed data padded with zeros.\<close>

definition pbyte8 :: "byte list \<Rightarrow> nat \<Rightarrow> byte" where
  "pbyte8 cs q = (if q < length cs then cs ! q else 0)"

text \<open>The input \<open>src[0..src_len)\<close> holds \<open>cs\<close>; \<open>inbuf[0..INBUFSIZ)\<close> is valid and disjoint from it.\<close>

text \<open>
  \<open>fill_end\<close>: if \<open>fill_inbuf\<close> filled \<open>inbuf\<close> with fewer than \<open>INBUFSIZ\<close> bytes, it read the
  input up to its end; an empty \<open>inbuf\<close> means that nothing has been read yet (\<open>input_eof\<close>
  relies on both).
\<close>

definition fill_end :: "lifted_globals \<Rightarrow> bool" where
  "fill_end s \<longleftrightarrow> (insize_'' s = 0 \<longrightarrow> src_pos_'' s = 0) \<and>
     (0 < unat (insize_'' s) \<and> unat (insize_'' s) < 32768 \<longrightarrow> src_pos_'' s = src_len_'' s)"

declare fill_end_def [simp]

definition src_ok :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "src_ok cs s \<longleftrightarrow> bytes_at s (src_'' s) cs \<and> unat (src_len_'' s) = length cs \<and>
     valid_buf s (inbuf_'' s) 32768 \<and>
     (\<forall>k<length cs. \<not> in_buf (inbuf_'' s) 32768 (src_'' s +\<^sub>p int k)) \<and> fill_end s"

lemma ptr_add_inj8:
  fixes p :: "8 word ptr"
  assumes "p +\<^sub>p int i = p +\<^sub>p int j" "i < 2 ^ LENGTH(addr_bitsize)" "j < 2 ^ LENGTH(addr_bitsize)"
  shows "i = j"
  using assms by (simp add: ptr_add_def word_of_nat_eq_iff take_bit_nat_eq_self)

text \<open>Invariant of the copy loop of \<open>fill_inbuf\<close>, started in state \<open>s0\<close>.\<close>

definition fill_inv :: "byte list \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "fill_inv cs s0 t \<longleftrightarrow> (\<exists>h n. t = s0\<lparr>heap_w8 := h, insize_'' := n, src_pos_'' := src_pos_'' s0 + UCAST(32 \<rightarrow> addr_bitsize) n\<rparr> \<and>
     unat n \<le> 32768 \<and> unat (src_pos_'' s0) + unat n \<le> length cs \<and>
     (\<forall>j<unat n. h (inbuf_'' s0 +\<^sub>p int j) = cs ! (unat (src_pos_'' s0) + j)) \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s0) 32768 p \<longrightarrow> h p = heap_w8 s0 p))"

text \<open>
  The state after \<open>fill_inbuf\<close> when it returns the \<open>q\<close>-th byte. Reading past the end of the
  input sets \<open>src_eof\<close> (T6).
\<close>

definition eof_upd :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> 32 signed word" where
  "eof_upd cs q s = (if length cs \<le> q then 1 else src_eof_'' s)"

definition filled :: "byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "filled cs q s t \<longleftrightarrow> (\<exists>h n sp.
     t = s\<lparr>heap_w8 := h, insize_'' := n, inptr_'' := 1, src_pos_'' := sp, src_eof_'' := eof_upd cs q s\<rparr> \<and>
     1 \<le> unat n \<and> unat n \<le> 32768 \<and>
     (\<forall>j<unat n. h (inbuf_'' s +\<^sub>p int j) = pbyte8 cs (q + j)) \<and>
     unat sp = min (length cs) (q + unat n) \<and> (length cs < q + unat n \<longrightarrow> unat n = 1) \<and>
     (unat n < 32768 \<longrightarrow> unat sp = length cs) \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p))"

context gzip_all_global_addresses
begin

text \<open>\<open>fill_inbuf(1)\<close> at the end of the input returns \<open>EOF\<close> with an empty buffer.\<close>

definition eof_none :: "lifted_globals \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "eof_none s t \<longleftrightarrow> (\<exists>h. t = s\<lparr>heap_w8 := h, insize_'' := 0\<rparr> \<and>
     (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p))"

text \<open>
  \<open>fill_inbuf\<close> in general: when it reads past the end of the input, it first calls
  \<open>flush_window\<close> (T6), whose effect \<open>FL\<close> describes.
\<close>

lemma fill_inbuf'_flush:
  assumes ok: "src_ok cs s" and pos: "unat (src_pos_'' s) = min (length cs) q"
    and FL: "\<And>h. (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p) \<Longrightarrow> length cs \<le> q \<Longrightarrow>
      e = 0 \<Longrightarrow> flush_window' \<bullet> (s\<lparr>heap_w8 := h, insize_'' := 0\<rparr>) \<lbrace>\<lambda>r u. r = Result () \<and> inbuf_'' u = inbuf_'' s \<and>
        IS_VALID(8 word) u (inbuf_'' s) \<and> Q h u\<rbrace>"
  shows "fill_inbuf' e \<bullet> s
    \<lbrace>\<lambda>r t. if e \<noteq> 0 \<and> length cs \<le> q then r = Result (-1) \<and> eof_none s t
           else r = Result (uint (pbyte8 cs q)) \<and>
             (if q < length cs then filled cs q s t
              else \<exists>h u. (\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p) \<and> Q h u \<and>
                t = u\<lparr>src_eof_'' := 1, heap_w8 := (heap_w8 u)(inbuf_'' s := 0), insize_'' := 1, inptr_'' := 1\<rparr>)\<rbrace>"
  unfolding fill_inbuf'_def
  apply runs_to_vcg
  apply (rule runs_to_whileLoop_res'[where I = "\<lambda>_ t. fill_inv cs (s\<lparr>insize_'' := 0\<rparr>) t"
        and R = "measure (\<lambda>((), t). 32768 - unat (insize_'' t))"])
  subgoal by simp
  subgoal
    using ok pos by (auto simp: fill_inv_def intro!: exI[of _ "heap_w8 s"] exI[of _ 0])
  subgoal for r t
  proof -
    assume ex: "\<not> (insize_'' t < 0x8000 \<and> src_pos_'' t < src_len_'' t)"
      and "fill_inv cs (s\<lparr>insize_'' := 0\<rparr>) t"
    then obtain h n where t: "t = s\<lparr>heap_w8 := h, insize_'' := n, src_pos_'' := src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n\<rparr>"
      and n: "unat n \<le> 32768" "unat (src_pos_'' s) + unat n \<le> length cs"
      and hv: "\<forall>j<unat n. h (inbuf_'' s +\<^sub>p int j) = cs ! (unat (src_pos_'' s) + j)"
      and fr: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p"
      by (auto simp: fill_inv_def)
    have len: "length cs < 2 ^ LENGTH(addr_bitsize)"
      using ok unat_lt2p[of "src_len_'' s"] by (simp add: src_ok_def)
    have slen: "unat (src_len_'' s) = length cs"
      using ok by (simp add: src_ok_def)
    have "\<forall>j<32768. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int j)"
      using ok by (simp add: src_ok_def valid_buf_def)
    then have "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int 0)"
      by (rule allE[of _ 0]) simp
    then have vin0: "IS_VALID(8 word) s (inbuf_'' s)"
      by simp
    have inb0: "in_buf (inbuf_'' s) 32768 (inbuf_'' s)"
      unfolding in_buf_def by (rule exI[of _ 0]) simp
    have sp: "unat (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n) = unat (src_pos_'' s) + unat n"
      using n len by (subst unat_add_lem[THEN iffD1]) simp_all
    show ?thesis
    proof (cases "n = 0")
      case True
      have "\<not> unat (src_pos_'' s) < length cs"
        using ex t True slen by (simp add: word_less_nat_alt)
      then have q: "length cs \<le> q" "unat (src_pos_'' s) = length cs"
        using pos n by auto
      show ?thesis
      proof (cases "e = 0")
        case e: False
        have en: "eof_none s (s\<lparr>heap_w8 := h, insize_'' := 0\<rparr>)"
          unfolding eof_none_def using fr by blast
        show ?thesis
          unfolding t using True q e en
          apply simp
          apply runs_to_vcg
          done
      next
        case e: True
      have t0: "t = s\<lparr>heap_w8 := h, insize_'' := 0\<rparr>"
        using t True by simp
      show ?thesis
        unfolding t0 using q e
        apply simp
        apply runs_to_vcg
        apply (rule runs_to_weaken[OF FL[OF fr q(1) e]])
        apply clarsimp
        subgoal for u
          apply runs_to_vcg
             apply simp
            apply simp
           apply (simp add: pbyte8_def)
          apply (rule exI[of _ h], rule conjI, rule fr, rule exI[of _ u])
          apply simp
          done
        done
      qed
    next
      case False
      have n0: "0 < unat n"
        using False by (simp add: unat_gt_0)
      have q: "q = unat (src_pos_'' s)" "unat (src_pos_'' s) < length cs"
        using pos n n0 by auto
      have h0: "h (inbuf_'' s) = pbyte8 cs q"
        using hv[rule_format, of 0] n0 q by (simp add: pbyte8_def)
      have fl: "filled cs q s (s\<lparr>heap_w8 := h, insize_'' := n,
                             src_pos_'' := src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n, inptr_'' := 1\<rparr>)"
        unfolding filled_def
        apply (rule exI[of _ h], rule exI[of _ n],
               rule exI[of _ "src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n"])
        apply (intro conjI)
        subgoal using q by (cases s) (simp add: eof_upd_def)
        subgoal using n0 by simp
        subgoal using n by simp
        subgoal using hv q n by (simp add: pbyte8_def)
        subgoal using sp q n by simp
        subgoal using q n by simp
        subgoal
        proof
          assume "unat n < 32768"
          then have "\<not> unat (src_pos_'' s) + unat n < length cs"
            using ex t slen sp by (simp add: word_less_nat_alt)
          then show "unat (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n) = length cs"
            using sp n by simp
        qed
        subgoal using fr by blast
        done
      show ?thesis
        unfolding t using False vin0 h0 fl q
        apply simp
        apply runs_to_vcg
         apply simp_all
        done
    qed
  qed
  subgoal for r t
  proof -
    assume c: "insize_'' t < 0x8000 \<and> src_pos_'' t < src_len_'' t"
      and "fill_inv cs (s\<lparr>insize_'' := 0\<rparr>) t"
    then obtain h n where t: "t = s\<lparr>heap_w8 := h, insize_'' := n, src_pos_'' := src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n\<rparr>"
      and n: "unat n \<le> 32768" "unat (src_pos_'' s) + unat n \<le> length cs"
      and hv: "\<forall>j<unat n. h (inbuf_'' s +\<^sub>p int j) = cs ! (unat (src_pos_'' s) + j)"
      and fr: "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p"
      by (auto simp: fill_inv_def)
    have len: "length cs < 2 ^ LENGTH(addr_bitsize)"
      using ok unat_lt2p[of "src_len_'' s"] by (simp add: src_ok_def)
    have n32: "unat n < 32768"
      using c t by (simp add: word_less_nat_alt)
    have sp: "unat (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n) = unat (src_pos_'' s) + unat n"
      using n len by (subst unat_add_lem[THEN iffD1]) simp_all
    have splt: "unat (src_pos_'' s) + unat n < length cs"
      using c t ok sp by (simp add: src_ok_def word_less_nat_alt)
    have "unat (n + 1) = unat n + unat (1 :: 32 word)"
      using n32 by (intro unat_add_lem[THEN iffD1]) simp
    then have n1: "unat (n + 1) = unat n + 1"
      by simp
    have u1: "UCAST(32 \<rightarrow> addr_bitsize) (n + 1) = UCAST(32 \<rightarrow> addr_bitsize) n + 1"
      using n32 by (intro ucast_ulg_Suc) simp
    have sp1: "unat (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) (n + 1)) = unat (src_pos_'' s) + unat n + 1"
      using splt len n1 by (subst unat_add_lem[THEN iffD1]) simp_all
    have "\<forall>j<32768. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int j)"
      using ok by (simp add: src_ok_def valid_buf_def)
    then have vin: "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int (unat n))"
      using n32 by blast
    have src_k: "IS_VALID(8 word) s (src_'' s +\<^sub>p int k) \<and> heap_w8 s (src_'' s +\<^sub>p int k) = cs ! k"
      if "k < length cs" for k
      using ok that by (simp add: src_ok_def bytes_at_def)
    have nin: "\<not> in_buf (inbuf_'' s) 32768 (src_'' s +\<^sub>p int k)" if "k < length cs" for k
      using ok that by (simp add: src_ok_def)
    define p0 where "p0 = unat (src_pos_'' s) + unat n"
    have up: "uint (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n) = int p0"
      using arg_cong[OF sp, of int] by (simp add: p0_def)
    have hsrc: "h (src_'' s +\<^sub>p int p0) = cs ! p0"
      using fr nin[of p0] src_k[of p0] splt by (simp add: p0_def)
    have hsrc': "h (src_'' s +\<^sub>p uint (src_pos_'' s + UCAST(32 \<rightarrow> addr_bitsize) n)) = cs ! p0"
      using hsrc up by simp
    have ninj: "inbuf_'' s +\<^sub>p int j \<noteq> inbuf_'' s +\<^sub>p uint n" if "j < unat n" for j
    proof
      assume "inbuf_'' s +\<^sub>p int j = inbuf_'' s +\<^sub>p uint n"
      then have "inbuf_'' s +\<^sub>p int j = inbuf_'' s +\<^sub>p int (unat n)"
        by simp
      then have "j = unat n"
        using that n32 by (intro ptr_add_inj8) simp_all
      with that show False by simp
    qed
    show ?thesis
      unfolding t
      apply runs_to_vcg
      subgoal using vin by simp
      subgoal
      proof -
        have "p0 < length cs" using splt by (simp add: p0_def)
        then show ?thesis using src_k[of p0] up by simp
      qed
      subgoal
        unfolding fill_inv_def
        apply (rule exI[of _ "h(inbuf_'' s +\<^sub>p int (unat n) := cs ! p0)"])
        apply (rule exI[of _ "n + 1"])
        using n32 n1 u1 sp sp1 splt hv fr hsrc' ninj
        apply (auto simp: p0_def nth_append less_Suc_eq in_buf_def add.assoc comp_def)
        done
      subgoal using n1 n32 by simp
      done
  qed
  done

text \<open>With an empty window, the flush does nothing.\<close>

lemma fill_inbuf'_gen:
  assumes ok: "src_ok cs s" and pos: "unat (src_pos_'' s) = min (length cs) q"
    and oc: "outcnt_'' s = 0 \<or> q < length cs \<or> e \<noteq> 0"
  shows "fill_inbuf' e \<bullet> s
    \<lbrace>\<lambda>r t. if e \<noteq> 0 \<and> length cs \<le> q then r = Result (-1) \<and> eof_none s t
           else r = Result (uint (pbyte8 cs q)) \<and> filled cs q s t\<rbrace>"
proof (cases "outcnt_'' s = 0")
  case True
  have vin0: "IS_VALID(8 word) s (inbuf_'' s)"
  proof -
    have "\<forall>j<32768. IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int j)"
      using ok by (simp add: src_ok_def valid_buf_def)
    then have "IS_VALID(8 word) s (inbuf_'' s +\<^sub>p int 0)"
      by (rule allE[of _ 0]) simp
    then show ?thesis by simp
  qed
  have inb0: "in_buf (inbuf_'' s) 32768 (inbuf_'' s)"
    unfolding in_buf_def by (rule exI[of _ 0]) simp
  have FL: "flush_window' \<bullet> (s\<lparr>heap_w8 := h, insize_'' := 0\<rparr>) \<lbrace>\<lambda>r u. r = Result () \<and> inbuf_'' u = inbuf_'' s \<and>
        IS_VALID(8 word) u (inbuf_'' s) \<and> u = s\<lparr>heap_w8 := h, insize_'' := 0\<rparr>\<rbrace>"
    if "\<forall>p. \<not> in_buf (inbuf_'' s) 32768 p \<longrightarrow> h p = heap_w8 s p" "length cs \<le> q" "e = 0" for h
    unfolding flush_window'_def using True vin0 by runs_to_vcg
  show ?thesis
    apply (rule runs_to_weaken[OF fill_inbuf'_flush[OF ok pos FL, where e = e]])
      apply assumption+
    apply (simp split: if_split_asm)
    apply (elim exE conjE)
    subgoal for t h
      unfolding filled_def
      apply (rule exI[of _ "h(inbuf_'' s := 0)"], rule exI[of _ 1], rule exI[of _ "src_pos_'' s"])
      using pos inb0 by (auto simp: eof_upd_def pbyte8_def)
    done
next
  case False
  then have q: "q < length cs \<or> e \<noteq> 0"
    using oc by simp
  show ?thesis
    apply (rule runs_to_weaken[OF fill_inbuf'_flush[OF ok pos, where Q = "\<lambda>_ _. True" and e = e]])
    subgoal using q by (cases "e = 0") simp_all
    using q by (auto split: if_split_asm)
qed

lemma fill_inbuf'_correct:
  assumes ok: "src_ok cs s" and pos: "unat (src_pos_'' s) = min (length cs) q"
    and oc: "outcnt_'' s = 0 \<or> q < length cs"
  shows "fill_inbuf' 0 \<bullet> s
    \<lbrace>\<lambda>r t. r = Result (uint (pbyte8 cs q)) \<and> filled cs q s t\<rbrace>"
  by (rule runs_to_weaken[OF fill_inbuf'_gen[where e = 0, OF ok pos]]) (use oc in simp_all)

end

end
