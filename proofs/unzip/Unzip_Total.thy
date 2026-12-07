theory Unzip_Total
  imports Unzip_Total_Header
begin

section \<open>\<open>unzip\<close> on any input\<close>

context gzip_all_global_addresses
begin

theorem unzip'_total:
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
    and cap: "258 * (8 * length cs + 2 ^ 20) \<le> unat cap" "unat cap \<le> 2 ^ 62"
    and ct: "ctabs_ok s"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<longrightarrow> (\<exists>out m. gunzip_gz cs = Some (out, m) \<and>
     unat (gz_dst_len_'' t) = length out \<and> (\<forall>j < length out. heap_w8 t (outp +\<^sub>p int j) = out ! j) \<and>
     gz_dst_overflow_'' t = 0)\<rbrace>"
proof -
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
    apply (rule runs_to_weaken[OF get_methodT[OF rd1 hd1]])
    subgoal premises p for x r t
    proof -
      from res_unit_ex[of r] obtain v where rv: "r = Result v" ..
      have rdt0: "\<exists>q. rd_ok cs q t \<and> hd_frame S1 t \<and> hdr_ok cs t" if "v \<noteq> - 1"
        using p rv that by auto
      show ?thesis
        unfolding rv
        apply (simp only: case_exception_or_result_Result)
        subgoal
        proof (cases "src_eof_'' t \<noteq> 0 \<or> v = - 1")
          case True
          show ?thesis
            apply (rule runs_to_condition)
            subgoal by runs_to_vcg
            apply (rule runs_to_condition)
            subgoal by runs_to_vcg
            using True by simp
        next
          case False
          have e0: "src_eof_'' t = 0" and vm: "v \<noteq> - 1"
            using False by simp_all
          obtain h where v8: "v = 8" and gh: "gz_headerP cs = Some h" and rdt: "rd_ok cs h t"
            and frt: "hd_frame S1 t"
            using p rv vm by auto
          have hl: "h \<le> length cs"
            using rdt e0 by (simp add: rd_ok_def inb_ok_def eof_ok_def not_less)
          have ghz: "gz_header_gz cs = Some h"
            by (rule gz_headerP_real[OF gh hl])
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
          have e0T: "src_eof_'' T = 0"
            using e0 by (simp add: T_def)
          have RL: "8 * length cs + 2 ^ 20 \<le> 8 * length cs + 2 ^ 20"
            by simp
          have budT: "258 * (8 * length cs + 2 ^ 20 - 8 * h) \<le> unat (dst_cap_'' T)"
            using tf cap(1) by (simp add: T_def)
          show ?thesis
            apply (rule runs_to_condition)
            subgoal using e0 by simp
            apply (rule runs_to_condition)
            subgoal using v8 by simp
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF updcrc_null])
            apply clarsimp
            apply (fold T_def)
            apply runs_to_vcg
            apply (rule runs_to_weaken[OF gzip_inflate_total[OF init e0T pvT ctT RL budT]])
            subgoal premises w for ri ta
            proof -
              from res_unit_ex[of ri] obtain rs where rr: "ri = Result rs" ..
              show ?thesis
                unfolding rr
                apply (simp only: case_exception_or_result_Result)
                subgoal
                proof (cases "src_eof_'' ta \<noteq> 0 \<or> rs \<noteq> 0")
                  case True
                  show ?thesis
                    apply (rule runs_to_condition)
                    subgoal by runs_to_vcg
                    apply (rule runs_to_condition)
                    subgoal by runs_to_vcg
                    using True by simp
                next
                  case False
                  have eA: "src_eof_'' ta = 0" and rs0: "rs = 0"
                    using False by simp_all
                  obtain ts iE out where ibk: "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)"
                    and lz: "lz_decode ts [] = Some out"
                    and bu: "length out + 258 * (8 * length cs + 2 ^ 20 - iE) \<le> unat (dst_cap_'' T)"
                    and lta: "unat (gz_dst_len_'' ta) = length out"
                    and hta: "\<forall>j < length out. heap_w8 ta (dst_'' T +\<^sub>p int j) = out ! j"
                    and ova: "gz_dst_overflow_'' ta = 0" and rdq: "rd_ok cs ((iE + 7) div 8) ta"
                    and bta: "sint (bytes_out_'' ta) = int (length out)" and cra: "crc_of (crc_'' ta) out"
                    and mta: "mem_ok ta" and dta: "dst_'' ta = dst_'' T" and cta: "dst_cap_'' ta = dst_cap_'' T"
                    using w rr eA rs0 by auto
                  define q where "q = (iE + 7) div 8"
                  have rdq': "rd_ok cs q ta"
                    using rdq by (simp add: q_def)
                  have roomo: "length out \<le> unat cap"
                    using bu tf by (simp add: T_def)
                  have crc: "crc_'' ta = ulg_of_u32 (crc32 out)"
                    using crc_of_crc32[OF cra] .
                  have din: "\<forall>j<unat cap. \<not> in_buf (inbuf_'' ta) 32768 (outp +\<^sub>p int j)"
                    using mta dta cta tf by (simp add: mem_ok_def T_def)
                  show ?thesis
                    apply (rule runs_to_condition)
                    subgoal using eA by simp
                    apply (rule runs_to_condition)
                    subgoal using rs0 by simp
                    apply runs_to_vcg
                    subgoal using tf roomo cap bta by (simp add: LONG_MAX_def)
                    subgoal using tf roomo cap bta by (simp add: LONG_MAX_def)
                    apply (rule runs_to_weaken[OF trailer_loopT[OF rdq']])
                    apply clarsimp
                    subgoal premises z for tb buf
                    proof -
                      have pb: "\<forall>j<8. buf.[j] = pbyte8 cs (q + j)" and fz: "dec_frame ta tb"
                        and rdb: "rd_ok cs (q + 8) tb"
                        using z by simp_all
                      show ?thesis
                      proof (cases "src_eof_'' tb = 0")
                        case False
                        show ?thesis
                          apply (intro conjI impI)
                           apply (rule runs_to_condition)
                            apply runs_to_vcg
                           using False apply simp
                          apply (rule runs_to_condition)
                           apply runs_to_vcg
                          using False by simp
                      next
                        case True
                        have ql: "q + 8 \<le> length cs"
                          using rdb True by (simp add: rd_ok_def inb_ok_def eof_ok_def not_less)
                        have b: "\<forall>j<8. buf.[j] = cs ! (q + j)"
                          using pb ql by (simp add: pbyte8_def)
                        have bk: "buf.[0] = pbyte8 cs q" "buf.[Suc 0] = pbyte8 cs (Suc q)" "buf.[2] = pbyte8 cs (Suc (Suc q))"
                          "buf.[3] = pbyte8 cs (q + 3)" "buf.[4] = pbyte8 cs (q + 4)" "buf.[5] = pbyte8 cs (q + 5)"
                          "buf.[6] = pbyte8 cs (q + 6)" "buf.[7] = pbyte8 cs (q + 7)"
                          using pb[rule_format, of 0] pb[rule_format, of 1] pb[rule_format, of 2] pb[rule_format, of 3]
                            pb[rule_format, of 4] pb[rule_format, of 5] pb[rule_format, of 6] pb[rule_format, of 7]
                          by simp_all
                        note TC = trailer_conv[OF b ql, unfolded bk]
                        have er: "dec_erase tb = dec_erase ta"
                          using fz by (simp add: dec_frame_def)
                        have gl: "gz_dst_len_'' tb = gz_dst_len_'' ta" "gz_dst_overflow_'' tb = gz_dst_overflow_'' ta"
                          using arg_cong[OF er, of gz_dst_len_''] arg_cong[OF er, of gz_dst_overflow_'']
                          by (simp_all add: dec_erase_def)
                        have ho: "heap_w8 tb (outp +\<^sub>p int j) = out ! j" if "j < length out" for j
                        proof -
                          have "\<not> in_buf (inbuf_'' ta) 32768 (outp +\<^sub>p int j)"
                            using din that roomo by simp
                          then show ?thesis
                            using fz hta that dta tf by (simp add: dec_frame_def T_def)
                        qed
                        have u: "unat (pbyte8 cs k) < 8388608" for k
                          using unat_lt2p[of "pbyte8 cs k"] by simp
                        have fin: "\<exists>out'. (\<exists>m. gunzip_gz cs = Some (out', m)) \<and> unat (gz_dst_len_'' tb) = length out' \<and>
                            (\<forall>j<length out'. heap_w8 tb (outp +\<^sub>p int j) = out' ! j) \<and> gz_dst_overflow_'' tb = 0"
                          if c1: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs q) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc q)) << 8)) ||
                              (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc (Suc q))) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 3)) << 8)) << 16) =
                              ulg_of_u32 (crc32 out)"
                            and c2: "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 4)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 5)) << 8)) ||
                              (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 6)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 7)) << 8)) << 16))
                              (int (length out))"
                        proof -
                          have tc: "take 4 (drop q cs) = le32 (crc32 out)" "take 4 (drop (q + 4) cs) = le32 (word_of_nat (length out))"
                            using TC[OF c1 c2] by simp_all
                          have "gunzip_gz cs = Some (out, q + 8)"
                            unfolding gunzip_gz_def using ghz ibk lz tc ql by (simp add: q_def)
                          then show ?thesis
                            using gl lta ova ho by auto
                        qed
                        show ?thesis
                          apply (intro conjI impI)
                           apply (rule runs_to_condition)
                            apply runs_to_vcg
                           using True apply simp
                           apply runs_to_vcg
                               apply (simp_all add: u)
                          apply (rule runs_to_condition)
                           apply runs_to_vcg
                          using True apply simp
                          apply runs_to_vcg
                              apply (simp_all add: u)?
                          subgoal premises g
                          proof -
                            have c1: "SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs q) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc q)) << 8)) ||
                                (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (Suc (Suc q))) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 3)) << 8)) << 16) =
                                ulg_of_u32 (crc32 out)"
                              using g crc by (simp add: getcrc'_def)
                            have c2: "len_eq (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 4)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 5)) << 8)) ||
                                (SCAST(32 signed \<rightarrow> addr_bitsize) (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 6)) || (UCAST(8 \<rightarrow> 32 signed) (pbyte8 cs (q + 7)) << 8)) << 16))
                                (int (length out))"
                              using g tf bta[symmetric] by simp
                            show ?thesis
                              by (rule fin[OF c1 c2])
                          qed
                          done
                      qed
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


subsection \<open>The output is at most 258 bytes per input bit\<close>

definition tlen :: "token \<Rightarrow> nat" where
  "tlen t = (case t of Lit _ \<Rightarrow> 1 | Copy l _ \<Rightarrow> l)"

lemma lz_copy_length: "length (lz_copy l d out) = length out + l"
  by (induction l d out rule: lz_copy.induct) simp_all

lemma lz_decode_length: "lz_decode ts out = Some out' \<Longrightarrow> length out' = length out + sum_list (map tlen ts)"
  by (induction ts out rule: lz_decode.induct) (auto simp: tlen_def lz_copy_length split: if_splits)

lemma get_bits_less: "get_bits bs i n = Some (v, j) \<Longrightarrow> v < 2 ^ n"
  unfolding get_bits_def using bits_nat_less'[of "take n (drop i bs)"] by (auto split: if_splits)

lemma len_cap: "k < 29 \<Longrightarrow> len_base ! k + 2 ^ (len_extra ! k) \<le> 259"
  by (simp add: len_base_def len_extra_def less_Suc_eq numeral_eq_Suc) (elim disjE; simp)

lemma decode_sym_adv: "decode_sym ls bs i = Some (s, j) \<Longrightarrow> i < j"
  by (auto elim: decode_symE)

lemma inflate_codes_tlen:
  "inflate_codes lt dt bs j = Some (ts, i') \<Longrightarrow> sum_list (map tlen ts) \<le> 258 * (i' - j)"
proof (induction "i' - j" arbitrary: j ts rule: less_induct)
  case less
  from less.prems show ?case
  proof (cases rule: inflate_codes_SomeE)
    case (lit sy j1 ts3)
    have a: "j < j1" "j1 \<le> i'"
      using decode_sym_adv[OF lit(1)] inflate_codes_pos[OF lit(3)] by simp_all
    have "sum_list (map tlen ts3) \<le> 258 * (i' - j1)"
      using less.hyps[of j1 ts3] a lit(3) by simp
    then show ?thesis
      using a lit(4) by (simp add: tlen_def diff_mult_distrib2)
  next
    case (eob j1)
    then show ?thesis
      by simp
  next
    case (copy sy j1 e j2 d j3 e' j4 ts3)
    have k: "sy - 257 < 29"
      using copy(2,3) by simp
    have e: "e < 2 ^ (len_extra ! (sy - 257))"
      by (rule get_bits_less[OF copy(4)])
    have l258: "len_base ! (sy - 257) + e \<le> 258"
      using len_cap[OF k] e by simp
    have a: "j < j1" "j1 \<le> j2" "j2 \<le> j3" "j3 \<le> j4" "j4 \<le> i'"
      using decode_sym_adv[OF copy(1)] get_bits_pos[OF copy(4)] decode_sym_pos[OF copy(5)]
        get_bits_pos[OF copy(7)] inflate_codes_pos[OF copy(8)] by simp_all
    have "sum_list (map tlen ts3) \<le> 258 * (i' - j4)"
      using less.hyps[of j4 ts3] a copy(8) by simp
    then show ?thesis
      using a copy(9) l258 by (simp add: tlen_def diff_mult_distrib2)
  qed
qed

lemma blk_dec_tlen:
  assumes "blk_dec ty bs i = Some (ts, i')"
  shows "sum_list (map tlen ts) \<le> 258 * (i' - i)"
proof -
  consider (s) "ty = 0" "inflate_stored bs i = Some (ts, i')"
    | (f) "ty = 1" "inflate_codes fixed_lit_lens fixed_dist_lens bs i = Some (ts, i')"
    | (d) "ty = 2" "inflate_dynamic bs i = Some (ts, i')"
    using assms by (auto simp: blk_dec_def split: if_splits)
  then show ?thesis
  proof cases
    case s
    obtain n xs where q: "ts = map Lit xs" "i' = (i + 7) div 8 * 8 + 32 + 8 * n"
      "get_bytes bs ((i + 7) div 8 * 8 + 32) n = Some (xs, (i + 7) div 8 * 8 + 32 + 8 * n)"
      using inflate_stored_SomeE[OF s(2)] by metis
    have lx: "length xs = n"
      using q(3) by (auto simp: get_bytes_def split: if_splits)
    have "i \<le> (i + 7) div 8 * 8"
      by presburger
    then show ?thesis
      using q lx by (simp add: tlen_def comp_def sum_list_triv)
  next
    case f
    then show ?thesis
      using inflate_codes_tlen by blast
  next
    case d
    show ?thesis
      using d(2)
    proof (cases rule: inflate_dynamic_SomeE)
      case (1 hl i1 hd i2 hc i3 cl i4 lens i5)
      have "i \<le> i5"
        using inflate_dynamic_pos get_bits_pos[OF 1(1)] get_bits_pos[OF 1(2)] get_bits_pos[OF 1(3)]
          get_bits_list_nth[OF 1(6)] read_lens_pos[OF 1(8)] by simp
      moreover have "sum_list (map tlen ts) \<le> 258 * (i' - i5)"
        using inflate_codes_tlen 1(11) by blast
      ultimately show ?thesis
        by (meson diff_le_mono2 le_trans mult_le_mono2)
    qed
  qed
qed

lemma inflate_blocks_tlen:
  "inflate_blocks bs i = Some (ts, iE) \<Longrightarrow> sum_list (map tlen ts) \<le> 258 * (iE - i)"
proof (induction "iE - i" arbitrary: i ts rule: less_induct)
  case less
  obtain fin i1 ty i2 ts1 i3 where g: "get_bits bs i 1 = Some (fin, i1)" "get_bits bs i1 2 = Some (ty, i2)"
    "blk_dec ty bs i2 = Some (ts1, i3)"
    and r: "(fin = 1 \<and> ts = ts1 \<and> iE = i3) \<or> (fin \<noteq> 1 \<and> (\<exists>ts2. inflate_blocks bs i3 = Some (ts2, iE) \<and> ts = ts1 @ ts2))"
    using inflate_blocks_SomeE[OF less.prems] by metis
  have a: "i < i2" "i2 \<le> i3"
    using get_bits_pos[OF g(1)] get_bits_pos[OF g(2)] blk_dec_pos[OF g(3)] by simp_all
  have b1: "sum_list (map tlen ts1) \<le> 258 * (i3 - i2)"
    by (rule blk_dec_tlen[OF g(3)])
  show ?case
    using r
  proof
    assume "fin = 1 \<and> ts = ts1 \<and> iE = i3"
    then show ?thesis
      using b1 a by (simp add: diff_mult_distrib2)
  next
    assume "fin \<noteq> 1 \<and> (\<exists>ts2. inflate_blocks bs i3 = Some (ts2, iE) \<and> ts = ts1 @ ts2)"
    then obtain ts2 where ib: "inflate_blocks bs i3 = Some (ts2, iE)" and t: "ts = ts1 @ ts2"
      by blast
    have i3E: "i3 \<le> iE"
      using inflate_blocks_pos[OF ib] by simp
    have "sum_list (map tlen ts2) \<le> 258 * (iE - i3)"
      using less.hyps[of i3 ts2] ib a i3E by simp
    then show ?thesis
      using b1 t a i3E by (simp add: diff_mult_distrib2)
  qed
qed

lemma gunzip_length:
  assumes "gunzip cs = Some (out, m)"
  shows "length out \<le> 258 * (8 * length cs)"
proof -
  obtain h ts iE where ibk: "inflate_blocks (bytes_bits cs) (8 * h) = Some (ts, iE)"
    and lz: "lz_decode ts [] = Some out" and tl: "(iE + 7) div 8 + 8 \<le> length cs"
    using assms unfolding gunzip_def by (auto simp: bind_eq_Some_conv split: if_splits)
  have "length out = sum_list (map tlen ts)"
    using lz_decode_length[OF lz] by simp
  also have "\<dots> \<le> 258 * (iE - 8 * h)"
    by (rule inflate_blocks_tlen[OF ibk])
  also have "\<dots> \<le> 258 * (8 * length cs)"
    using tl by simp
  finally show ?thesis .
qed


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
        \<not> in_buf inp (length cs) (hb +\<^sub>p int j)"
    and pool: "\<forall>x < 0x4000. IS_VALID(huft_C) s (hpl +\<^sub>p int x)"
    and cap: "258 * (8 * length cs + 2 ^ 20) \<le> unat cap" "unat cap \<le> 2 ^ 62"
    and ct: "ctabs_ok s"
    and nm: "\<not> (1 < length cs \<and> cs ! 1 = 0x9E)"
  shows "unzip' inp n outp cap work \<bullet> s \<lbrace>\<lambda>r t. (r = Result 0 \<longleftrightarrow> (\<exists>out m. gunzip cs = Some (out, m))) \<and>
    (\<forall>out m. gunzip cs = Some (out, m) \<longrightarrow> unat (gz_dst_len_'' t) = length out \<and>
       (\<forall>j < length out. heap_w8 t (outp +\<^sub>p int j) = out ! j) \<and> gz_dst_overflow_'' t = 0)\<rbrace>"
proof (cases "gunzip cs")
  case None
  note T = unzip'_total[OF wv src[unfolded ib_def] bufs[unfolded ib_def wd_def] disj[unfolded ib_def wd_def]
      hdr[unfolded ib_def hb_def] pool[unfolded hpl_def] cap ct]
  show ?thesis
    apply (rule runs_to_weaken[OF T])
    using None gunzip_gz_eq[OF nm] by auto
next
  case (Some x)
  obtain out m where x: "x = (out, m)"
    by (cases x)
  have sp: "gunzip cs = Some (out, m)"
    using Some x by simp
  have room: "length out \<le> unat cap"
    using gunzip_length[OF sp] cap(1) by simp
  note C = unzip'_correct[OF wv src[unfolded ib_def] bufs[unfolded ib_def wd_def] disj[unfolded ib_def wd_def]
      hdr[unfolded ib_def hb_def] pool[unfolded hpl_def] sp room cap(2) ct]
  show ?thesis
    apply (rule runs_to_weaken[OF C])
    using sp by auto
qed


end

end
