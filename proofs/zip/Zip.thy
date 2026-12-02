theory Zip
  imports Zip_Deflate_Lazy
begin

context gzip_core_global_addresses
begin

section \<open>\<open>gzip_deflate\<close>: all compression levels\<close>

theorem gzip_deflate'_correct:
  fixes s :: lifted_globals and pl :: int
  assumes m: "mem_inv inp s" and sp0: "src_pos_'' s = 0" and b: "blk_st s" and ct: "cur_toks s = []"
    and o: "out_inv [] s" and pl: "1 \<le> pl" "pl \<le> 9"
  shows "gzip_deflate' pl \<bullet> s \<lbrace>\<lambda>r t. (\<exists>x. r = Result x) \<and> df_res inp t \<and> dstc t = dstc s\<rbrace>"
proof -
  have ll: "unat (last_lit_'' s) = 0"
    using ct by (simp add: length_cur_toks[symmetric])
  show ?thesis
    unfolding gzip_deflate'_split
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF lm_init'_correct[OF m sp0 b ct o pl]])
    subgoal premises q for r4 t4
    proof -
      obtain off I where d4: "dfi0 inp off [] I t4" and ih4: "ih t4"
        and lc4: "262 \<le> unat (lookahead_'' t4) \<or> eofile_'' t4 \<noteq> 0" and ll4: "last_lit_'' t4 = last_lit_'' s"
        and do4: "dstc t4 = dstc s" and r4: "r4 = Result ()"
        using q by blast
      have ll4': "unat (last_lit_'' t4) < 32767" using ll4 ll by simp
      show ?thesis
        unfolding r4
        apply simp
        apply runs_to_vcg
        subgoal
          by (rule runs_to_weaken[OF deflate_fast'_correct[OF d4 ih4 lc4 ll4']]) (use do4 in auto)
        subgoal
          by (rule runs_to_weaken[OF deflate_lazy_correct[OF d4 ih4 lc4 ll4']]) (use do4 in auto)
        done
    qed
    done
qed

section \<open>The compressor \<open>zip\<close>\<close>

text \<open>Memory layout required by \<open>gz_deflate\<close>: the work area buffers, the input and the output are valid
  and pairwise disjoint.\<close>

definition zip_mem :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> gz_work_C ptr \<Rightarrow> bool" where
  "zip_mem s p inp out cap work \<longleftrightarrow> (let W = heap_gz_work_C s work; ib = inbuf_C W; ob = outbuf_C W; db = d_buf_C W;
      wd = window_C W; pr = prev_C W in IS_VALID(gz_work_C) s work \<and>
     (\<forall>j < 65536. IS_VALID(8 word) s (wd +\<^sub>p int j)) \<and> (\<forall>j < 65536. IS_VALID(16 word) s (pr +\<^sub>p int j)) \<and>
     (\<forall>j < 65536. \<not> in_buf p (length inp) (wd +\<^sub>p int j)) \<and>
     (\<forall>j < 65536. \<not> in_buf ob 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf out (unat cap) (wd +\<^sub>p int j) \<and>
        \<not> in_buf ib 32768 (wd +\<^sub>p int j)) \<and>
     (\<forall>k < length inp. \<not> in_buf ob 32768 (p +\<^sub>p int k) \<and> \<not> in_buf out (unat cap) (p +\<^sub>p int k) \<and>
        \<not> in_buf ib 32768 (p +\<^sub>p int k)) \<and>
     (\<forall>j < 65536. \<forall>k < 32768. pr +\<^sub>p int j \<noteq> db +\<^sub>p int k) \<and>
     valid_buf s ob 32768 \<and> valid_buf s out (unat cap) \<and> (\<forall>j < 32768. \<not> in_buf out (unat cap) (ob +\<^sub>p int j)) \<and>
     (\<forall>k < 32768. IS_VALID(8 word) s (ib +\<^sub>p int k) \<and> \<not> in_buf ob 32768 (ib +\<^sub>p int k) \<and>
        \<not> in_buf out (unat cap) (ib +\<^sub>p int k)) \<and>
     (\<forall>k < 32768. IS_VALID(16 word) s (db +\<^sub>p int k)))"

theorem zip'_correct:
  fixes s :: lifted_globals and p out :: "8 word ptr" and n cap :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and mem: "zip_mem s p inp out cap work" and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9"
  shows "zip' p n out cap work \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>cs. inflate cs = Some inp \<and>
    (gz_dst_overflow_'' t = 0 \<longleftrightarrow> length cs \<le> unat cap) \<and>
    (gz_dst_overflow_'' t = 0 \<longrightarrow> map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0..<unat (gz_dst_len_'' t)] = cs))\<rbrace>"
proof -
  have wv: "IS_VALID(gz_work_C) s work"
    using mem unfolding zip_mem_def Let_def by simp
  define W where "W = heap_gz_work_C s work"
  define s1 where "s1 = s\<lparr>inbuf_'' := inbuf_C W, outbuf_'' := outbuf_C W, d_buf_'' := d_buf_C W, window_'' := window_C W,
    prev_'' := prev_C W, src_'' := p, src_len_'' := n, src_pos_'' := 0, dst_'' := out, dst_cap_'' := cap, gz_dst_len_'' := 0,
    gz_dst_overflow_'' := 0, outcnt_'' := 0, bi_buf_'' := 0, bi_valid_'' := 0\<rparr>"
  have m1: "mem_inv inp s1"
    using mem src sz unfolding zip_mem_def Let_def W_def[symmetric] mem_inv_def omem_ok_def buf_mem_def s1_def bytes_at_def
      valid_buf_def
    by simp
  have et1: "etabs_ok s1"
    by (rule etabs_ok_cong[THEN iffD2, OF _ _ et]) (simp_all add: s1_def)
  have ds1: "descs_ok s1"
    using ds unfolding descs_ok_def s1_def by simp
  have cr1: "ct_ready s1"
  proof -
    have "tables_ok s1 = tables_ok s" "static_ok s1 = static_ok s" "blk_init s1 = blk_init s"
        "trees_'' s1 = trees_'' s"
      by (simp_all add: tables_ok_def static_ok_def blk_init_def s1_def)
    then show ?thesis
      using cr unfolding ct_ready_def by simp
  qed
  show ?thesis
    unfolding zip'_def bi_init'_def
    apply runs_to_vcg
    subgoal by (rule wv)
    apply (fold W_def)
    apply (fold s1_def)
    apply (rule runs_to_weaken[OF ct_init'_correct[OF et1 ds1 cr1]])
    subgoal premises pc for r t3
    proof -
      have r: "r = Result ()" and ce: "ct_erase t3 = ct_erase s1" and tb: "tables_ok t3" "static_ok t3" "descs_ok t3"
        and bi: "blk_init t3" and cl: "compressed_len_'' t3 = 0"
        using pc by simp_all
      let ?f = "\<lambda>y. (window_'' y, prev_'' y, src_'' y, src_len_'' y, src_pos_'' y, inbuf_'' y, d_buf_'' y, outbuf_'' y,
        dst_'' y, dst_cap_'' y, outcnt_'' y, gz_dst_len_'' y, gz_dst_overflow_'' y, bi_buf_'' y, bi_valid_'' y,
        heap_w8 y, heap_w16 y, level_'' y, dst_cap_'' y)"
      have "?f (ct_erase t3) = ?f (ct_erase s1)" using ce by simp
      then have q: "?f t3 = ?f s1" by (simp add: ct_erase_def)
      have v: "(\<lambda>p. IS_VALID(8 word) (ct_erase t3) p) = (\<lambda>p. IS_VALID(8 word) (ct_erase s1) p)"
        "(\<lambda>p. IS_VALID(16 word) (ct_erase t3) p) = (\<lambda>p. IS_VALID(16 word) (ct_erase s1) p)"
        using ce by simp_all
      then have vv: "\<And>p. IS_VALID(8 word) t3 p = IS_VALID(8 word) s1 p" "\<And>p. IS_VALID(16 word) t3 p = IS_VALID(16 word) s1 p"
        by (simp_all add: ct_erase_def fun_eq_iff)
      have m3: "mem_inv inp t3"
        using m1 q vv unfolding mem_inv_def omem_ok_def buf_mem_def bytes_at_def valid_buf_def by simp
      have sp0: "src_pos_'' t3 = 0" using q unfolding s1_def by simp
      have et3: "etabs_ok t3"
      proof (rule etabs_ok_cong[THEN iffD2, OF _ _ et1])
        show "heap_w32 t3 = heap_w32 s1"
          using arg_cong[OF ce, of heap_w32] by (simp add: ct_erase_def)
        show "IS_VALID(32 word) t3 = IS_VALID(32 word) s1"
          using arg_cong[OF ce, of "\<lambda>y. IS_VALID(32 word) y"] by (simp add: ct_erase_def)
      qed
      have do3: "dstc t3 = (out, cap)" using q unfolding s1_def by simp
      have lv3: "1 \<le> sint (level_'' t3)" "sint (level_'' t3) \<le> 9" using q lv unfolding s1_def by simp_all
      have bs: "blk_st t3 \<and> cur_toks t3 = []"
        by (rule blk_st_init[OF bi tb]) (use m3 et3 in \<open>simp_all add: mem_inv_def\<close>)
      have oi: "out_inv [] t3"
      proof -
        have z: "outcnt_'' t3 = 0" "gz_dst_len_'' t3 = 0" "gz_dst_overflow_'' t3 = 0" "bi_buf_'' t3 = 0" "bi_valid_'' t3 = 0"
          using q unfolding s1_def by simp_all
        have "ob_ok [] t3" unfolding ob_ok_def obr_def using z by simp
        moreover have "pend t3 = []" unfolding pend_def using z by simp
        ultimately have "bw_ok [] t3" unfolding bw_ok_def using z
          by (intro conjI exI[of _ "[]"]) (simp_all add: bytes_bits_def)
        then show ?thesis unfolding out_inv_def using cl by simp
      qed
      have ll: "unat (last_lit_'' t3) = 0" using bi unfolding blk_init_def by simp
      show ?thesis
        unfolding r
        apply simp
        apply (rule runs_to_bind)
        apply (simp add: runs_to_gets_iff)
        apply (rule runs_to_bind)
        apply (rule runs_to_weaken[OF gzip_deflate'_correct[OF m3 sp0 conjunct1[OF bs] conjunct2[OF bs] oi lv3]])
            subgoal premises pd for r5 t5
            proof -
              obtain x where r5: "r5 = Result x" using pd by blast
              have do5: "dstc t5 = (out, cap)" using pd do3 by simp
              obtain bl pad where bl: "bl \<noteq> []" "\<forall>b \<in> set bl. blk_ok b" "lz_decode (concat (map blk_toks bl)) [] = Some inp"
                and bw: "bw_ok (blocks_bits 0 bl @ pad) t5" and bv: "bi_valid_'' t5 = 0" and om: "omem_ok t5"
                using pd unfolding df_res_def by blast
              obtain ob where ob: "ob_ok ob t5" and B: "blocks_bits 0 bl @ pad = bytes_bits ob @ pend t5"
                using bw unfolding bw_ok_def by blast
              have "pend t5 = []" unfolding pend_def using bv by simp
              then have bb: "bytes_bits ob = blocks_bits 0 bl @ pad" using B by simp
              have inf: "inflate ob = Some inp" by (rule inflate_enc[OF bl(1,2) bb bl(3)])
              have obr: "obr ob t5" using ob unfolding ob_ok_def by blast
              show ?thesis
                unfolding r5
                apply simp
                apply (rule runs_to_bind)
                apply (rule runs_to_weaken[OF flush_outbuf'_correct[OF obr om]])
                subgoal premises pf for r6 t6
                proof -
                  have r6: "r6 = Result ()" and ob6: "ob_ok ob t6" and z6: "outcnt_'' t6 = 0" using pf by simp_all
                  have "dstc (oerase t6) = dstc (oerase t5)" using pf unfolding oframe_def by simp
                  then have do6: "dst_'' t6 = out" "dst_cap_'' t6 = cap" using do5 unfolding oerase_def by simp_all
                  have o6: "gz_dst_overflow_'' t6 = 0 \<longrightarrow> unat (gz_dst_len_'' t6) = length ob \<and>
                      (\<forall>j < length ob. heap_w8 t6 (dst_'' t6 +\<^sub>p int j) = ob ! j)"
                    "gz_dst_overflow_'' t6 \<noteq> 0 \<longrightarrow> unat (dst_cap_'' t6) < length ob"
                    "unat (gz_dst_len_'' t6) \<le> unat (dst_cap_'' t6)"
                    using ob6 z6 unfolding ob_ok_def obr_def by simp_all
                  have M: "map (\<lambda>j. heap_w8 t6 (out +\<^sub>p int j)) [0..<unat (gz_dst_len_'' t6)] = ob"
                    if "gz_dst_overflow_'' t6 = 0"
                    using o6(1) do6 that by (intro nth_equalityI) simp_all
                  have F: "gz_dst_overflow_'' t6 = 0 \<longleftrightarrow> length ob \<le> unat cap"
                    using o6 do6 by (cases "gz_dst_overflow_'' t6 = 0") auto
                  show ?thesis
                    unfolding r6 using inf F M by (simp add: runs_to_iff) blast
                qed
                done
            qed
            done
    qed
    done
qed

end

end
