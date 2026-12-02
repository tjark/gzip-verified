theory Gzip_Roundtrip
  imports Gzip.Zip Gzip.Unzip
begin

section \<open>Round trip: decompression inverts compression\<close>

context gzip_core_global_addresses
begin

text \<open>The preconditions of the decompressor \<open>unzip\<close> for compressed data \<open>cs\<close> at \<open>q\<close>.\<close>

definition unzip_pre :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> gz_work_C ptr \<Rightarrow> bool" where
  "unzip_pre s q cs n outp cap work \<longleftrightarrow> (let ib = inbuf_C (heap_gz_work_C s work); wd = window_C (heap_gz_work_C s work);
      hp = huft_pool_C (heap_gz_work_C s work) in
     IS_VALID(gz_work_C) s work \<and>
     bytes_at s q cs \<and> unat n = length cs \<and> (\<forall>k < length cs. \<not> in_buf ib 32768 (q +\<^sub>p int k)) \<and>
     valid_buf s ib 32768 \<and> valid_buf s wd 32768 \<and> valid_buf s outp (unat cap) \<and>
     (\<forall>j < 32768. \<not> in_buf ib 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf q (length cs) (wd +\<^sub>p int j) \<and>
        \<not> in_buf outp (unat cap) (wd +\<^sub>p int j)) \<and>
     (\<forall>j < unat cap. \<not> in_buf ib 32768 (outp +\<^sub>p int j) \<and> \<not> in_buf q (length cs) (outp +\<^sub>p int j)) \<and>
     (\<forall>x < 0x4000. IS_VALID(huft_C) s (hp +\<^sub>p int x)) \<and> ctabs_ok s)"

lemma unzip_inverse:
  fixes s :: lifted_globals
  assumes pre: "unzip_pre s q cs n outp cap work" and sp: "inflate cs = Some inp" and room: "length inp \<le> unat cap"
  shows "unzip' q n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = length inp \<and>
     (\<forall>j < length inp. heap_w8 t (outp +\<^sub>p int j) = inp ! j) \<and> gz_dst_overflow_'' t = 0)\<rbrace>"
  using pre unfolding unzip_pre_def Let_def
  by (intro unzip'_correct[OF _ _ _ _ _ _ _ _ _ _ sp room]) auto

text \<open>
  Main theorem. Running the compressor \<open>zip\<close> at any compression \<open>level\<close> from 1 to 9 (Gzip's global
  variable, set by \<open>set_level\<close>) on input \<open>inp\<close> returns 0 and produces a valid DEFLATE stream \<open>cs\<close> whose
  decoding (by the specification) is \<open>inp\<close>. The output buffer \<open>out\<close> overflows exactly when \<open>cs\<close> does not fit
  into its \<open>cap\<close> bytes; otherwise \<open>out\<close> holds \<open>cs\<close>. Moreover, the decompressor \<open>unzip\<close>, run on \<open>cs\<close> in any
  suitable memory layout with room for the result, reproduces \<open>inp\<close> and returns 0. (Its fixed Huffman table
  pool is never exhausted for valid streams: see \<open>tb_valid\<close>.)
\<close>

theorem zip_round_trip:
  fixes s :: lifted_globals and p out :: "8 word ptr" and n cap :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" "unat n = length inp" and sz: "length inp < 2 ^ 59" and mem: "zip_mem s p inp out cap work"
    and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9"
  shows "zip' p n out cap work \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> (\<exists>cs. inflate cs = Some inp \<and>
    (gz_dst_overflow_'' t = 0 \<longleftrightarrow> length cs \<le> unat cap) \<and>
    (gz_dst_overflow_'' t = 0 \<longrightarrow> map (\<lambda>j. heap_w8 t (out +\<^sub>p int j)) [0..<unat (gz_dst_len_'' t)] = cs) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_pre s' q cs n' outp cap' work' \<longrightarrow> length inp \<le> unat cap' \<longrightarrow>
       unzip' q n' outp cap' work' \<bullet> s' \<lbrace>\<lambda>r' t'.
         r' = Result 0 \<and> unat (gz_dst_len_'' t') = length inp \<and>
         (\<forall>j < length inp. heap_w8 t' (outp +\<^sub>p int j) = inp ! j) \<and> gz_dst_overflow_'' t' = 0\<rbrace>))\<rbrace>"
  apply (rule runs_to_weaken[OF zip'_correct[OF src sz mem et ds cr lv]])
  using unzip_inverse by blast

end

end
