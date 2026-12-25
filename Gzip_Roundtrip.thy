theory Gzip_Roundtrip
  imports Zip Unzip_Total Gzip.Gzip_Encode
begin

section \<open>Round trip: decompression inverts compression\<close>

context gzip_all_global_addresses
begin

text \<open>The preconditions of the decompressor \<open>unzip\<close> for compressed data \<open>cs\<close> at \<open>q\<close>.\<close>

definition unzip_pre :: "lifted_globals \<Rightarrow> 8 word ptr \<Rightarrow> byte list \<Rightarrow> ulg \<Rightarrow> 8 word ptr \<Rightarrow> ulg \<Rightarrow> gz_work_C ptr \<Rightarrow> bool" where
  "unzip_pre s q cs n outp cap work \<longleftrightarrow> (let ib = inbuf_C (heap_gz_work_C s work); wd = window_C (heap_gz_work_C s work);
      hp = huft_pool_C (heap_gz_work_C s work); hb = hdr_C (heap_gz_work_C s work) in
     IS_VALID(gz_work_C) s work \<and>
     bytes_at s q cs \<and> unat n = length cs \<and> (\<forall>k < length cs. \<not> in_buf ib 32768 (q +\<^sub>p int k)) \<and>
     valid_buf s ib 32768 \<and> valid_buf s wd 32768 \<and> valid_buf s outp (unat cap) \<and>
     (\<forall>j < 32768. \<not> in_buf ib 32768 (wd +\<^sub>p int j) \<and> \<not> in_buf q (length cs) (wd +\<^sub>p int j) \<and>
        \<not> in_buf outp (unat cap) (wd +\<^sub>p int j)) \<and>
     (\<forall>j < unat cap. \<not> in_buf ib 32768 (outp +\<^sub>p int j) \<and> \<not> in_buf q (length cs) (outp +\<^sub>p int j)) \<and>
     (\<forall>j < 13. IS_VALID(8 word) s (hb +\<^sub>p int j) \<and> \<not> in_buf ib 32768 (hb +\<^sub>p int j) \<and>
        \<not> in_buf q (length cs) (hb +\<^sub>p int j) \<and> \<not> in_buf outp (unat cap) (hb +\<^sub>p int j)) \<and>
     (\<forall>x < 0x40000. IS_VALID(huft_C) s (hp +\<^sub>p int x)) \<and> ctabs_ok s)"

lemma unzip_inverse:
  fixes s :: lifted_globals
  assumes pre: "unzip_pre s q cs n outp cap work" and sp: "gunzip cs = Some (inp, length cs)"
    and sz: "length inp < 2 ^ 63"
  shows "unzip' q n outp cap work \<bullet> s \<lbrace>\<lambda>r t.
    (r = Result 0 \<and> unat (gz_dst_len_'' t) = min (length inp) (unat cap) \<and>
     (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length inp) \<and>
     (\<forall>j < min (length inp) (unat cap). heap_w8 t (outp +\<^sub>p int j) = inp ! j))\<rbrace>"
  using pre unfolding unzip_pre_def Let_def
  by (intro unzip'_correct[OF _ _ _ _ _ _ _ _ _ _ _ gunzip_all_single[OF sp] sz]) auto

text \<open>The member that \<open>zip\<close> writes is the gzip member of RFC 1952 for its input.\<close>

lemma zip_member:
  assumes c: "crc_of c inp"
  shows "zip_hdr nm name stamp xfl @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) c) @ le32 (word_of_nat (length inp)) =
    gz_member (if nm = NULL then None else Some name) (UCAST(addr_bitsize \<rightarrow> 32) stamp) xfl ds (crc32 inp) (length inp)"
proof -
  have "UCAST(addr_bitsize \<rightarrow> 32) c = crc32 inp"
    using crc_of_crc32[OF c] by (simp add: ucast_up_ucast_id is_up)
  then show ?thesis
    by (simp add: zip_hdr_def gz_member_def)
qed

text \<open>
  Main theorem. Running the compressor \<open>zip\<close> at any compression \<open>level\<close> from 1 to 9 (Gzip's global
  variable, set by \<open>set_level\<close>), with or without \<open>--rsyncable\<close> (the global \<open>rsync\<close>, set by
  \<open>set_rsync\<close>; with \<open>--rsyncable\<close> the input must be shorter than \<open>2^54\<close> bytes, so that the
  compressor's bit count cannot overflow), on input \<open>inp\<close> returns 0 and produces a gzip member \<open>cs\<close> (RFC 1952)
  whose decoding by the specification \<^const>\<open>gunzip\<close> is \<open>inp\<close> and whose length is at most \<^const>\<open>zip_bound\<close>
  (without \<open>--rsyncable\<close>: 7 bytes for each input byte, plus the name and 583 bytes; see \<open>zip_bound_no_rsync\<close>). The output buffer \<open>out\<close> of
  \<open>cap\<close> bytes holds as much of \<open>cs\<close> as fits, and it overflows exactly when \<open>cs\<close> does not fit. Moreover, the
  decompressor \<open>unzip\<close>, run on \<open>cs\<close> in any suitable memory layout, returns 0 and reproduces
  \<open>inp\<close> in its output buffer as far as it fits; its overflow flag says whether all of \<open>inp\<close> fits.
\<close>

theorem zip_round_trip:
  fixes s :: lifted_globals and p out nm :: "8 word ptr" and n cap stamp :: ulg and work :: "gz_work_C ptr"
  assumes src: "bytes_at s p inp" and len: "unat n = length inp" and sz: "length inp < 2 ^ 59"
    and rsi: "rsync_'' s \<noteq> 0 \<longrightarrow> length inp < 2 ^ 54" and mem: "zip_mem s p inp nm name out cap work"
    and et: "etabs_ok s" and ds: "descs_ok s" and cr: "ct_ready s"
    and lv: "sint (level_'' s) \<in> {1..9}" and nmo: "name_ok s nm name"
  shows "zip' p n out cap work nm stamp \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and>
    (\<exists>cs. gunzip cs = Some (inp, length cs) \<and>
    length cs \<le> zip_bound (rsync_'' s) inp nm name \<and>
    unat (gz_dst_len_'' t) = min (length cs) (unat cap) \<and>
    (gz_dst_overflow_'' t \<noteq> 0 \<longleftrightarrow> unat cap < length cs) \<and>
    (\<forall>j < min (length cs) (unat cap). heap_w8 t (out +\<^sub>p int j) = cs ! j) \<and>
    (\<forall>s' q n' outp cap' work'. unzip_pre s' q cs n' outp cap' work' \<longrightarrow>
       unzip' q n' outp cap' work' \<bullet> s' \<lbrace>\<lambda>r' t'.
         r' = Result 0 \<and> unat (gz_dst_len_'' t') = min (length inp) (unat cap') \<and>
         (gz_dst_overflow_'' t' \<noteq> 0 \<longleftrightarrow> unat cap' < length inp) \<and>
         (\<forall>j < min (length inp) (unat cap'). heap_w8 t' (outp +\<^sub>p int j) = inp ! j)\<rbrace>))\<rbrace>"
proof -
  have lv': "1 \<le> sint (level_'' s)" "sint (level_'' s) \<le> 9"
    using lv by simp_all
  have nmz: "\<forall>x. (if nm = NULL then None else Some name) = Some x \<longrightarrow> 0 \<notin> set x"
    using nmo by (simp add: name_ok_def)
  show ?thesis
    apply (rule runs_to_weaken[OF zip'_correct[OF src len sz rsi mem et ds cr lv' nmo]])
    apply (clarsimp split del: if_split)
    subgoal premises q for t ds c bl pad
    proof -
      define gz where "gz = gz_member (if nm = NULL then None else Some name)
        (UCAST(addr_bitsize \<rightarrow> 32) stamp) (xfl_of (level_'' s)) ds (crc32 inp) (length inp)"
      have e: "zip_hdr nm name stamp (xfl_of (level_'' s)) @ ds @ le32 (UCAST(addr_bitsize \<rightarrow> 32) c) @
          le32 (word_of_nat (length inp)) = gz"
        unfolding gz_def using zip_member[OF q(6)] .
      have g: "gunzip gz = Some (inp, length gz)"
        unfolding gz_def using q nmz by (intro gunzip_member) simp_all
      have lg: "length gz = length (zip_hdr nm name stamp (xfl_of (level_'' s))) + (length ds + 8)"
        unfolding e[symmetric] by (simp add: le32_def)
      have sz': "length inp < 2 ^ 63"
        using sz by simp
      have "length ds \<le> deflate_bound (length bl) (length inp)"
        by (rule deflate_size[of bl ds pad]) (use q in simp_all)
      also have "\<dots> \<le> deflate_bound (zip_blocks (rsync_'' s \<noteq> 0) (length inp)) (length inp)"
        by (rule deflate_bound_mono) (use q in simp_all)
      finally have lb: "length gz \<le> zip_bound (rsync_'' s) inp nm name"
        unfolding lg zip_bound_def zip_size_def by (simp add: zip_hdr_def)
      show ?thesis
        using q e g lg lb unzip_inverse[OF _ g sz'] by (intro exI[of _ gz]) (simp add: outfacts_def split del: if_split)
    qed
    done
qed

end

end
