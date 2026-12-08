theory Unzip_Inflate_Codes
  imports Unzip_Inflate_Decode
begin

section \<open>\<open>inflate_codes\<close>\<close>

subsection \<open>The position in the bit stream never decreases\<close>

lemma get_bits_pos: "get_bits bs i n = Some (v, j) \<Longrightarrow> j = i + n"
  by (simp add: get_bits_def split: if_splits)

lemma decode_sym_pos: "decode_sym ls bs i = Some (s, j) \<Longrightarrow> i \<le> j"
  by (auto elim: decode_symE)

lemma inflate_codes_pos:
  assumes "inflate_codes lt dt bs i = Some y"
  shows "i \<le> snd y"
  apply (rule inflate_codes.raw_induct[where P = "\<lambda>lt dt bs i y. i \<le> snd y", OF _ assms])
  subgoal premises p for f lt dt bs i y
  proof -
    obtain z where z: "decode_sym lt bs i = Some z" and r: "(case z of (s, i) \<Rightarrow>
        if s < 256 then do { (ts, i) \<leftarrow> f lt dt bs i; Some (Lit (word_of_nat s) # ts, i) }
        else if s = 256 then Some ([], i)
        else if s < 286 then do {
          (e, i) \<leftarrow> get_bits bs i (len_extra ! (s - 257));
          (d, i) \<leftarrow> decode_sym dt bs i;
          if d < 30 then do {
            (e', i) \<leftarrow> get_bits bs i (dist_extra ! d);
            (ts, i) \<leftarrow> f lt dt bs i;
            Some (Copy (len_base ! (s - 257) + e) (dist_base ! d + e') # ts, i)
          } else None
        } else None) = Some y"
      using p(2) by (auto simp: bind_eq_Some_conv)
    obtain sy j where zj: "z = (sy, j)"
      by (cases z)
    have ij: "i \<le> j"
      using decode_sym_pos z zj by blast
    show ?thesis
      using r ij unfolding zj
      by (auto simp: bind_eq_Some_conv split: if_splits dest!: p(1) get_bits_pos decode_sym_pos)
  qed
  done

lemma inflate_codes_SomeE:
  assumes "inflate_codes lt dt bs j = Some (ts, i')"
  obtains (lit) sy j1 ts3 where "decode_sym lt bs j = Some (sy, j1)" "sy < 256"
      "inflate_codes lt dt bs j1 = Some (ts3, i')" "ts = Lit (of_nat sy) # ts3"
  | (eob) j1 where "decode_sym lt bs j = Some (256, j1)" "ts = []" "i' = j1"
  | (copy) sy j1 e j2 d j3 e' j4 ts3 where "decode_sym lt bs j = Some (sy, j1)" "257 \<le> sy" "sy < 286"
      "get_bits bs j1 (len_extra ! (sy - 257)) = Some (e, j2)" "decode_sym dt bs j2 = Some (d, j3)" "d < 30"
      "get_bits bs j3 (dist_extra ! d) = Some (e', j4)" "inflate_codes lt dt bs j4 = Some (ts3, i')"
      "ts = Copy (len_base ! (sy - 257) + e) (dist_base ! d + e') # ts3"
proof -
  obtain sy j1 where d1: "decode_sym lt bs j = Some (sy, j1)"
    using assms by (subst (asm) inflate_codes.simps) (auto simp: bind_eq_Some_conv split: if_splits)
  show ?thesis
  proof (cases "sy < 256")
    case True
    then show ?thesis
      using assms d1 lit by (subst (asm) inflate_codes.simps) (auto simp: bind_eq_Some_conv split: if_splits)
  next
    case F1: False
    show ?thesis
    proof (cases "sy = 256")
      case True
      then show ?thesis
        using assms d1 eob by (subst (asm) inflate_codes.simps) (auto simp: bind_eq_Some_conv split: if_splits)
    next
      case False
      then show ?thesis
        using assms d1 F1 copy by (subst (asm) inflate_codes.simps)
          (auto simp: bind_eq_Some_conv split: if_splits)
    qed
  qed
qed

lemma lz_decode_len: "lz_decode ts os = Some os' \<Longrightarrow> length os \<le> length os'"
proof (induction ts arbitrary: os)
  case (Cons t ts)
  then show ?case
    by (cases t) (fastforce split: if_splits)+
qed simp

context gzip_all_global_addresses
begin

lemma pool_of_dec_erase: "dec_erase t = dec_erase s \<Longrightarrow> pool_of t = pool_of s"
proof -
  assume e: "dec_erase t = dec_erase s"
  have "heap_huft_C (dec_erase t) = heap_huft_C (dec_erase s)" "huft_pool_'' (dec_erase t) = huft_pool_'' (dec_erase s)"
    "IS_VALID(huft_C) (dec_erase t) = IS_VALID(huft_C) (dec_erase s)"
    using e by simp_all
  then show ?thesis
    by (intro pool_of_cong) (simp_all add: dec_erase_def)
qed

lemma pool_of_out_erase: "out_erase t = out_erase s \<Longrightarrow> pool_of t = pool_of s"
proof -
  assume e: "out_erase t = out_erase s"
  have "heap_huft_C (out_erase t) = heap_huft_C (out_erase s)" "huft_pool_'' (out_erase t) = huft_pool_'' (out_erase s)"
    "IS_VALID(huft_C) (out_erase t) = IS_VALID(huft_C) (out_erase s)"
    using e by simp_all
  then show ?thesis
    by (intro pool_of_cong) (simp_all add: out_erase_def)
qed

end

context gzip_all_global_addresses
begin

subsection \<open>The loop body in folded form\<close>

lemma COPY_bind:
  "do {
     d \<leftarrow> return (d && 0x7FFF);
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint w));
     guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint d));
     ea \<leftarrow> return (if n < 0x8000 - (if w < d then d else w) then n else 0x8000 - (if w < d then d else w));
     modify (\<lambda>s. heap_w8_update (\<lambda>a. a(window_'' s +\<^sub>p uint w := a (window_'' s +\<^sub>p uint d))) s);
     (d, eb, w) \<leftarrow> whileLoop (\<lambda>(d, e, w) s. e \<noteq> 0) cstep (d + 1, ea - 1, w + 1);
     w \<leftarrow> condition (\<lambda>s. w = 0x8000)
       (do {
          modify (fresh_''_update (\<lambda>old. 0));
          modify (outcnt_''_update (\<lambda>old. 0x8000));
          ret \<leftarrow> flush_window';
          return 0
        })
       (return w);
     (d, n, w) \<leftarrow> whileLoop (\<lambda>(d, n, w) s. n \<noteq> 0)
       (\<lambda>(d, n, w). do {
          d \<leftarrow> return (d && 0x7FFF);
          guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint w));
          guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint d));
          e \<leftarrow> return (if n < 0x8000 - (if w < d then d else w) then n else 0x8000 - (if w < d then d else w));
          modify (\<lambda>s. heap_w8_update (\<lambda>a. a(window_'' s +\<^sub>p uint w := a (window_'' s +\<^sub>p uint d))) s);
          (d, ea, w) \<leftarrow> whileLoop (\<lambda>(d, e, w) s. e \<noteq> 0) cstep (d + 1, e - 1, w + 1);
          w \<leftarrow> condition (\<lambda>s. w = 0x8000)
            (do {
               modify (fresh_''_update (\<lambda>old. 0));
               modify (outcnt_''_update (\<lambda>old. 0x8000));
               ret \<leftarrow> flush_window';
               return 0
             })
            (return w);
          return (d, n - e, w)
        })
       (d, n - ea, w);
     f w
   } = do { w \<leftarrow> COPY d n w; f w }"
  by (simp add: COPY_def CHUNK_def cstep_def bind_assoc case_prod_unfold)

definition LIT :: "32 word \<Rightarrow> ulg \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (ulg \<times> 32 word \<times> 32 word, lifted_globals) res_monad" where
  "LIT t b k w = do {
     x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint w));
     guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t));
     modify (\<lambda>s. heap_w8_update (\<lambda>h. h(window_'' s +\<^sub>p uint w := UCAST(16 \<rightarrow> 8) (n_C (hp s t)))) s);
     w \<leftarrow> return (w + 1);
     w \<leftarrow> condition (\<lambda>s. w = 0x8000)
       (do {
          modify (fresh_''_update (\<lambda>old. 0));
          modify (outcnt_''_update (\<lambda>old. 0x8000));
          ret \<leftarrow> flush_window';
          return 0
        })
       (return w);
     return (b, k, w)
   }"

definition ic_body0 :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> int \<Rightarrow> ulg \<times> 32 word \<times> 32 word \<Rightarrow>
    (int + ulg \<times> 32 word \<times> 32 word, ulg \<times> 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "ic_body0 tz0 tz1 bl bd = (\<lambda>(b, k, w). do {
     (b, e, k, t) \<leftarrow> DEC tz0 bl w b k;
     condition (\<lambda>s. e = 0x10)
       (liftE (LIT t b k w))
       (do {
          when (e = 0xF) (throw (Inr (b, k, w)));
          (b, k) \<leftarrow> liftE (NB e w (b, k));
          liftE (do {
            guard (\<lambda>s. e < 0x11);
            guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t))
          });
          n \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (n_C (hp s t)) + (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[unat e])));
          (b, e, k, t) \<leftarrow> DEC tz1 bd w (shiftr b (unat e)) (k - e);
          (b, k) \<leftarrow> liftE (NB e w (b, k));
          liftE (do {
            guard (\<lambda>s. e < 0x11);
            guard (\<lambda>s. IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t))
          });
          d \<leftarrow> gets (\<lambda>s. w - UCAST(16 \<rightarrow> 32) (n_C (hp s t)) - (u32_of_ulg b && UCAST(16 \<rightarrow> 32) (mask_bits.[unat e])));
          condition (\<lambda>s. fresh_'' s \<noteq> 0 \<and> w \<le> d) (throw (Inl 1)) skip;
          liftE (do { w \<leftarrow> COPY d n w; return (shiftr b (unat e), k - e, w) })
        })
   })"

text \<open>The loop body starts with the check of \<open>src_eof\<close> (T18).\<close>

definition ic_body :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> int \<Rightarrow> ulg \<times> 32 word \<times> 32 word \<Rightarrow>
    (int + ulg \<times> 32 word \<times> 32 word, ulg \<times> 32 word \<times> 32 word, lifted_globals) exn_monad" where
  "ic_body tz0 tz1 bl bd = (\<lambda>(b, k, w). do {
     condition (\<lambda>s. src_eof_'' s \<noteq> 0) (throw (Inl 1)) skip;
     ic_body0 tz0 tz1 bl bd (b, k, w)
   })"

lemma runs_to_eof_skip:
  assumes "src_eof_'' s = 0" "f \<bullet> s \<lbrace>Q\<rbrace>"
  shows "(do { condition (\<lambda>s. src_eof_'' s \<noteq> 0) (throw x) skip; f }) \<bullet> s \<lbrace>Q\<rbrace>"
  using assms by runs_to_vcg simp_all

lemma inflate_codes_eq:
  "inflate_codes' tz0 tz1 bl bd = do {
     guard (\<lambda>s. bl < 17);
     guard (\<lambda>s. 0 \<le> bl);
     guard (\<lambda>s. bd < 17);
     guard (\<lambda>s. 0 \<le> bd);
     b \<leftarrow> gets bb_'';
     k \<leftarrow> gets bk_'';
     w \<leftarrow> gets outcnt_'';
     finally (do {
       (b, k, w) \<leftarrow> try (whileLoop (\<lambda>(b, k, w) s. True) (ic_body tz0 tz1 bl bd) (b, k, w));
       modify (outcnt_''_update (\<lambda>old. w));
       modify (bb_''_update (\<lambda>old. b));
       modify (bk_''_update (\<lambda>old. k));
       throw 0
     })
   }"
  unfolding inflate_codes'_def
  apply (simp only: NB_def[symmetric] DW_def[symmetric] cstep_def[symmetric])
  apply (simp only: DEC_bind COPY_bind)
  apply (simp only: ic_body_def ic_body0_def LIT_def prod.case)
  done

subsection \<open>Decoding with the tables\<close>

definition lit_v :: "nat \<Rightarrow> nat \<times> nat" where
  "lit_v v = (if v < 256 then (16, v) else if v = 256 then (15, 256) else (len_extra ! (v - 257), len_base ! (v - 257)))"

definition dist_v :: "nat \<Rightarrow> nat \<times> nat" where
  "dist_v v = (dist_extra ! v, dist_base ! v)"

lemma symv_lit_v: "ctabs_ok s \<Longrightarrow> v < 286 \<Longrightarrow> symv (heap_w16 s) 257 LBp LEp v = lit_v v"
  unfolding lit_v_def by (rule symv_lit)

lemma symv_dist_v: "ctabs_ok s \<Longrightarrow> v < 30 \<Longrightarrow> symv (heap_w16 s) 0 DBp DEp v = dist_v v"
  unfolding dist_v_def by (rule symv_dist)

text \<open>The tables of \<open>inflate_codes\<close>: \<open>tz0\<close>/\<open>tz1\<close> are the roots of the literal/length and distance tables.\<close>

definition ic_tabs :: "nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> bool" where
  "ic_tabs lt dt Ll Ld tz0 tz1 pl \<longleftrightarrow>
     (\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl pl (unat tz0) ul \<and> (\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx lt v) = lit_v v)) \<and>
     ((\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd pl (unat tz1) ud \<and> (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v)) \<or>
      (\<forall>x \<in> set dt. x = 0))"

lemma len_extra_le16: "i < 29 \<Longrightarrow> len_extra ! i \<le> 16"
  using len_extra_le[of i] by simp

lemma dist_extra_le: "d < 30 \<Longrightarrow> dist_extra ! d \<le> 13"
  by (simp add: dist_extra_def upt30[symmetric] less_Suc_eq numeral_eq_Suc) (elim disjE; simp)

lemma walk_sym:
  assumes tab: "tab_ok ls G L V pl t0 u"
    and dec: "decode_sym ls (bytes_bits cs) i = Some (sy, i')"
    and e: "fst (V (idx ls sy)) \<le> 16"
  shows "\<exists>ix b tt. walk 17 pl t0 L (pbit cs) i = Some (ix, i') \<and> pl ix = Some (fst (V (idx ls sy)), b, snd (V (idx ls sy)), tt)"
proof -
  obtain TBL T0 where ht: "huft_tables (hks ls G (2 ^ G - kraft G ls)) G L"
    and ok: "huft_tables.tabs_ok (hks ls G (2 ^ G - kraft G ls)) G L V pl TBL (length (hks ls G (2 ^ G - kraft G ls)))"
    and sh: "huft_tables.shape_ok (hks ls G (2 ^ G - kraft G ls)) G L TBL"
    and pa: "huft_tables.paths_ok (hks ls G (2 ^ G - kraft G ls)) G L TBL (length (hks ls G (2 ^ G - kraft G ls)))"
    and T0: "T0 \<in> TBL" "td T0 = 0" "tq T0 = 0" "tz T0 = L" "tu T0 = t0"
    and lsG: "\<forall>x \<in> set ls. x \<le> G" and G16: "G \<le> 16"
    using tab unfolding tab_ok_def by blast
  obtain ix b tt where w: "walk 17 pl (tu T0) (tz T0) (pbit cs) i = Some (ix, i')"
    and p: "pl ix = Some (fst (V (idx ls sy)), b, snd (V (idx ls sy)), tt)"
    using tables_decode_sym[OF ht ok sh pa T0(1-3) lsG G16 dec e] by blast
  show ?thesis
    using w p T0 by auto
qed

lemma dec_sym_DEC:
  assumes tab: "tab_ok ls G L V (pool_of s) (unat tr) u" and st: "dec_statel cs obs j os b k w s"
    and dec: "decode_sym ls (bytes_bits cs) j = Some (sy, j1)" and e: "fst (V (idx ls sy)) \<le> 16"
    and L: "L \<le> 16"
  shows "DEC tr (int L) w b k \<bullet> s \<lbrace>\<lambda>r u. \<exists>b' e' k' t' bb tt. r = Result (b', e', k', t') \<and>
    pool_of s (unat t') = Some (unat e', bb, snd (V (idx ls sy)), tt) \<and> unat e' = fst (V (idx ls sy)) \<and>
    dec_statel cs obs j1 os b' k' w u \<and> dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
proof -
  obtain ix bx tt where w: "walk 17 (pool_of s) (unat tr) L (pbit cs) j = Some (ix, j1)"
    and p: "pool_of s ix = Some (fst (V (idx ls sy)), bx, snd (V (idx ls sy)), tt)"
    using walk_sym[OF tab dec e] by blast
  have w': "walk 17 (pool_of s) (unat tr) (nat (int L)) (pbit cs) j = Some (ix, j1)"
    using w by simp
  show ?thesis
    apply (rule runs_to_weaken[OF DEC_walk[OF st _ _ w']])
    subgoal by simp
    subgoal using L by simp
    subgoal premises q for r u
    proof -
      obtain b' e' k' t' bb n tt' where q1: "r = Result (b', e', k', t')" "unat t' = ix"
        "pool_of s ix = Some (unat e', bb, n, tt')" "dec_statel cs obs j1 os b' k' w u"
        "dst_cap_'' u = dst_cap_'' s" "doe u = doe s"
        using q by blast
      have "unat e' = fst (V (idx ls sy))" "n = snd (V (idx ls sy))" "bb = bx" "tt' = tt"
        using q1(3) p by simp_all
      then show ?thesis
        using q1 by auto
    qed
    done
qed

lemma dec_lit:
  assumes tabs: "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os b k w s"
    and dec: "decode_sym lt (bytes_bits cs) j = Some (sy, j1)" and sy: "sy < 286" and L: "Ll \<le> 16"
  shows "DEC tz0 (int Ll) w b k \<bullet> s \<lbrace>\<lambda>r u. \<exists>b' e' k' t' bb tt. r = Result (b', e', k', t') \<and>
    pool_of s (unat t') = Some (unat e', bb, snd (lit_v sy), tt) \<and> unat e' = fst (lit_v sy) \<and>
    dec_statel cs obs j1 os b' k' w u \<and> dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
proof -
  have "\<exists>Gl Vl ul. tab_ok lt Gl Ll Vl (pool_of s) (unat tz0) ul \<and>
      (\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx lt v) = lit_v v)"
    using tabs unfolding ic_tabs_def by (rule conjunct1)
  then obtain Gl Vl ul where tl: "tab_ok lt Gl Ll Vl (pool_of s) (unat tz0) ul"
    and vl: "\<forall>v < length lt. lt ! v \<noteq> 0 \<longrightarrow> v < 286 \<longrightarrow> Vl (idx lt v) = lit_v v"
    by blast
  obtain rest where s1: "sy < length lt" "lt ! sy \<noteq> 0"
    using decode_symE[OF dec] by blast
  have v: "Vl (idx lt sy) = lit_v sy"
    using vl s1 sy by blast
  have e: "fst (Vl (idx lt sy)) \<le> 16"
    using v len_extra_le16[of "sy - 257"] sy by (simp add: lit_v_def)
  show ?thesis
    using dec_sym_DEC[OF tl st dec e L] unfolding v .
qed

lemma dec_dist:
  assumes tabs: "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os b k w s"
    and dec: "decode_sym dt (bytes_bits cs) j = Some (sy, j1)" and sy: "sy < 30" and L: "Ld \<le> 16"
  shows "DEC tz1 (int Ld) w b k \<bullet> s \<lbrace>\<lambda>r u. \<exists>b' e' k' t' bb tt. r = Result (b', e', k', t') \<and>
    pool_of s (unat t') = Some (unat e', bb, dist_base ! sy, tt) \<and> unat e' = dist_extra ! sy \<and>
    dec_statel cs obs j1 os b' k' w u \<and> dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
proof -
  obtain rest where s1: "sy < length dt" "dt ! sy \<noteq> 0"
    using decode_symE[OF dec] by blast
  have nz: "\<not> (\<forall>x \<in> set dt. x = 0)"
  proof
    assume "\<forall>x \<in> set dt. x = 0"
    then have "dt ! sy = 0"
      using nth_mem[OF s1(1)] by blast
    then show False
      using s1(2) by simp
  qed
  have "(\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of s) (unat tz1) ud \<and>
      (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v)) \<or> (\<forall>x \<in> set dt. x = 0)"
    using tabs unfolding ic_tabs_def by (rule conjunct2)
  then have "\<exists>Gd Vd ud. tab_ok dt Gd Ld Vd (pool_of s) (unat tz1) ud \<and>
      (\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v)"
    by (rule disjE) (assumption, rule notE[OF nz], assumption)
  then obtain Gd Vd ud where td: "tab_ok dt Gd Ld Vd (pool_of s) (unat tz1) ud"
    and vd: "\<forall>v < length dt. dt ! v \<noteq> 0 \<longrightarrow> v < 30 \<longrightarrow> Vd (idx dt v) = dist_v v"
    by blast
  have v: "Vd (idx dt sy) = (dist_extra ! sy, dist_base ! sy)"
    using vd s1 sy by (simp add: dist_v_def)
  have e: "fst (Vd (idx dt sy)) \<le> 16"
    using v dist_extra_le[OF sy] by simp
  show ?thesis
    using dec_sym_DEC[OF td st dec e L] unfolding v by simp
qed

text \<open>An entry of the pool, as read by the code.\<close>

lemma pool_entryl:
  assumes p: "pool_of u (unat t) = Some (e, b, n, tt)"
  shows "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t)"
    "UCAST(16 \<rightarrow> 32) (n_C (hp u t)) = of_nat n"
    "UCAST(16 \<rightarrow> 8) (n_C (hp u t)) = of_nat n"
proof -
  have ut: "uint t = int (unat t)"
    by (rule uint_nat)
  have un: "unat (n_C (hp u t)) = n"
    unfolding ut by (rule pool_ofD(5)[OF p])
  show "IS_VALID(huft_C) u (huft_pool_'' u +\<^sub>p uint t)"
    unfolding ut by (rule pool_ofD(2)[OF p])
  show "UCAST(16 \<rightarrow> 32) (n_C (hp u t)) = of_nat n"
    by (rule word_of_unat) (simp add: un unat_ucast16)
  show "UCAST(16 \<rightarrow> 8) (n_C (hp u t)) = of_nat n"
    by (rule word_unat_eq_iff[THEN iffD2]) (simp add: unat_ucast un unat_of_nat)
qed

lemma LIT_correct:
  assumes st: "dec_statel cs obs i os b k w s" and room: "length obs + length os < unat (dst_cap_'' s)"
    and vt: "IS_VALID(huft_C) s (huft_pool_'' s +\<^sub>p uint t)"
  shows "LIT t b k w \<bullet> s \<lbrace>\<lambda>r u. \<exists>w'. r = Result (b, k, w') \<and>
    dec_statel cs obs i (os @ [UCAST(16 \<rightarrow> 8) (n_C (hp s t))]) b k w' u \<and> dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
proof -
  let ?C = "\<lambda>s. UCAST(16 \<rightarrow> 8) (n_C (hp s t))"
  have A: "(do { w \<leftarrow> put_slide ?C w; return (b, k, w) }) \<bullet> s \<lbrace>\<lambda>r u. \<exists>w'. r = Result (b, k, w') \<and>
      dec_statel cs obs i (os @ [?C s]) b k w' u \<and> dst_cap_'' u = dst_cap_'' s \<and> doe u = doe s\<rbrace>"
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF put_slide_full[OF st room]])
    by auto
  show ?thesis
    using A vt unfolding LIT_def put_slide_def by (simp add: bind_assoc runs_to_guard_bind_iff)
qed

lemma dist_max_all: "list_all (\<lambda>d. dist_base ! d + 2 ^ (dist_extra ! d) \<le> 32769) [0..<30]"
  unfolding upt30 by (simp add: dist_base_def dist_extra_def)

lemma dist_max: "d < 30 \<Longrightarrow> dist_base ! d + 2 ^ (dist_extra ! d) \<le> 32769"
  using dist_max_all by (simp add: list_all_iff)

lemma len_min_all: "list_all (\<lambda>i. 3 \<le> len_base ! i \<and> len_base ! i + 2 ^ (len_extra ! i) \<le> 259) [0..<29]"
  unfolding upt29 by (simp add: len_base_def len_extra_def)

lemma len_min: "i < 29 \<Longrightarrow> 3 \<le> len_base ! i \<and> len_base ! i + 2 ^ (len_extra ! i) \<le> 259"
  using len_min_all by (simp add: list_all_iff)

subsection \<open>One iteration\<close>

definition ic_post :: "byte list \<Rightarrow> byte list \<Rightarrow> nat list \<Rightarrow> nat list \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> nat \<Rightarrow> lifted_globals \<Rightarrow>
    ((int + ulg \<times> 32 word \<times> 32 word) option, ulg \<times> 32 word \<times> 32 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ic_post obs cs lt dt i' os' n s r t \<longleftrightarrow> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
    ((\<exists>b k w. r = Exn (Inr (b, k, w)) \<and> dec_statel cs obs i' os' b k w t) \<or>
     (\<exists>b k w. r = Result (b, k, w) \<and> (\<exists>j' os1' ts'. dec_statel cs obs j' os1' b k w t \<and>
        inflate_codes lt dt (bytes_bits cs) j' = Some (ts', i') \<and> lz_decode ts' os1' = Some os' \<and> length ts' < n)))"

lemma ic_step0:
  assumes tabs: "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os1 b k w s"
    and sp: "inflate_codes lt dt (bytes_bits cs) j = Some (ts, i')" and lz: "lz_decode ts os1 = Some os'"
    and room: "length obs + length os' \<le> unat (dst_cap_'' s)" and Ll: "Ll \<le> 16" and Ld: "Ld \<le> 16"
  shows "ic_body0 tz0 tz1 (int Ll) (int Ld) (b, k, w) \<bullet> s \<lbrace>ic_post obs cs lt dt i' os' (length ts) s\<rbrace>"
  using sp
proof (cases rule: inflate_codes_SomeE)
  case (lit sy j1 ts3)
  have sy: "sy < 286"
    using lit(2) by simp
  have lv: "lit_v sy = (16, sy)"
    using lit(2) by (simp add: lit_v_def)
  show ?thesis
    unfolding ic_body0_def prod.case
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF dec_lit[OF tabs st lit(1) sy Ll]])
    subgoal premises p for r u
    proof -
      obtain b' e' k' t' bb tt where q: "r = Result (b', e', k', t')"
        "pool_of s (unat t') = Some (unat e', bb, sy, tt)" "unat e' = 16"
        "dec_statel cs obs j1 os1 b' k' w u" "dst_cap_'' u = dst_cap_'' s" "doe u = doe s"
        using p lv by auto
      have e16: "e' = 0x10"
        using q(3) by (simp add: word_unat_eq_iff)
      have pu: "pool_of u (unat t') = Some (unat e', bb, sy, tt)"
        using q(2) pool_of_doe[OF q(6)] by simp
      note pe = pool_entryl[OF pu]
      have ln: "length os1 + 1 \<le> length os'"
        using lz lit(4) lz_decode_len[of ts3 "os1 @ [of_nat sy]" os'] by simp
      have rm: "length obs + length os1 < unat (dst_cap_'' u)"
        using ln room q(5) by simp
      show ?thesis
        unfolding q(1)
        apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal
          apply (rule runs_to_weaken[OF LIT_correct[OF q(4) rm pe(1)]])
          subgoal premises w for r' t
          proof -
            obtain w' where w1: "r' = Result (b', k', w')" "dec_statel cs obs j1 (os1 @ [of_nat sy]) b' k' w' t"
              "dst_cap_'' t = dst_cap_'' u" "doe t = doe u"
              using w pe(3) by auto
            have "lz_decode ts3 (os1 @ [of_nat sy]) = Some os'"
              using lz lit(4) by simp
            then show ?thesis
              unfolding ic_post_def using w1 q(5,6) lit(3,4) by fastforce
          qed
          done
        subgoal using e16 by simp
        subgoal using e16 by simp
        done
    qed
    done
next
  case (eob j1)
  have sy: "(256::nat) < 286"
    by simp
  have lv: "lit_v 256 = (15, 256)"
    by (simp add: lit_v_def)
  show ?thesis
    unfolding ic_body0_def prod.case
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF dec_lit[OF tabs st eob(1) sy Ll]])
    subgoal premises p for r u
    proof -
      obtain b' e' k' t' bb tt where q: "r = Result (b', e', k', t')"
        "pool_of s (unat t') = Some (unat e', bb, 256, tt)" "unat e' = 15"
        "dec_statel cs obs j1 os1 b' k' w u" "dst_cap_'' u = dst_cap_'' s" "doe u = doe s"
        using p lv by auto
      have e15: "e' = 0xF" "e' \<noteq> 0x10"
        using q(3) by (simp_all add: word_unat_eq_iff)
      have os: "os' = os1"
        using lz eob(2) by simp
      show ?thesis
        unfolding q(1)
        apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal using e15 by simp
        subgoal using e15 q(4,5,6) os eob(3) unfolding ic_post_def by auto
        subgoal using e15 by simp
        done
    qed
    done
next
  case (copy sy j1 e j2 d j3 e' j4 ts3)
  define kk where "kk = sy - 257"
  have k29: "kk < 29"
    using copy(2,3) by (simp add: kk_def)
  have lv: "lit_v sy = (len_extra ! kk, len_base ! kk)"
    using copy(2) by (simp add: lit_v_def kk_def)
  have lx: "len_extra ! kk \<le> 5"
    by (rule len_extra_le[OF k29])
  define LEN where "LEN = len_base ! kk + e"
  define DIST where "DIST = dist_base ! d + e'"
  have lzc: "\<not> (DIST = 0 \<or> length os1 < DIST)" "lz_decode ts3 (lz_copy LEN DIST os1) = Some os'"
    using lz copy(9) by (simp_all add: LEN_def DIST_def kk_def split: if_splits)
  have ev: "e = pbits cs j1 (len_extra ! kk)" "j2 = j1 + len_extra ! kk"
    using copy(4) pbits_get_bits[of j1 "len_extra ! kk" cs] unfolding kk_def
    by (auto simp: get_bits_def split: if_splits)
  have ev': "e' = pbits cs j3 (dist_extra ! d)" "j4 = j3 + dist_extra ! d"
    using copy(7) pbits_get_bits[of j3 "dist_extra ! d" cs]
    by (auto simp: get_bits_def split: if_splits)
  show ?thesis
    unfolding ic_body0_def prod.case
    apply runs_to_vcg
    apply (rule runs_to_weaken[OF dec_lit[OF tabs st copy(1) copy(3) Ll]])
    subgoal premises p for r u
    proof -
      obtain b1 e1 k1 t1 bb tt where q: "r = Result (b1, e1, k1, t1)"
        "pool_of s (unat t1) = Some (unat e1, bb, len_base ! kk, tt)" "unat e1 = len_extra ! kk"
        "dec_statel cs obs j1 os1 b1 k1 w u" "dst_cap_'' u = dst_cap_'' s" "doe u = doe s"
        using p lv by auto
      have e1n: "e1 \<noteq> 0x10" "e1 \<noteq> 0xF"
        using q(3) lx by (auto simp: word_unat_eq_iff)
      have n16: "e1 \<le> 16" and lx16': "e1 < 0x11"
        using q(3) lx by (simp_all add: word_le_nat_alt word_less_nat_alt)
      have lx16: "len_extra ! kk \<le> 16"
        using lx by simp
      show ?thesis
        unfolding q(1)
        apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
        apply runs_to_vcg
        subgoal using e1n by simp
        subgoal using e1n by simp
        apply (simp only: e1n simp_thms if_False)
        apply (rule runs_to_weaken[OF NB_full[OF q(4)[unfolded dec_statel_r, THEN conjunct1] q(4)[unfolded dec_statel_r, THEN conjunct2] n16]])
        subgoal premises p2 for r2 u2
        proof -
          obtain b2 k2 where q2: "r2 = Result (b2, k2)" "dec_statelr cs obs j1 os1 b2 k2 w u2" "e1 \<le> k2"
            "dst_cap_'' u2 = dst_cap_'' u" "doe u2 = doe u" "la (max 7 (unat e1 - 1)) k2 u2"
            using p2 by blast
          have pu2: "pool_of u2 = pool_of s"
            using pool_of_doe[OF q2(5)] pool_of_doe[OF q(6)] by simp
          have pe2: "pool_of u2 (unat t1) = Some (unat e1, bb, len_base ! kk, tt)"
            using q(2) pu2 by simp
          note pn2 = pool_entryl[OF pe2]
          have ok2: "dec_oklr cs j1 b2 k2 u2"
            using q2(2) by (simp add: dec_statelr_def)
          have bk2: "len_extra ! kk \<le> unat k2"
            using q2(3) q(3) by (simp add: word_le_nat_alt)
          have rb: "unat (u32_of_ulg b2 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e1])) = e"
            using read_bitsl[OF ok2 bk2 lx16] ev q(3) by (simp add: pbits_sbits)
          have nv: "UCAST(16 \<rightarrow> 32) (n_C (hp u2 t1)) + (u32_of_ulg b2 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e1])) = of_nat LEN"
            using pn2(2) rb unfolding LEN_def by (metis of_nat_add word_unat.Rep_inverse)
          have st3: "dec_statel cs obs j2 os1 (b2 >> unat e1) (k2 - e1) w u2"
            using DUMPBITS_statelr[OF q2(2) q2(3)] la_need_dump[OF q2(6) q2(3)] q(3) ev(2) by (simp add: dec_statel_r)
          have tabs2: "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of u2)"
            using tabs pu2 by simp
          show ?thesis
            unfolding q2(1)
            apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
            apply runs_to_vcg
            subgoal using lx16' by simp
            subgoal by (rule pn2(1))
            apply (simp only: nv)
            apply (rule runs_to_weaken[OF dec_dist[OF tabs2 st3 copy(5,6) Ld]])
            subgoal premises p3 for r3 u3
            proof -
              obtain b3 e3 k3 t3 bb3 tt3 where q3: "r3 = Result (b3, e3, k3, t3)"
                "pool_of u2 (unat t3) = Some (unat e3, bb3, dist_base ! d, tt3)" "unat e3 = dist_extra ! d"
                "dec_statel cs obs j3 os1 b3 k3 w u3" "dst_cap_'' u3 = dst_cap_'' u2" "doe u3 = doe u2"
                using p3 by blast
              have dx: "dist_extra ! d \<le> 13"
                by (rule dist_extra_le[OF copy(6)])
              have dx16: "e3 \<le> 16" "dist_extra ! d \<le> 16" "e3 < 0x11"
                using q3(3) dx by (simp_all add: word_le_nat_alt word_less_nat_alt)
              show ?thesis
                unfolding q3(1)
                apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                apply runs_to_vcg
                apply (rule runs_to_weaken[OF NB_full[OF q3(4)[unfolded dec_statel_r, THEN conjunct1] q3(4)[unfolded dec_statel_r, THEN conjunct2] dx16(1)]])
                subgoal premises p4 for r4 u4
                proof -
                  obtain b4 k4 where q4: "r4 = Result (b4, k4)" "dec_statelr cs obs j3 os1 b4 k4 w u4" "e3 \<le> k4"
                    "dst_cap_'' u4 = dst_cap_'' u3" "doe u4 = doe u3" "la (max 7 (unat e3 - 1)) k4 u4"
                    using p4 by blast
                  have pu4: "pool_of u4 = pool_of s"
                    using pool_of_doe[OF q4(5)] pool_of_doe[OF q3(6)] pu2 by simp
                  have pe4: "pool_of u4 (unat t3) = Some (unat e3, bb3, dist_base ! d, tt3)"
                    using q3(2) pu4 pu2 by simp
                  note pn4 = pool_entryl[OF pe4]
                  have ok4: "dec_oklr cs j3 b4 k4 u4"
                    using q4(2) by (simp add: dec_statelr_def)
                  have bk4: "dist_extra ! d \<le> unat k4"
                    using q4(3) q3(3) by (simp add: word_le_nat_alt)
                  have rb4: "unat (u32_of_ulg b4 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e3])) = e'"
                    using read_bitsl[OF ok4 bk4 dx16(2)] ev' q3(3) by (simp add: pbits_sbits)
                  have st5: "dec_statel cs obs j4 os1 (b4 >> unat e3) (k4 - e3) w u4"
                    using DUMPBITS_statelr[OF q4(2) q4(3)] la_need_dump[OF q4(6) q4(3)] q3(3) ev'(2) by (simp add: dec_statel_r)
                  have cap4: "dst_cap_'' u4 = dst_cap_'' s" and doe4: "doe u4 = doe s"
                    using q4(4,5) q3(5,6) q2(4,5) q(5,6) by simp_all
                  have ok5: "out_ok obs os1 (u4\<lparr>outcnt_'' := w\<rparr>)" and mem5: "mem_ok u4"
                    and dk5: "dec_okl cs j4 (b4 >> unat e3) (k4 - e3) u4"
                    using st5 by (simp_all add: dec_statel_def)
                  let ?W = "unat w"
                  have W: "?W < 32768" and fr1: "fresh_'' u4 \<noteq> 0 \<longrightarrow> length os1 = ?W"
                    using ok5 by (simp_all add: out_ok_def)
                  have Dd: "1 \<le> DIST" "DIST \<le> length os1"
                    using lzc(1) by simp_all
                  have DM: "DIST \<le> 32768"
                  proof -
                    have "e' < 2 ^ (dist_extra ! d)"
                      using ev'(1) pbits_less by simp
                    then show ?thesis
                      using dist_max[OF copy(6)] unfolding DIST_def by simp
                  qed
                  have wb: "(u32_of_ulg b4 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e3])) = of_nat e'"
                    using rb4 by (rule word_of_unat)
                  have dwv: "w - UCAST(16 \<rightarrow> 32) (n_C (hp u4 t3)) - (u32_of_ulg b4 AND UCAST(16 \<rightarrow> 32) (mask_bits.[unat e3])) =
                      w - of_nat DIST"
                    unfolding wb pn4(2) DIST_def by simp
                  have uD: "unat (of_nat DIST :: 32 word) = DIST"
                    using DM by (simp add: unat_of_nat_eq)
                  have usub: "unat (w - of_nat DIST) = (if DIST \<le> ?W then ?W - DIST else ?W + 4294967296 - DIST)"
                    using unat_sub_if'[of w "of_nat DIST :: 32 word"] unfolding uD by simp
                  have dm: "unat (w - of_nat DIST) mod 32768 = (?W + 32768 - DIST) mod 32768"
                  proof (cases "DIST \<le> ?W")
                    case True
                    have A: "unat (w - of_nat DIST) = ?W - DIST"
                      using usub True by simp
                    have B: "?W + 32768 - DIST = (?W - DIST) + 32768"
                      using True by simp
                    show ?thesis
                      unfolding A B mod_add_self2 ..
                  next
                    case False
                    have A: "unat (w - of_nat DIST) = ?W + 4294967296 - DIST"
                      using usub False by simp
                    have B: "?W + 4294967296 - DIST = (?W + 32768 - DIST) + 131071 * 32768"
                      using False DM by simp
                    show ?thesis
                      unfolding A B mod_mult_self1 ..
                  qed
                  have ncond: "\<not> (fresh_'' u4 \<noteq> 0 \<and> w \<le> w - of_nat DIST)"
                  proof
                    assume a: "fresh_'' u4 \<noteq> 0 \<and> w \<le> w - of_nat DIST"
                    then have le: "DIST \<le> ?W"
                      using fr1 Dd by simp
                    then have A: "unat (w - of_nat DIST) = ?W - DIST"
                      using usub by simp
                    have "?W \<le> unat (w - of_nat DIST)"
                      using a by (simp add: word_le_nat_alt)
                    then show False
                      using A Dd le by linarith
                  qed
                  have LL: "3 \<le> LEN" "LEN \<le> 258"
                  proof -
                    have "e < 2 ^ (len_extra ! kk)"
                      using ev(1) pbits_less by simp
                    then show "3 \<le> LEN" "LEN \<le> 258"
                      using len_min[OF k29] unfolding LEN_def by simp_all
                  qed
                  have uL: "unat (of_nat LEN :: 32 word) = LEN"
                    using LL by (simp add: unat_of_nat_eq)
                  have rm5: "length obs + length os1 + unat (of_nat LEN :: 32 word) \<le> unat (dst_cap_'' u4)"
                    using lz_decode_len[OF lzc(2)] room cap4 uL by simp
                  have n05: "0 < unat (of_nat LEN :: 32 word)"
                    using uL LL by simp
                  note ca = COPY_correct[OF ok5 mem5 Dd(1) DM Dd(2) dm n05 rm5]
                  have copy_tail: "COPY (w - of_nat DIST) (of_nat LEN) w \<bullet> u4 \<lbrace>\<lambda>r t. \<forall>v. r = Result v \<longrightarrow>
                      ic_post obs cs lt dt i' os' (length ts) s (Result (b4 >> unat e3, k4 - e3, v)) t\<rbrace>"
                    apply (rule runs_to_weaken[OF ca])
                    subgoal premises w for r7 t7
                    proof -
                      obtain w'' where w1: "r7 = Result w''"
                        "out_ok obs (lz_copy (unat (of_nat LEN :: 32 word)) DIST os1) (t7\<lparr>outcnt_'' := w''\<rparr>)"
                        "mem_ok t7" "out_frame u4 t7"
                        using w by blast
                      have er7: "out_erase t7 = out_erase u4"
                        using w1(4) by (simp add: out_frame_def)
                      have dk7: "dec_okl cs j4 (b4 >> unat e3) (k4 - e3) t7"
                        by (rule dec_okl_out_frame[OF dk5 mem5 w1(4)])
                      have st7: "dec_statel cs obs j4 (lz_copy LEN DIST os1) (b4 >> unat e3) (k4 - e3) w'' t7"
                        unfolding dec_statel_def using dk7 w1(2,3) uL by simp
                      have cap7: "dst_cap_'' t7 = dst_cap_'' s"
                        using out_erase_sel(3)[OF er7] cap4 by simp
                      have doe7: "doe t7 = doe s"
                        using doe_out[OF er7] doe4 by simp
                      show ?thesis
                        unfolding w1(1) ic_post_def using st7 cap7 doe7 copy(8,9) lzc(2) by fastforce
                    qed
                    done
                  show ?thesis
                    unfolding q4(1)
                    apply (simp only: Result_eq_Result Result_neq_Exn simp_thms prod.case case_exception_or_result_Result)
                    apply runs_to_vcg
                    subgoal using dx16 by simp
                    subgoal by (rule pn4(1))
                    apply (simp_all only: dwv)
                    subgoal using ncond by simp
                    subgoal by (rule runs_to_weaken[OF copy_tail]) simp
                    subgoal by (rule runs_to_weaken[OF copy_tail]) simp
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

lemma ic_step:
  assumes tabs: "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_statel cs obs j os1 b k w s"
    and sp: "inflate_codes lt dt (bytes_bits cs) j = Some (ts, i')" and lz: "lz_decode ts os1 = Some os'"
    and room: "length obs + length os' \<le> unat (dst_cap_'' s)" and Ll: "Ll \<le> 16" and Ld: "Ld \<le> 16"
    and eb: "i' + 24 \<le> 8 * length cs"
  shows "ic_body tz0 tz1 (int Ll) (int Ld) (b, k, w) \<bullet> s \<lbrace>ic_post obs cs lt dt i' os' (length ts) s\<rbrace>"
proof -
  have "j \<le> i'"
    using inflate_codes_pos[OF sp] by simp
  then have "src_eof_'' s = 0"
    using st eb by (intro dec_oklr_eof0[of cs j b k s]) (auto simp: dec_statel_def dec_okl_def)
  then show ?thesis
    unfolding ic_body_def prod.case by (rule runs_to_eof_skip[OF _ ic_step0[OF tabs st sp lz room Ll Ld]])
qed

subsection \<open>The loop\<close>

lemma pool_of_writeback [simp]: "pool_of (s\<lparr>outcnt_'' := w, bb_'' := b, bk_'' := k\<rparr>) = pool_of s"
  by (rule pool_of_cong) simp_all

theorem inflate_codes'_correct:
  assumes tabs: "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of s)" and st: "dec_state cs obs i os s"
    and sp: "inflate_codes lt dt (bytes_bits cs) i = Some (ts, i')" and lz: "lz_decode ts os = Some os'"
    and room: "length obs + length os' \<le> unat (dst_cap_'' s)" and Ll: "Ll \<le> 16" and Ld: "Ld \<le> 16"
    and eb: "i' + 24 \<le> 8 * length cs"
  shows "inflate_codes' tz0 tz1 (int Ll) (int Ld) \<bullet> s \<lbrace>\<lambda>r t. r = Result 0 \<and> dec_state cs obs i' os' t \<and>
    pool_of t = pool_of s \<and> dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s\<rbrace>"
proof -
  define W where "W = (\<lambda>t (v :: ulg \<times> 32 word \<times> 32 word) n. case v of (b, k, w) \<Rightarrow>
    \<exists>j os1 ts2. dec_statel cs obs j os1 b k w t \<and> inflate_codes lt dt (bytes_bits cs) j = Some (ts2, i') \<and>
      lz_decode ts2 os1 = Some os' \<and> length ts2 = n)"
  define \<mu> where "\<mu> = (\<lambda>v t. LEAST n. W t v n)"
  define LI where "LI = (\<lambda>(r :: ((int + ulg \<times> 32 word \<times> 32 word) option, ulg \<times> 32 word \<times> 32 word) exception_or_result)
      (t :: lifted_globals).
    dst_cap_'' t = dst_cap_'' s \<and> doe t = doe s \<and>
    (\<forall>v. r = Result v \<longrightarrow> (\<exists>n. W t v n)) \<and>
    (\<forall>e. r = Exn e \<longrightarrow> (\<exists>b k w. e = Inr (b, k, w) \<and> dec_statel cs obs i' os' b k w t)))"
  have st0: "dec_statel cs obs i os (bb_'' s) (bk_'' s) (outcnt_'' s) s"
    using st by (simp add: dec_state_statel)
  have L17: "int Ll < 17" "0 \<le> int Ll" "int Ld < 17" "0 \<le> int Ld"
    using Ll Ld by simp_all
  show ?thesis
    unfolding inflate_codes_eq
    apply runs_to_vcg
    subgoal using L17 by simp
    subgoal using L17 by simp
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>(v, t). \<mu> v t)"])
    subgoal by simp
    subgoal unfolding LI_def W_def using st0 sp lz by auto
    subgoal by simp
    subgoal premises p for e t
    proof -
      obtain b k w where e: "e = Inr (b, k, w)" and stl: "dec_statel cs obs i' os' b k w t"
        and cap: "dst_cap_'' t = dst_cap_'' s" and de: "doe t = doe s"
        using p unfolding LI_def by blast
      have pt: "pool_of t = pool_of s"
        by (rule pool_of_doe[OF de])
      show ?thesis
        unfolding e
        apply runs_to_vcg
        using statel_writeback[OF stl] pt cap de by (simp add: runs_to_iff)
    qed
    subgoal premises p for v t
    proof -
      obtain b k w where v: "v = (b, k, w)"
        by (cases v) auto
      have ct: "dst_cap_'' t = dst_cap_'' s" and dt: "doe t = doe s" and ex: "\<exists>n. W t v n"
        using p(2) unfolding LI_def by simp_all
      have pt: "pool_of t = pool_of s"
        by (rule pool_of_doe[OF dt])
      have wm: "W t v (\<mu> v t)"
        unfolding \<mu>_def using ex by (rule LeastI_ex)
      obtain j os1 ts2 where w: "dec_statel cs obs j os1 b k w t" "inflate_codes lt dt (bytes_bits cs) j = Some (ts2, i')"
        "lz_decode ts2 os1 = Some os'" "length ts2 = \<mu> v t"
        using wm unfolding W_def v by auto
      have tabs': "ic_tabs lt dt Ll Ld tz0 tz1 (pool_of t)"
        using tabs pt by simp
      have room': "length obs + length os' \<le> unat (dst_cap_'' t)"
        using room ct by simp
      show ?thesis
        unfolding v
        apply (rule runs_to_weaken[OF ic_step[OF tabs' w(1-3) room' Ll Ld eb]])
        subgoal premises q for r u
        proof -
          have cu: "dst_cap_'' u = dst_cap_'' s" and du: "doe u = doe s"
            using q ct dt unfolding ic_post_def by simp_all
          have alt: "(\<exists>b k w. r = Exn (Inr (b, k, w)) \<and> dec_statel cs obs i' os' b k w u) \<or>
              (\<exists>b k w. r = Result (b, k, w) \<and> (\<exists>j' os1' ts'. dec_statel cs obs j' os1' b k w u \<and>
                inflate_codes lt dt (bytes_bits cs) j' = Some (ts', i') \<and> lz_decode ts' os1' = Some os' \<and>
                length ts' < length ts2))"
            using q unfolding ic_post_def by simp
          then show ?thesis
          proof
            assume "\<exists>b k w. r = Exn (Inr (b, k, w)) \<and> dec_statel cs obs i' os' b k w u"
            then show ?thesis
              unfolding LI_def using cu du by auto
          next
            assume "\<exists>b k w. r = Result (b, k, w) \<and> (\<exists>j' os1' ts'. dec_statel cs obs j' os1' b k w u \<and>
                inflate_codes lt dt (bytes_bits cs) j' = Some (ts', i') \<and> lz_decode ts' os1' = Some os' \<and>
                length ts' < length ts2)"
            then obtain b' k' w' j' os1' ts' where r: "r = Result (b', k', w')"
              and w': "dec_statel cs obs j' os1' b' k' w' u" "inflate_codes lt dt (bytes_bits cs) j' = Some (ts', i')"
                "lz_decode ts' os1' = Some os'" "length ts' < length ts2"
              by blast
            have Wu: "W u (b', k', w') (length ts')"
              unfolding W_def using w' by auto
            have "\<mu> (b', k', w') u \<le> length ts'"
              unfolding \<mu>_def using Wu by (rule Least_le)
            then have "\<mu> (b', k', w') u < \<mu> v t"
              using w'(4) w(4) by simp
            then show ?thesis
              unfolding LI_def using r cu du Wu v by auto
          qed
        qed
        done
    qed
    done
qed

end

end
