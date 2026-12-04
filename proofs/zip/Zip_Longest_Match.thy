theory Zip_Longest_Match
  imports Zip_Fill_Window
begin

section \<open>\<open>longest_match_aligned\<close>\<close>

context zip_pre
begin

definition wb :: "lifted_globals \<Rightarrow> nat \<Rightarrow> byte" where
  "wb s i = heap_w8 s (window_'' s +\<^sub>p int i)"

lemma unat_plus_num:
  fixes w :: "32 word"
  assumes "unat w + numeral n < 2 ^ 32"
  shows "unat (w + numeral n) = unat w + numeral n"
proof -
  have e: "(numeral n :: 32 word) = word_of_nat (numeral n)"
    by simp
  have u: "unat (numeral n :: 32 word) = numeral n"
  proof -
    have p: "(2::nat) ^ 32 = 4294967296"
      by simp
    have lt: "numeral n < (4294967296::nat)"
      using assms p by linarith
    have q: "(2::nat) ^ LENGTH(32) = 4294967296"
      by simp
    show ?thesis
      unfolding e by (rule unat_of_nat_eq) (use lt q in linarith)
  qed
  have "unat w + unat (numeral n :: 32 word) < 2 ^ LENGTH(32)"
    using assms u by simp
  then have "unat (w + numeral n) = unat w + unat (numeral n :: 32 word)"
    by (rule unat_add_lem[THEN iffD1])
  then show ?thesis
    using u by simp
qed

lemma hw_wb: "heap_w8 s (window_'' s +\<^sub>p uint w) = wb s (unat w)"
  by (simp only: wb_def uint_nat)

lemma uint_and7fff: "uint (w && (0x7FFF :: 32 word)) = int (unat w mod 32768)"
proof -
  have m: "(0x7FFF :: 32 word) = mask 15"
    by (simp add: mask_def)
  have "unat (w && (0x7FFF :: 32 word)) = unat w mod 32768"
    unfolding m using unat_and_mask_mod'[of w 15] by simp
  then show ?thesis
    by (simp only: uint_nat)
qed

lemma sint_small32:
  fixes w :: "32 word"
  assumes "unat w < 2 ^ 31"
  shows "sint w = int (unat w)"
proof -
  have "w < 2 ^ (LENGTH(32) - 1)"
    using assms by (simp add: word_less_nat_alt)
  then have "\<not> msb w"
    by (rule not_msb_from_less)
  then have "sint w = uint w"
    by (rule sint_eq_uint)
  then show ?thesis
    by (simp only: uint_nat)
qed

definition lm_M :: "lifted_globals \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lm_M s P bl t \<longleftrightarrow> (3 \<le> bl \<longrightarrow> P (unat (match_start_'' t)) \<and>
     (\<forall>k < nat bl. k \<noteq> 2 \<longrightarrow> wb s (unat (match_start_'' t) + k) = wb s (unat (strstart_'' s) + k)))"

definition lm_loop :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "lm_loop strend match scan = finally (do { (match::32 word, scan::32 word) \<leftarrow> whileLoop (\<lambda>(match::32 word, scan::32 word) s::lifted_globals. scan < strend) (\<lambda>(match::32 word, scan::32 word). do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (throw scan) skip; return (match, scan) }) (match, scan); return scan })"

definition lm_scan :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (32 word, lifted_globals) res_monad" where
  "lm_scan strend match scan = condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (do { scan::32 word \<leftarrow> return (scan + 1); match::32 word \<leftarrow> return (match + 1); x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint scan) \<noteq> heap_w8 s (window_'' s +\<^sub>p uint match)) (return scan) (lm_loop strend match scan) }) }) }) }) }) }) })"

definition lmb_scan :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> (int, int \<times> 32 word \<times> 8 word \<times> 8 word, lifted_globals) exn_monad" where
  "lmb_scan strend cur_match best_len scan scan_end scan_end1 = do { scan::32 word \<leftarrow> return ((3::32 word) + scan); match::32 word \<leftarrow> return ((3::32 word) + cur_match); liftE (do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); scan::32 word \<leftarrow> liftE (lm_scan strend match scan); liftE (do { guard (\<lambda>_. sint strend - sint scan \<le> (2147483906::int)); guard (\<lambda>_. sint scan - sint strend \<le> (2147483389::int)); guard (\<lambda>_. sint strend - sint scan \<le> INT_MAX) }); len::int \<leftarrow> return ((258::int) - (sint strend - sint scan)); scan::32 word \<leftarrow> return (strend - (0x102::32 word)); (best_len::int, scan_end::8 word, scan_end1::8 word) \<leftarrow> condition (\<lambda>s::lifted_globals. best_len < len) (do { modify (match_start_''_update (\<lambda>old::32 word. cur_match)); condition (\<lambda>s::lifted_globals. sint (nice_match_'' s) \<le> len) (throw len) skip; liftE (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int len - 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int len))); scan_end1::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int len - 1))); scan_end::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int len))); return (len, scan_end, scan_end1) }) }) (return (best_len, scan_end, scan_end1)); return (best_len, scan, scan_end, scan_end1) }"

definition lmb_next :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> (int, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 8 word \<times> 8 word, lifted_globals) exn_monad" where
  "lmb_next limit chain_length cur_match best_len scan scan_end scan_end1 = do { guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint (cur_match && (0x7FFF::32 word)))); cur_match::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint (cur_match && (0x7FFF::32 word))))); when (cur_match \<le> limit) (throw best_len); return (best_len, chain_length - 1, cur_match, scan, scan_end, scan_end1) }"

definition lmb_chain :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> (int, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 8 word \<times> 8 word, lifted_globals) exn_monad" where
  "lmb_chain limit strend ret chain_length cur_match best_len scan scan_end scan_end1 = do { (best_len::int, scan::32 word, scan_end::8 word, scan_end1::8 word) \<leftarrow> condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (lmb_scan strend cur_match best_len scan scan_end scan_end1) (return (best_len, scan, scan_end, scan_end1)); lmb_next limit chain_length cur_match best_len scan scan_end scan_end1 }"

definition lm_body :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> (int, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 8 word \<times> 8 word, lifted_globals) exn_monad" where
  "lm_body limit strend best_len chain_length cur_match scan scan_end scan_end1 = do { guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len)) = scan_end); ret::int \<leftarrow> liftE (do { guard (\<lambda>s::lifted_globals. ret \<longrightarrow> IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))); gets (\<lambda>s::lifted_globals. if ret \<and> heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1)) = scan_end1 then 1 else 0) }); ret::int \<leftarrow> liftE (condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint cur_match) = heap_w8 s (window_'' s +\<^sub>p uint scan) then 1 else 0) }) (return 0)); ret::int \<leftarrow> liftE (condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (scan + 1)) then 1 else 0) }) (return 0)); lmb_chain limit strend ret chain_length cur_match best_len scan scan_end scan_end1 }"

definition lm_limit :: "lifted_globals \<Rightarrow> 32 word" where
  "lm_limit s = (if (0x7EFA::32 word) < strstart_'' s then strstart_'' s - (0x7EFA::32 word) else 0)"

lemma longest_match_aligned'_split0: "longest_match_aligned' cur_match = do { chain_length::32 word \<leftarrow> gets max_chain_length_''; scan::32 word \<leftarrow> gets strstart_''; best_len::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (prev_length_'' s)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); limit::32 word \<leftarrow> gets lm_limit; strend::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. strstart_'' s + (0x102::32 word)); scan_end1::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); scan_end::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); chain_length::32 word \<leftarrow> condition (\<lambda>s::lifted_globals. good_match_'' s \<le> prev_length_'' s) (return (chain_length >> (2::nat))) (return chain_length); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len)) = scan_end); guard (\<lambda>s::lifted_globals. ret \<longrightarrow> IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. ret \<and> heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1)) = scan_end1); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint cur_match) = heap_w8 s (window_'' s +\<^sub>p uint scan) then 1 else 0) }) (return 0); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (scan + 1)) then 1 else 0) }) (return 0); finally (do { (best_len::int, scan::32 word, scan_end::8 word, scan_end1::8 word) \<leftarrow> condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (lmb_scan strend cur_match best_len scan scan_end scan_end1) (return (best_len, scan, scan_end, scan_end1)); guard (\<lambda>s::lifted_globals. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint (cur_match && (0x7FFF::32 word)))); cur_match::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint (cur_match && (0x7FFF::32 word))))); when (cur_match \<le> limit) (throw best_len); (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) \<leftarrow> whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) s::lifted_globals. chain_length \<noteq> 0) (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word). lm_body limit strend best_len chain_length cur_match scan scan_end scan_end1) (best_len, chain_length - 1, cur_match, scan, scan_end, scan_end1); return best_len }) }"
  unfolding longest_match_aligned'_def lm_body_def lmb_chain_def lmb_next_def lmb_scan_def lm_scan_def lm_loop_def lm_limit_def by (rule refl)

lemma longest_match_aligned'_split: "longest_match_aligned' cur_match = do { chain_length::32 word \<leftarrow> gets max_chain_length_''; scan::32 word \<leftarrow> gets strstart_''; best_len::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (prev_length_'' s)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); limit::32 word \<leftarrow> gets lm_limit; strend::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. strstart_'' s + (0x102::32 word)); scan_end1::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); scan_end::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); chain_length::32 word \<leftarrow> condition (\<lambda>s::lifted_globals. good_match_'' s \<le> prev_length_'' s) (return (chain_length >> (2::nat))) (return chain_length); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len)) = scan_end); guard (\<lambda>s::lifted_globals. ret \<longrightarrow> IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. ret \<and> heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1)) = scan_end1); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint cur_match) = heap_w8 s (window_'' s +\<^sub>p uint scan) then 1 else 0) }) (return 0); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (scan + 1)) then 1 else 0) }) (return 0); finally (do { x \<leftarrow> lmb_chain limit strend ret chain_length cur_match best_len scan scan_end scan_end1; (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) \<leftarrow> whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) s::lifted_globals. chain_length \<noteq> 0) (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word). lm_body limit strend best_len chain_length cur_match scan scan_end scan_end1) x; return best_len }) }"
  unfolding longest_match_aligned'_split0 lmb_chain_def lmb_next_def by (simp only: split_def bind_assoc return_bind)

definition scp :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('e::default, 32 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "scp s S C r t \<longleftrightarrow> t = s \<and> (\<exists>f. r = Result f \<and> S + 3 \<le> unat f \<and> unat f \<le> S + 258 \<and>
     (\<forall>k. 3 \<le> k \<and> k < unat f - S \<longrightarrow> wb s (C + k) = wb s (S + k)))"

lemma ext_eq:
  fixes n d :: nat and E :: "nat \<Rightarrow> bool"
  assumes eqE: "\<forall>k. 3 \<le> k \<and> k \<le> n \<longrightarrow> E k" and d: "\<forall>i. 1 \<le> i \<and> i \<le> d \<longrightarrow> E (n + i)"
  shows "\<forall>k. 3 \<le> k \<and> k \<le> n + d \<longrightarrow> E k"
proof (intro allI impI)
  fix k
  assume k: "3 \<le> k \<and> k \<le> n + d"
  show "E k"
  proof (cases "k \<le> n")
    case True
    then show ?thesis
      using eqE k by simp
  next
    case False
    have i1: "1 \<le> k - n \<and> k - n \<le> d"
      using k False by arith
    have "E (n + (k - n))"
      by (rule d[rule_format, OF i1])
    moreover have "n + (k - n) = k"
      using False by simp
    ultimately show ?thesis
      by simp
  qed
qed

lemma lm_loop_correct:
  fixes s :: lifted_globals and m x strend :: "32 word" and S C :: nat
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "S + 258 < 65536" "C + 258 < 65536"
    and ux0: "unat x = S + 10" and um0: "unat m = C + 10" and se: "unat strend = S + 258"
    and eq0: "\<forall>k. 3 \<le> k \<and> k \<le> 10 \<longrightarrow> wb s (C + k) = wb s (S + k)"
  shows "lm_loop strend m x \<bullet> s \<lbrace>scp s S C\<rbrace>"
proof -
  define LI where "LI = (\<lambda>(r :: (32 word option, 32 word \<times> 32 word) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>m x. r = Result (m, x) \<longrightarrow> (\<exists>j \<le> 31. unat x = S + 10 + 8 * j \<and> unat m = C + 10 + 8 * j \<and>
        (\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * j \<longrightarrow> wb s (C + k) = wb s (S + k)))) \<and>
    (\<forall>f. r = Exn f \<longrightarrow> S + 3 \<le> unat f \<and> unat f \<le> S + 258 \<and>
        (\<forall>k. 3 \<le> k \<and> k < unat f - S \<longrightarrow> wb s (C + k) = wb s (S + k))))"
  show ?thesis
    unfolding lm_loop_def
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>((m :: 32 word, x :: 32 word), t :: lifted_globals). 65536 - unat x)"])
    subgoal by simp
    subgoal unfolding LI_def using ux0 um0 eq0 by (auto intro!: exI[of _ 0])
    subgoal premises p for mx t
    proof -
      obtain m x where mx: "mx = (m, x)"
        by (cases mx)
      obtain j where j: "j \<le> 31" "unat x = S + 10 + 8 * j" "unat m = C + 10 + 8 * j"
        and eq: "\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * j \<longrightarrow> wb s (C + k) = wb s (S + k)" and ts: "t = s"
        using p unfolding LI_def mx by blast
      have "\<not> x < strend"
        using p(1) unfolding mx by simp
      then have "S + 258 \<le> S + 10 + 8 * j"
        using j se by (simp add: word_less_nat_alt)
      then have j31: "j = 31"
        using j by simp
      have ux: "unat x = S + 258"
        using j j31 by simp
      have K: "\<forall>k. 3 \<le> k \<and> k < unat x - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using eq unfolding ux j31 by simp
      show ?thesis
        unfolding mx ts scp_def using K ux by simp
    qed
    subgoal premises p for f t
      using p unfolding LI_def scp_def by auto
    subgoal premises p for mx t
    proof -
      obtain m x where mx: "mx = (m, x)"
        by (cases mx)
      obtain j where j: "j \<le> 31" "unat x = S + 10 + 8 * j" "unat m = C + 10 + 8 * j"
        and eq: "\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * j \<longrightarrow> wb s (C + k) = wb s (S + k)" and ts: "t = s"
        using p unfolding LI_def mx by blast
      have "x < strend"
        using p(1) unfolding mx by simp
      then have j31: "Suc j \<le> 31"
        using j se by (simp add: word_less_nat_alt)
      define n where "n = 10 + 8 * j"
      define E where "E = (\<lambda>k. wb s (C + k) = wb s (S + k))"
      have ux: "unat x = S + n" and um: "unat m = C + n"
        using j unfolding n_def by simp_all
      have nb: "n + 8 \<le> 258" "S + 258 < 65536" "C + 258 < 65536" "10 \<le> n"
        using j31 bnd unfolding n_def by simp_all
      have eqE: "\<forall>k. 3 \<le> k \<and> k \<le> n \<longrightarrow> E k"
        using eq unfolding E_def n_def by simp
      note ext = ext_eq[OF eqE]
      have ux1: "unat (x + 1) = S + (n + 1)"
        using unat_inc[of x] ux nb by simp
      have um1: "unat (m + 1) = C + (n + 1)"
        using unat_inc[of m] um nb by simp
      have vx1: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (x + 1))"
        unfolding uint_nat ux1 by (rule v8[rule_format]) (use nb in simp)
      have vm1: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (m + 1))"
        unfolding uint_nat um1 by (rule v8[rule_format]) (use nb in simp)
      have F1: "E (n + 1)" if "heap_w8 s (window_'' s +\<^sub>p uint (x + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (m + 1))"
        using that unfolding hw_wb ux1 um1 E_def by (rule sym)
      have ux2: "unat (2 + x) = S + (n + 2)"
      proof -
        have "unat (x + 2) = unat x + 2"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um2: "unat (2 + m) = C + (n + 2)"
      proof -
        have "unat (m + 2) = unat m + 2"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (2 + x))"
        unfolding uint_nat ux2 by (rule v8[rule_format]) (use nb in simp)
      have vm2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (2 + m))"
        unfolding uint_nat um2 by (rule v8[rule_format]) (use nb in simp)
      have F2: "E (n + 2)" if "heap_w8 s (window_'' s +\<^sub>p uint (2 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (2 + m))"
        using that unfolding hw_wb ux2 um2 E_def by (rule sym)
      have ux3: "unat (3 + x) = S + (n + 3)"
      proof -
        have "unat (x + 3) = unat x + 3"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um3: "unat (3 + m) = C + (n + 3)"
      proof -
        have "unat (m + 3) = unat m + 3"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + x))"
        unfolding uint_nat ux3 by (rule v8[rule_format]) (use nb in simp)
      have vm3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + m))"
        unfolding uint_nat um3 by (rule v8[rule_format]) (use nb in simp)
      have F3: "E (n + 3)" if "heap_w8 s (window_'' s +\<^sub>p uint (3 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (3 + m))"
        using that unfolding hw_wb ux3 um3 E_def by (rule sym)
      have ux4: "unat (4 + x) = S + (n + 4)"
      proof -
        have "unat (x + 4) = unat x + 4"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um4: "unat (4 + m) = C + (n + 4)"
      proof -
        have "unat (m + 4) = unat m + 4"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + x))"
        unfolding uint_nat ux4 by (rule v8[rule_format]) (use nb in simp)
      have vm4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + m))"
        unfolding uint_nat um4 by (rule v8[rule_format]) (use nb in simp)
      have F4: "E (n + 4)" if "heap_w8 s (window_'' s +\<^sub>p uint (4 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (4 + m))"
        using that unfolding hw_wb ux4 um4 E_def by (rule sym)
      have ux5: "unat (5 + x) = S + (n + 5)"
      proof -
        have "unat (x + 5) = unat x + 5"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um5: "unat (5 + m) = C + (n + 5)"
      proof -
        have "unat (m + 5) = unat m + 5"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + x))"
        unfolding uint_nat ux5 by (rule v8[rule_format]) (use nb in simp)
      have vm5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + m))"
        unfolding uint_nat um5 by (rule v8[rule_format]) (use nb in simp)
      have F5: "E (n + 5)" if "heap_w8 s (window_'' s +\<^sub>p uint (5 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (5 + m))"
        using that unfolding hw_wb ux5 um5 E_def by (rule sym)
      have ux6: "unat (6 + x) = S + (n + 6)"
      proof -
        have "unat (x + 6) = unat x + 6"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um6: "unat (6 + m) = C + (n + 6)"
      proof -
        have "unat (m + 6) = unat m + 6"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + x))"
        unfolding uint_nat ux6 by (rule v8[rule_format]) (use nb in simp)
      have vm6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + m))"
        unfolding uint_nat um6 by (rule v8[rule_format]) (use nb in simp)
      have F6: "E (n + 6)" if "heap_w8 s (window_'' s +\<^sub>p uint (6 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (6 + m))"
        using that unfolding hw_wb ux6 um6 E_def by (rule sym)
      have ux7: "unat (7 + x) = S + (n + 7)"
      proof -
        have "unat (x + 7) = unat x + 7"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um7: "unat (7 + m) = C + (n + 7)"
      proof -
        have "unat (m + 7) = unat m + 7"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + x))"
        unfolding uint_nat ux7 by (rule v8[rule_format]) (use nb in simp)
      have vm7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + m))"
        unfolding uint_nat um7 by (rule v8[rule_format]) (use nb in simp)
      have F7: "E (n + 7)" if "heap_w8 s (window_'' s +\<^sub>p uint (7 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (7 + m))"
        using that unfolding hw_wb ux7 um7 E_def by (rule sym)
      have ux8: "unat (8 + x) = S + (n + 8)"
      proof -
        have "unat (x + 8) = unat x + 8"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have um8: "unat (8 + m) = C + (n + 8)"
      proof -
        have "unat (m + 8) = unat m + 8"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vx8: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (8 + x))"
        unfolding uint_nat ux8 by (rule v8[rule_format]) (use nb in simp)
      have vm8: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (8 + m))"
        unfolding uint_nat um8 by (rule v8[rule_format]) (use nb in simp)
      have F8: "E (n + 8)" if "heap_w8 s (window_'' s +\<^sub>p uint (8 + x)) = heap_w8 s (window_'' s +\<^sub>p uint (8 + m))"
        using that unfolding hw_wb ux8 um8 E_def by (rule sym)
      show ?thesis
        unfolding mx prod.case ts
        apply runs_to_vcg
        subgoal by (rule vm1)
        subgoal by (rule vx1)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 0 \<longrightarrow> E (n + i)"
            using TrueI by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (x + 1) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux1 E_def by auto
          show ?thesis
            unfolding LI_def using K ux1 nb by simp
        qed
        subgoal by (rule vm2)
        subgoal by (rule vx2)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 1 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (2 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux2 E_def by auto
          show ?thesis
            unfolding LI_def using K ux2 nb by simp
        qed
        subgoal by (rule vm3)
        subgoal by (rule vx3)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 2 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (3 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux3 E_def by auto
          show ?thesis
            unfolding LI_def using K ux3 nb by simp
        qed
        subgoal by (rule vm4)
        subgoal by (rule vx4)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 3 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] F3[OF q(3)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (4 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux4 E_def by auto
          show ?thesis
            unfolding LI_def using K ux4 nb by simp
        qed
        subgoal by (rule vm5)
        subgoal by (rule vx5)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 4 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] F3[OF q(3)] F4[OF q(4)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (5 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux5 E_def by auto
          show ?thesis
            unfolding LI_def using K ux5 nb by simp
        qed
        subgoal by (rule vm6)
        subgoal by (rule vx6)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 5 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] F3[OF q(3)] F4[OF q(4)] F5[OF q(5)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (6 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux6 E_def by auto
          show ?thesis
            unfolding LI_def using K ux6 nb by simp
        qed
        subgoal by (rule vm7)
        subgoal by (rule vx7)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 6 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] F3[OF q(3)] F4[OF q(4)] F5[OF q(5)] F6[OF q(6)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (7 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux7 E_def by auto
          show ?thesis
            unfolding LI_def using K ux7 nb by simp
        qed
        subgoal by (rule vm8)
        subgoal by (rule vx8)
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 7 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] F3[OF q(3)] F4[OF q(4)] F5[OF q(5)] F6[OF q(6)] F7[OF q(7)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k < unat (8 + x) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding ux8 E_def by auto
          show ?thesis
            unfolding LI_def using K ux8 nb by simp
        qed
        subgoal premises q
        proof -
          have d: "\<forall>i. 1 \<le> i \<and> i \<le> 8 \<longrightarrow> E (n + i)"
            using F1[OF q(1)] F2[OF q(2)] F3[OF q(3)] F4[OF q(4)] F5[OF q(5)] F6[OF q(6)] F7[OF q(7)] F8[OF q(8)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K: "\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * Suc j \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using ext[OF d] unfolding E_def n_def by auto
          show ?thesis
            unfolding LI_def using K ux8 um8 j31 unfolding n_def by (auto intro!: exI[of _ "Suc j"])
        qed
        subgoal using ux8 ux nb by simp
        done
    qed
    done
qed

lemma lm_scan_correct:
  fixes s :: lifted_globals and m0 x0 strend :: "32 word" and S C :: nat
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "S + 258 < 65536" "C + 258 < 65536"
    and ux: "unat x0 = S + 3" and um: "unat m0 = C + 3" and se: "unat strend = S + 258"
  shows "lm_scan strend m0 x0 \<bullet> s \<lbrace>scp s S C\<rbrace>"
proof -
  define E where "E = (\<lambda>k. wb s (C + k) = wb s (S + k))"
  define n where "n = (3::nat)"
  have nb: "n + 7 \<le> 258" "S + 258 < 65536" "C + 258 < 65536" "3 \<le> n"
    using bnd unfolding n_def by simp_all
  have ux0: "unat x0 = S + n" and um0: "unat m0 = C + n"
    using ux um unfolding n_def by simp_all
  have F0: "E n" if "heap_w8 s (window_'' s +\<^sub>p uint x0) = heap_w8 s (window_'' s +\<^sub>p uint m0)"
    using that unfolding hw_wb ux0 um0 E_def by (rule sym)
  have ext: "\<forall>k. 3 \<le> k \<and> k < n + d \<longrightarrow> E k" if "\<forall>i. i < d \<longrightarrow> E (n + i)" for d
  proof (intro allI impI)
    fix k
    assume k: "3 \<le> k \<and> k < n + d"
    have i: "k - n < d"
      using k unfolding n_def by arith
    have "E (n + (k - n))"
      by (rule that[rule_format, OF i])
    moreover have "n + (k - n) = k"
      using k unfolding n_def by simp
    ultimately show "E k"
      by simp
  qed
  have ux1: "unat (x0 + 1) = S + (n + 1)"
    using unat_inc[of x0] ux0 nb by simp
  have um1: "unat (m0 + 1) = C + (n + 1)"
    using unat_inc[of m0] um0 nb by simp
  have vx1: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (x0 + 1))"
    unfolding uint_nat ux1 by (rule v8[rule_format]) (use nb in simp)
  have vm1: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (m0 + 1))"
    unfolding uint_nat um1 by (rule v8[rule_format]) (use nb in simp)
  have F1: "E (n + 1)" if "heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1))"
    using that unfolding hw_wb ux1 um1 E_def by (rule sym)
  have ux2: "unat (2 + x0) = S + (n + 2)"
  proof -
    have "unat (x0 + 2) = unat x0 + 2"
      by (rule unat_plus_num) (use ux0 nb in simp)
    then show ?thesis
      using ux0 by (simp add: add.commute)
  qed
  have um2: "unat (2 + m0) = C + (n + 2)"
  proof -
    have "unat (m0 + 2) = unat m0 + 2"
      by (rule unat_plus_num) (use um0 nb in simp)
    then show ?thesis
      using um0 by (simp add: add.commute)
  qed
  have vx2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (2 + x0))"
    unfolding uint_nat ux2 by (rule v8[rule_format]) (use nb in simp)
  have vm2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (2 + m0))"
    unfolding uint_nat um2 by (rule v8[rule_format]) (use nb in simp)
  have F2: "E (n + 2)" if "heap_w8 s (window_'' s +\<^sub>p uint (2 + x0)) = heap_w8 s (window_'' s +\<^sub>p uint (2 + m0))"
    using that unfolding hw_wb ux2 um2 E_def by (rule sym)
  have ux3: "unat (3 + x0) = S + (n + 3)"
  proof -
    have "unat (x0 + 3) = unat x0 + 3"
      by (rule unat_plus_num) (use ux0 nb in simp)
    then show ?thesis
      using ux0 by (simp add: add.commute)
  qed
  have um3: "unat (3 + m0) = C + (n + 3)"
  proof -
    have "unat (m0 + 3) = unat m0 + 3"
      by (rule unat_plus_num) (use um0 nb in simp)
    then show ?thesis
      using um0 by (simp add: add.commute)
  qed
  have vx3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + x0))"
    unfolding uint_nat ux3 by (rule v8[rule_format]) (use nb in simp)
  have vm3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + m0))"
    unfolding uint_nat um3 by (rule v8[rule_format]) (use nb in simp)
  have F3: "E (n + 3)" if "heap_w8 s (window_'' s +\<^sub>p uint (3 + x0)) = heap_w8 s (window_'' s +\<^sub>p uint (3 + m0))"
    using that unfolding hw_wb ux3 um3 E_def by (rule sym)
  have ux4: "unat (4 + x0) = S + (n + 4)"
  proof -
    have "unat (x0 + 4) = unat x0 + 4"
      by (rule unat_plus_num) (use ux0 nb in simp)
    then show ?thesis
      using ux0 by (simp add: add.commute)
  qed
  have um4: "unat (4 + m0) = C + (n + 4)"
  proof -
    have "unat (m0 + 4) = unat m0 + 4"
      by (rule unat_plus_num) (use um0 nb in simp)
    then show ?thesis
      using um0 by (simp add: add.commute)
  qed
  have vx4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + x0))"
    unfolding uint_nat ux4 by (rule v8[rule_format]) (use nb in simp)
  have vm4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + m0))"
    unfolding uint_nat um4 by (rule v8[rule_format]) (use nb in simp)
  have F4: "E (n + 4)" if "heap_w8 s (window_'' s +\<^sub>p uint (4 + x0)) = heap_w8 s (window_'' s +\<^sub>p uint (4 + m0))"
    using that unfolding hw_wb ux4 um4 E_def by (rule sym)
  have ux5: "unat (5 + x0) = S + (n + 5)"
  proof -
    have "unat (x0 + 5) = unat x0 + 5"
      by (rule unat_plus_num) (use ux0 nb in simp)
    then show ?thesis
      using ux0 by (simp add: add.commute)
  qed
  have um5: "unat (5 + m0) = C + (n + 5)"
  proof -
    have "unat (m0 + 5) = unat m0 + 5"
      by (rule unat_plus_num) (use um0 nb in simp)
    then show ?thesis
      using um0 by (simp add: add.commute)
  qed
  have vx5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + x0))"
    unfolding uint_nat ux5 by (rule v8[rule_format]) (use nb in simp)
  have vm5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + m0))"
    unfolding uint_nat um5 by (rule v8[rule_format]) (use nb in simp)
  have F5: "E (n + 5)" if "heap_w8 s (window_'' s +\<^sub>p uint (5 + x0)) = heap_w8 s (window_'' s +\<^sub>p uint (5 + m0))"
    using that unfolding hw_wb ux5 um5 E_def by (rule sym)
  have ux6: "unat (6 + x0) = S + (n + 6)"
  proof -
    have "unat (x0 + 6) = unat x0 + 6"
      by (rule unat_plus_num) (use ux0 nb in simp)
    then show ?thesis
      using ux0 by (simp add: add.commute)
  qed
  have um6: "unat (6 + m0) = C + (n + 6)"
  proof -
    have "unat (m0 + 6) = unat m0 + 6"
      by (rule unat_plus_num) (use um0 nb in simp)
    then show ?thesis
      using um0 by (simp add: add.commute)
  qed
  have vx6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + x0))"
    unfolding uint_nat ux6 by (rule v8[rule_format]) (use nb in simp)
  have vm6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + m0))"
    unfolding uint_nat um6 by (rule v8[rule_format]) (use nb in simp)
  have F6: "E (n + 6)" if "heap_w8 s (window_'' s +\<^sub>p uint (6 + x0)) = heap_w8 s (window_'' s +\<^sub>p uint (6 + m0))"
    using that unfolding hw_wb ux6 um6 E_def by (rule sym)
  have ux7: "unat (7 + x0) = S + (n + 7)"
  proof -
    have "unat (x0 + 7) = unat x0 + 7"
      by (rule unat_plus_num) (use ux0 nb in simp)
    then show ?thesis
      using ux0 by (simp add: add.commute)
  qed
  have um7: "unat (7 + m0) = C + (n + 7)"
  proof -
    have "unat (m0 + 7) = unat m0 + 7"
      by (rule unat_plus_num) (use um0 nb in simp)
    then show ?thesis
      using um0 by (simp add: add.commute)
  qed
  have vx7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + x0))"
    unfolding uint_nat ux7 by (rule v8[rule_format]) (use nb in simp)
  have vm7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + m0))"
    unfolding uint_nat um7 by (rule v8[rule_format]) (use nb in simp)
  have F7: "E (n + 7)" if "heap_w8 s (window_'' s +\<^sub>p uint (7 + x0)) = heap_w8 s (window_'' s +\<^sub>p uint (7 + m0))"
    using that unfolding hw_wb ux7 um7 E_def by (rule sym)
  show ?thesis
    unfolding lm_scan_def
    apply runs_to_vcg
    subgoal
    proof -
      have K: "\<forall>k. 3 \<le> k \<and> k < unat x0 - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ux by auto
      show ?thesis
        unfolding scp_def using K ux nb by simp
    qed
    subgoal by (rule vm1)
    subgoal by (rule vx1)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 1 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (x0 + 1) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux1 E_def by auto
      show ?thesis
        unfolding scp_def using K ux1 nb by simp
    qed
    subgoal by (rule vm2)
    subgoal by (rule vx2)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 2 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (2 + x0) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux2 E_def by auto
      show ?thesis
        unfolding scp_def using K ux2 nb by simp
    qed
    subgoal by (rule vm3)
    subgoal by (rule vx3)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 3 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] F2[OF q(3)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (3 + x0) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux3 E_def by auto
      show ?thesis
        unfolding scp_def using K ux3 nb by simp
    qed
    subgoal by (rule vm4)
    subgoal by (rule vx4)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 4 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] F2[OF q(3)] F3[OF q(4)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (4 + x0) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux4 E_def by auto
      show ?thesis
        unfolding scp_def using K ux4 nb by simp
    qed
    subgoal by (rule vm5)
    subgoal by (rule vx5)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 5 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] F2[OF q(3)] F3[OF q(4)] F4[OF q(5)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (5 + x0) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux5 E_def by auto
      show ?thesis
        unfolding scp_def using K ux5 nb by simp
    qed
    subgoal by (rule vm6)
    subgoal by (rule vx6)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 6 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] F2[OF q(3)] F3[OF q(4)] F4[OF q(5)] F5[OF q(6)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (6 + x0) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux6 E_def by auto
      show ?thesis
        unfolding scp_def using K ux6 nb by simp
    qed
    subgoal by (rule vm7)
    subgoal by (rule vx7)
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 7 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] F2[OF q(3)] F3[OF q(4)] F4[OF q(5)] F5[OF q(6)] F6[OF q(7)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have K: "\<forall>k. 3 \<le> k \<and> k < unat (7 + x0) - S \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding ux7 E_def by auto
      show ?thesis
        unfolding scp_def using K ux7 nb by simp
    qed
    subgoal premises q
    proof -
      have d: "\<forall>i. i < 8 \<longrightarrow> E (n + i)"
        using F0[OF q(1)] F1[OF q(2)] F2[OF q(3)] F3[OF q(4)] F4[OF q(5)] F5[OF q(6)] F6[OF q(7)] F7[OF q(8)] by (auto simp: less_Suc_eq numeral_eq_Suc)
      have eq0: "\<forall>k. 3 \<le> k \<and> k \<le> 10 \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using ext[OF d] unfolding E_def n_def by auto
      show ?thesis
        by (rule lm_loop_correct[OF v8 bnd _ _ se eq0]) (use ux7 um7 in \<open>simp_all add: n_def\<close>)
    qed
    done
qed


definition ls_post :: "lifted_globals \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow>
    (int option, int \<times> 32 word \<times> 8 word \<times> 8 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ls_post s cur bl sc e e1 r t \<longleftrightarrow> (\<exists>L. 3 \<le> L \<and> L \<le> 258 \<and>
     (\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (unat cur + k) = wb s (unat sc + k)) \<and>
     (if bl < int L then t = match_start_''_update (\<lambda>_. cur) s \<and>
        (if sint (nice_match_'' s) \<le> int L then r = Exn (int L) else r = Result (int L, sc, wb s (unat sc + L), wb s (unat sc + L - 1)))
      else t = s \<and> r = Result (bl, sc, e, e1)))"

lemma lmb_scan_correct:
  fixes s :: lifted_globals and cur sc :: "32 word"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "unat sc + 258 < 65536" "unat cur + 258 < 65536"
  shows "lmb_scan (sc + 0x102) cur bl sc e e1 \<bullet> s \<lbrace>\<lambda>r t. ls_post s cur bl sc e e1 r t\<rbrace>"
proof -
  have u2: "unat (sc + 0x102) = unat sc + 258"
    by (rule unat_plus_num) (use bnd in simp)
  have s2: "sint (sc + 0x102) = int (unat sc + 258)"
    unfolding u2[symmetric] by (rule sint_small32) (use u2 bnd in simp)
  have u3s: "unat (3 + sc) = unat sc + 3"
  proof -
    have "unat (sc + 3) = unat sc + 3"
      by (rule unat_plus_num) (use bnd in simp)
    then show ?thesis
      by (simp add: add.commute)
  qed
  have u3c: "unat (3 + cur) = unat cur + 3"
  proof -
    have "unat (cur + 3) = unat cur + 3"
      by (rule unat_plus_num) (use bnd in simp)
    then show ?thesis
      by (simp add: add.commute)
  qed
  have v3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + cur))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + sc))"
    unfolding uint_nat u3s u3c by (rule v8[rule_format], use bnd in simp)+
  show ?thesis
    unfolding lmb_scan_def
    apply runs_to_vcg
    subgoal by (rule v3(1))
    subgoal by (rule v3(2))
    apply (rule runs_to_weaken[OF lm_scan_correct[OF v8 bnd u3s u3c u2]])
    apply (unfold scp_def)
    apply (timed 20 \<open>clarsimp\<close>)
    subgoal premises q for v
    proof -
      define S where "S = unat sc"
      define L where "L = unat v - S"
      have vL: "unat v = S + L" "3 \<le> L" "L \<le> 258"
        using q unfolding L_def S_def by simp_all
      have sv: "sint v = int (unat v)"
        by (rule sint_small32) (use vL bnd in \<open>simp add: S_def\<close>)
      have len: "258 - (sint (sc + 0x102) - sint v) = int L"
        unfolding s2 sv using vL unfolding S_def by simp
      have eqs: "\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (unat cur + k) = wb s (S + k)"
        using q unfolding L_def S_def by simp
      have uv1: "uint (v - 1) = int (S + L - 1)"
      proof -
        have v0: "v \<noteq> 0"
          using vL by (auto simp: unat_eq_zero[symmetric])
        have "unat (v - 1) = unat v - 1"
          by (rule unat_minus_one[OF v0])
        then show ?thesis
          using vL by (simp only: uint_nat)
      qed
      have uv: "uint v = int (S + L)"
        using vL by (simp only: uint_nat)
      have cbl: "(bl < 258 - (sint (sc + 0x102) - sint v)) \<longleftrightarrow> bl < int L"
        by (simp only: len)
      have g: "sint (sc + 0x102) - sint v \<le> 2147483906" "sint v - sint (sc + 0x102) \<le> 2147483389"
        "sint (sc + 0x102) - sint v \<le> INT_MAX"
        using s2 sv vL unfolding S_def by (simp_all add: INT_MAX_def)
      have va: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (v - 1))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint v)"
        unfolding uv1 uv by (rule v8[rule_format], use vL bnd in \<open>simp add: S_def\<close>)+
      have w1: "heap_w8 s (window_'' s +\<^sub>p uint (v - 1)) = wb s (S + L - 1)"
        unfolding uv1 wb_def ..
      have w0: "heap_w8 s (window_'' s +\<^sub>p uint v) = wb s (S + L)"
        unfolding uv wb_def ..
      have lp1: "ls_post s cur bl sc e e1 (Exn (int L)) (match_start_''_update (\<lambda>old. cur) s)"
        if "bl < int L" "sint (nice_match_'' s) \<le> int L"
        unfolding ls_post_def S_def[symmetric] using that vL eqs by (intro exI[of _ L]) simp
      have lp2: "ls_post s cur bl sc e e1 (Result (int L, sc, wb s (S + L), wb s (S + L - 1))) (match_start_''_update (\<lambda>old. cur) s)"
        if "bl < int L" "\<not> sint (nice_match_'' s) \<le> int L"
        unfolding ls_post_def S_def[symmetric] using that vL eqs by (intro exI[of _ L]) simp
      have lp3: "ls_post s cur bl sc e e1 (Result (bl, sc, e, e1)) s"
        if "\<not> bl < int L"
        unfolding ls_post_def S_def[symmetric] using that vL eqs by (intro exI[of _ L]) simp
      show ?thesis
        unfolding cbl len
        apply (insert g va w0 w1 lp1 lp2 lp3)
        apply runs_to_vcg
          apply simp_all
        done
    qed
    done
qed


lemma lmb_next_correct:
  fixes s :: lifted_globals and cl cur limit :: "32 word"
  assumes v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
  defines "c' \<equiv> UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (unat cur mod 32768)))"
  shows "lmb_next limit cl cur bl sc e e1 \<bullet> s \<lbrace>\<lambda>r t. t = s \<and>
    ((r = Exn bl \<and> c' \<le> limit) \<or> (r = Result (bl, cl - 1, c', sc, e, e1) \<and> limit < c'))\<rbrace>"
proof -
  have v: "IS_VALID(16 word) s (prev_'' s +\<^sub>p int (unat cur mod 32768))"
    by (rule v16[rule_format]) simp
  show ?thesis
    unfolding lmb_next_def uint_and7fff c'_def[symmetric]
    apply runs_to_vcg
    using v by (auto simp: c'_def not_le)
qed

definition lm_OI :: "lifted_globals \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
    (int option, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 8 word \<times> 8 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lm_OI s P r t \<longleftrightarrow> (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and>
    (\<forall>bl cl c sc e e1. r = Result (bl, cl, c, sc, e, e1) \<longrightarrow> int (unat (prev_length_'' s)) \<le> bl \<and> bl \<le> 258 \<and>
       sc = strstart_'' s \<and> e = wb s (unat (strstart_'' s) + nat bl) \<and> e1 = wb s (unat (strstart_'' s) + nat bl - 1) \<and>
       P (unat c) \<and> (int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t)) \<and>
    (\<forall>bl. r = Exn bl \<longrightarrow> int (unat (prev_length_'' s)) \<le> bl \<and> bl \<le> 258 \<and>
       (int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t))"

lemma lmb_chain_correct:
  fixes s u :: lifted_globals and P :: "nat \<Rightarrow> bool" and cm cl ms :: "32 word" and bl ret :: int
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL"
    and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and u: "u = match_start_''_update (\<lambda>_. ms) s"
    and I: "int PL \<le> bl" "bl \<le> 258" "P (unat cm)" "int PL < bl \<longrightarrow> lm_M s P bl u"
    and R: "ret \<noteq> 0 \<Longrightarrow> wb s (unat cm) = wb s S \<and> wb s (unat cm + 1) = wb s (S + 1)"
  shows "lmb_chain (lm_limit s) (strstart_'' s + 0x102) ret cl cm bl (strstart_'' s) (wb s (S + nat bl)) (wb s (S + nat bl - 1)) \<bullet> u
    \<lbrace>\<lambda>r t. lm_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
proof -
  define C where "C = unat cm"
  have cS: "C < S"
    using Pc[OF I(3)] unfolding C_def .
  have nxt: "lmb_next (lm_limit s) cl cm bl' (strstart_'' s) (wb s (S + nat bl')) (wb s (S + nat bl' - 1)) \<bullet> u'
      \<lbrace>\<lambda>r t. lm_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
    if u': "u' = match_start_''_update (\<lambda>_. ms') s" and b: "int PL \<le> bl'" "bl' \<le> 258"
      and M: "int PL < bl' \<longrightarrow> lm_M s P bl' u'"
    for u' ms' bl'
  proof -
    have v16u: "\<forall>j < 65536. IS_VALID(16 word) u' (prev_'' u' +\<^sub>p int j)"
      using v16 unfolding u' by simp
    show ?thesis
      apply (rule runs_to_weaken[OF lmb_next_correct[OF v16u]])
      using u' b M Pn[OF I(3)] unfolding lm_OI_def S_def PL_def by auto
  qed
  have v8u: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    using v8 unfolding u by simp
  have bndu: "unat (strstart_'' s) + 258 < 65536" "unat cm + 258 < 65536"
    using sS cS unfolding S_def C_def by simp_all
  have wbu: "wb u = wb s"
    unfolding u wb_def by simp
  have nmu: "nice_match_'' u = nice_match_'' s"
    unfolding u by simp
  show ?thesis
    unfolding lmb_chain_def
    apply runs_to_vcg
    subgoal premises p
    proof -
      obtain k0: "wb s (C + 0) = wb s (S + 0)" and k1: "wb s (C + 1) = wb s (S + 1)"
        using R[OF p] unfolding C_def by simp
      have mf: "\<forall>k < L. k \<noteq> 2 \<longrightarrow> wb s (C + k) = wb s (S + k)"
        if "\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (C + k) = wb s (S + k)" for L
      proof (intro allI impI)
        fix k
        assume "k < L" "k \<noteq> 2"
        then show "wb s (C + k) = wb s (S + k)"
          using that k0 k1 by (cases "k = 0"; cases "k = 1") auto
      qed
      show ?thesis
        apply (rule runs_to_weaken[OF lmb_scan_correct[OF v8u bndu]])
        subgoal premises w for r t'
        proof -
          obtain L where L: "3 \<le> L" "L \<le> 258" and eqL: "\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (C + k) = wb s (S + k)"
            and cs: "if bl < int L then t' = match_start_''_update (\<lambda>_. cm) u \<and>
                (if sint (nice_match_'' s) \<le> int L then r = Exn (int L) else r = Result (int L, strstart_'' s, wb s (S + L), wb s (S + L - 1)))
              else t' = u \<and> r = Result (bl, strstart_'' s, wb s (S + nat bl), wb s (S + nat bl - 1))"
            using w unfolding ls_post_def wbu nmu C_def[symmetric] S_def[symmetric] by blast
          have tu: "t' = match_start_''_update (\<lambda>_. cm) s" if "bl < int L"
            using cs that unfolding u by simp
          have M: "lm_M s P (int L) (match_start_''_update (\<lambda>_. cm) s)"
            using mf[OF eqL] I(3) L unfolding lm_M_def C_def S_def by simp
          show ?thesis
          proof (cases "bl < int L")
            case True
            have bL: "int PL \<le> int L"
              using True I(1) by simp
            show ?thesis
            proof (cases "sint (nice_match_'' s) \<le> int L")
              case True
              have r: "r = Exn (int L)"
                using cs \<open>bl < int L\<close> True by simp
              show ?thesis
                unfolding r lm_OI_def using tu[OF \<open>bl < int L\<close>] M L bL unfolding PL_def by auto
            next
              case False
              have r: "r = Result (int L, strstart_'' s, wb s (S + L), wb s (S + L - 1))"
                using cs \<open>bl < int L\<close> False by simp
              have "lmb_next (lm_limit s) cl cm (int L) (strstart_'' s) (wb s (S + nat (int L))) (wb s (S + nat (int L) - 1)) \<bullet> t'
                  \<lbrace>\<lambda>r t. lm_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
                by (rule nxt[OF tu[OF \<open>bl < int L\<close>]]) (use L bL M tu[OF \<open>bl < int L\<close>] in simp_all)
              then show ?thesis
                using r by simp
            qed
          next
            case False
            have r: "r = Result (bl, strstart_'' s, wb s (S + nat bl), wb s (S + nat bl - 1))" and tu': "t' = u"
              using cs False by simp_all
            have "lmb_next (lm_limit s) cl cm bl (strstart_'' s) (wb s (S + nat bl)) (wb s (S + nat bl - 1)) \<bullet> t'
                \<lbrace>\<lambda>r t. lm_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
              by (rule nxt[OF _ I(1) I(2)]) (use tu' u I(4) in simp_all)
            then show ?thesis
              using r by simp
          qed
        qed
        done
    qed
    subgoal
      using nxt[OF u I(1) I(2) I(4)] by simp
    done
qed


lemma lm_body_correct:
  fixes s u :: lifted_globals and P :: "nat \<Rightarrow> bool" and c cl sc :: "32 word" and bl :: int and e e1 :: "8 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL"
    and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and OI: "lm_OI s P (Result (bl, cl, c, sc, e, e1)) u" and cl0: "cl \<noteq> 0"
  shows "lm_body (lm_limit s) (strstart_'' s + 0x102) bl cl c sc e e1 \<bullet> u
    \<lbrace>\<lambda>r t. lm_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> ((b, t), ((bl, cl, c, sc, e, e1), u)) \<in>
      measure (\<lambda>((bl, cl, c, sc, e, e1), t :: lifted_globals). unat (cl :: 32 word)))\<rbrace>"
proof -
  obtain ms where u: "u = match_start_''_update (\<lambda>_. ms) s"
    using OI unfolding lm_OI_def by blast
  have I: "int PL \<le> bl" "bl \<le> 258" "sc = strstart_'' s" "e = wb s (S + nat bl)" "e1 = wb s (S + nat bl - 1)" "P (unat c)"
    "int PL < bl \<longrightarrow> lm_M s P bl u"
    using OI unfolding lm_OI_def S_def PL_def by simp_all
  define C where "C = unat c"
  have cS: "C < S"
    using Pc[OF I(6)] unfolding C_def .
  have nbl: "2 \<le> nat bl" "nat bl \<le> 258" "int (nat bl) = bl"
    using I(1,2) pl by simp_all
  have ucb: "unat (c + word_of_int bl) = C + nat bl"
  proof -
    have ub: "unat (word_of_int bl :: 32 word) = nat bl"
      using I(1,2) pl by (simp add: unat_of_int)
    have a: "unat c + unat (word_of_int bl :: 32 word) < 2 ^ LENGTH(32)"
      using ub cS sS nbl unfolding C_def by simp
    have "unat (c + word_of_int bl) = unat c + unat (word_of_int bl :: 32 word)"
      by (rule unat_add_lem[THEN iffD1, OF a])
    then show ?thesis
      using ub unfolding C_def by simp
  qed
  have ucb1: "unat (c + word_of_int bl - 1) = C + nat bl - 1"
  proof -
    have "c + word_of_int bl \<noteq> 0"
      using ucb nbl by (metis add_eq_0_iff_both_eq_0 not_numeral_le_zero unat_0 zero_le)
    then show ?thesis
      using unat_minus_one[of "c + word_of_int bl"] ucb by simp
  qed
  have uS1: "unat (strstart_'' s + 1) = S + 1" and uc1: "unat (c + 1) = C + 1"
    using unat_inc[of "strstart_'' s"] unat_inc[of c] sS cS unfolding S_def C_def by simp_all
  have vw: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint w)" if "unat w < 65536" for w :: "32 word"
    unfolding uint_nat by (rule v8[rule_format, OF that])
  have v6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (c + word_of_int bl))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (c + word_of_int bl - 1))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint c)"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + 1))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (c + 1))"
    by (rule vw, use ucb ucb1 uS1 uc1 cS sS nbl in \<open>simp add: S_def C_def\<close>)+
  have cl1: "unat (cl - 1) < unat cl"
    using cl0 by (simp add: unat_minus_one word_neq_0_conv[symmetric] unat_gt_0)
  have ch: "lmb_chain (lm_limit s) (strstart_'' s + 0x102) ret cl c bl (strstart_'' s) e e1 \<bullet> (match_start_''_update (\<lambda>_. ms) s)
    \<lbrace>\<lambda>r t. lm_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> ((b, t), ((bl, cl, c, strstart_'' s, e, e1), match_start_''_update (\<lambda>_. ms) s)) \<in>
      measure (\<lambda>((bl, cl, c, sc, e, e1), t :: lifted_globals). unat (cl :: 32 word)))\<rbrace>"
    if R: "ret \<noteq> 0 \<Longrightarrow> heap_w8 s (window_'' s +\<^sub>p uint c) = heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)) \<and>
      heap_w8 s (window_'' s +\<^sub>p uint (c + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1))" for ret :: int
  proof -
    have R': "ret \<noteq> 0 \<Longrightarrow> wb s (unat c) = wb s S \<and> wb s (unat c + 1) = wb s (S + 1)"
      using R unfolding hw_wb uc1 uS1 C_def S_def by simp
    show ?thesis
      unfolding I(4) I(5) S_def
      apply (rule runs_to_weaken[OF lmb_chain_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] Pc[unfolded S_def] Pn refl
            I(1)[unfolded PL_def] I(2) I(6) I(7)[unfolded u PL_def] R'[unfolded S_def]]])
      using cl1 by (auto simp: case_prod_beta)
  qed
  show ?thesis
    unfolding lm_body_def u I(3)
    apply runs_to_vcg
    subgoal by (rule v6(1))
    subgoal by (rule v6(2))
    subgoal by (rule v6(3))
    subgoal by (rule v6(4))
    subgoal by (rule v6(5))
    subgoal by (rule v6(6))
    apply (rule ch; auto split: if_split_asm)+
    done
qed

lemma chain_loop:
  fixes s u :: lifted_globals and P :: "nat \<Rightarrow> bool" and a :: "int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 8 word \<times> 8 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL"
    and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and OI: "lm_OI s P (Result a) u"
  shows "(whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) st::lifted_globals. chain_length \<noteq> 0)
     (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word).
        lm_body (lm_limit s) (strstart_'' s + 0x102) best_len chain_length cur_match scan scan_end scan_end1) a) \<bullet> u
    \<lbrace>lm_OI s P\<rbrace>"
  apply (rule runs_to_whileLoop_exn[where I = "lm_OI s P" and R = "measure (\<lambda>((bl, cl, c, sc, e, e1), t :: lifted_globals). unat (cl :: 32 word))"])
  subgoal by simp
  subgoal by (rule OI)
  subgoal premises p using p(2) .
  subgoal premises p using p .
  subgoal premises p for b t
  proof -
    obtain bl cl c sc e e1 where b: "b = (bl, cl, c, sc, e, e1)"
      by (cases b) auto
    have cl0: "cl \<noteq> 0"
      using p(1) unfolding b by simp
    show ?thesis
      unfolding b prod.case
      by (rule lm_body_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] Pc[unfolded S_def] Pn p(2)[unfolded b] cl0])
  qed
  done


definition lm_first :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> (int, lifted_globals) res_monad" where
  "lm_first limit strend ret chain_length cur_match best_len scan scan_end scan_end1 = finally (do { x \<leftarrow> lmb_chain limit strend ret chain_length cur_match best_len scan scan_end scan_end1; (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) \<leftarrow> whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) s::lifted_globals. chain_length \<noteq> 0) (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word). lm_body limit strend best_len chain_length cur_match scan scan_end scan_end1) x; return best_len })"

lemma longest_match_aligned'_split2: "longest_match_aligned' cur_match = do { chain_length::32 word \<leftarrow> gets max_chain_length_''; scan::32 word \<leftarrow> gets strstart_''; best_len::int \<leftarrow> gets (\<lambda>s::lifted_globals. sint (prev_length_'' s)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); limit::32 word \<leftarrow> gets lm_limit; strend::32 word \<leftarrow> gets (\<lambda>s::lifted_globals. strstart_'' s + (0x102::32 word)); scan_end1::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); scan_end::8 word \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); chain_length::32 word \<leftarrow> condition (\<lambda>s::lifted_globals. good_match_'' s \<le> prev_length_'' s) (return (chain_length >> (2::nat))) (return chain_length); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len)) = scan_end); guard (\<lambda>s::lifted_globals. ret \<longrightarrow> IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))); ret::bool \<leftarrow> gets (\<lambda>s::lifted_globals. ret \<and> heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1)) = scan_end1); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint cur_match) = heap_w8 s (window_'' s +\<^sub>p uint scan) then 1 else 0) }) (return 0); ret::int \<leftarrow> condition (\<lambda>s::lifted_globals. ret \<noteq> 0) (do { x::unit \<leftarrow> guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s::lifted_globals. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); gets (\<lambda>s::lifted_globals. if heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (scan + 1)) then 1 else 0) }) (return 0); lm_first limit strend ret chain_length cur_match best_len scan scan_end scan_end1 }"
  unfolding lm_first_def by (rule longest_match_aligned'_split)


definition lm_fp :: "lifted_globals \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> (unit, int) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "lm_fp s P r t \<longleftrightarrow> (\<exists>bl. r = Result bl \<and> int (unat (prev_length_'' s)) \<le> bl \<and> bl \<le> 258 \<and>
     (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and> (int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t))"

lemma lm_fin:
  fixes r :: "(int option, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 8 word \<times> 8 word) exception_or_result"
  assumes OI: "lm_OI s P r t"
  shows "(\<forall>v. r = Result v \<longrightarrow> (case v of (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) \<Rightarrow> return best_len) \<bullet> t
      \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. r = Exn v \<longrightarrow> lm_fp s P (Result v) t)\<rbrace>) \<and>
    (\<forall>e. r = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow>
      (\<forall>v. Exception e = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. Exception e = Exn v \<longrightarrow> lm_fp s P (Result v) t))"
proof -
  obtain ms where tms: "t = match_start_''_update (\<lambda>_. ms) s"
    using OI unfolding lm_OI_def by blast
  have A: "\<forall>v. r = Result v \<longrightarrow> (case v of (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) \<Rightarrow> return best_len) \<bullet> t
      \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. r = Exn v \<longrightarrow> lm_fp s P (Result v) t)\<rbrace>"
  proof (intro allI impI)
    fix v
    assume rv: "r = Result v"
    obtain bl cl c sc e e1 where v: "v = (bl, cl, c, sc, e, e1)"
      by (cases v) auto
    have I: "int (unat (prev_length_'' s)) \<le> bl" "bl \<le> 258" "int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t"
      using OI unfolding lm_OI_def rv v by simp_all
    have F: "lm_fp s P (Result bl) t"
      unfolding lm_fp_def using I tms by blast
    show "(case v of (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) \<Rightarrow> return best_len) \<bullet> t
        \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. r = Exn v \<longrightarrow> lm_fp s P (Result v) t)\<rbrace>"
      unfolding v prod.case
      apply runs_to_vcg
      using F by simp
  qed
  have B: "\<forall>e. r = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow>
      (\<forall>v. Exception e = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. Exception e = Exn v \<longrightarrow> lm_fp s P (Result v) t)"
  proof (intro allI impI)
    fix e
    assume re: "r = Exception e" and ed: "e \<noteq> default"
    obtain x where e: "e = Some x"
      using ed by (cases e) (auto simp: default_option_def)
    have rx: "r = Exn x"
      unfolding re e Exn_def by simp
    have I: "int (unat (prev_length_'' s)) \<le> x" "x \<le> 258" "int (unat (prev_length_'' s)) < x \<longrightarrow> lm_M s P x t"
      using OI unfolding lm_OI_def rx by simp_all
    have F: "lm_fp s P (Result x) t"
      unfolding lm_fp_def using I tms by blast
    show "(\<forall>v. Exception e = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. Exception e = Exn v \<longrightarrow> lm_fp s P (Result v) t)"
      using F unfolding e by (auto simp: Exn_def default_option_def)
  qed
  show ?thesis
    by (rule conjI[OF A B])
qed

lemma lm_first_correct:
  fixes s :: lifted_globals and P :: "nat \<Rightarrow> bool" and cur cl :: "32 word" and ret :: int
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL" "PL \<le> 258"
    and P0: "P (unat cur)" and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and R: "ret \<noteq> 0 \<Longrightarrow> heap_w8 s (window_'' s +\<^sub>p uint cur) = heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)) \<and>
      heap_w8 s (window_'' s +\<^sub>p uint (cur + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1))"
  shows "lm_first (lm_limit s) (strstart_'' s + 0x102) ret cl cur (int PL) (strstart_'' s) (wb s (S + PL)) (wb s (S + PL - 1)) \<bullet> s
    \<lbrace>lm_fp s P\<rbrace>"
proof -
  have cS: "unat cur < S"
    by (rule Pc[OF P0])
  have uS1: "unat (strstart_'' s + 1) = S + 1" and uc1: "unat (cur + 1) = unat cur + 1"
    using unat_inc[of "strstart_'' s"] unat_inc[of cur] sS cS unfolding S_def by simp_all
  have R': "ret \<noteq> 0 \<Longrightarrow> wb s (unat cur) = wb s S \<and> wb s (unat cur + 1) = wb s (S + 1)"
    using R unfolding hw_wb uc1 uS1 S_def by simp
  have ul: "uint (prev_length_'' s) \<le> 258"
    using pl unfolding uint_nat PL_def by linarith
  have upd: "match_start_''_update (\<lambda>_. match_start_'' s) s = s"
    by simp
  note A0 = lmb_chain_correct[where s = s and u = "match_start_''_update (\<lambda>_. match_start_'' s) s" and ms = "match_start_'' s"
      and bl = "int PL" and cm = cur and ret = ret and cl = cl and P = P,
      OF v8 v16 sS[unfolded S_def] pl(1)[unfolded PL_def] Pc[unfolded S_def] Pn refl]
  have A: "lmb_chain (lm_limit s) (strstart_'' s + 0x102) ret cl cur (int PL) (strstart_'' s) (wb s (S + PL)) (wb s (S + PL - 1)) \<bullet> s
      \<lbrace>\<lambda>r t. lm_OI s P r t\<rbrace>"
    unfolding S_def
    apply (rule runs_to_weaken[OF A0[unfolded upd nat_int]])
    using P0 R' pl ul by (simp_all add: PL_def S_def)
  have L: "(whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word) st::lifted_globals. chain_length \<noteq> 0)
     (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::8 word, scan_end1::8 word).
        lm_body (lm_limit s) (strstart_'' s + 0x102) best_len chain_length cur_match scan scan_end scan_end1) a) \<bullet> u
    \<lbrace>lm_OI s P\<rbrace>" if "lm_OI s P (Result a) u" for a u
    by (rule chain_loop[OF v8 v16 sS[unfolded S_def] pl(1)[unfolded PL_def] Pc[unfolded S_def] Pn that])
  show ?thesis
    unfolding lm_first_def
    apply (rule runs_to_finally)
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF A])
    apply (intro conjI allI impI)
    subgoal premises p for r t v
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF L])
      subgoal using p by simp
      subgoal premises q for r' t'
        using lm_fin[OF q] by blast
      done
    subgoal premises p
      using lm_fin[OF p(1)] p by blast
    subgoal premises p
      using lm_fin[OF p(1)] p by blast
    done
qed


theorem longest_match_aligned'_correct:
  fixes s :: lifted_globals and P :: "nat \<Rightarrow> bool" and cur :: "32 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL" "PL \<le> 258"
    and P0: "P (unat cur)" and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
  shows "longest_match_aligned' cur \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>bl. r = Result bl \<and> int PL \<le> bl \<and> bl \<le> 258 \<and> (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and>
      (int PL < bl \<longrightarrow> lm_M s P bl t)\<rbrace>"
proof -
  have cS: "unat cur < S"
    by (rule Pc[OF P0])
  have sp: "sint (prev_length_'' s) = int PL"
    unfolding PL_def by (rule sint_small32) (use pl in \<open>simp add: PL_def\<close>)
  have uSP: "unat (strstart_'' s + prev_length_'' s) = S + PL"
    using sS pl unfolding S_def PL_def by (simp add: unat_add_lem[symmetric])
  have uCP: "unat (cur + prev_length_'' s) = unat cur + PL"
    using sS pl cS unfolding S_def PL_def by (simp add: unat_add_lem[symmetric])
  have uSP1: "unat (strstart_'' s + prev_length_'' s - 1) = S + PL - 1"
  proof -
    have "strstart_'' s + prev_length_'' s \<noteq> 0"
      using uSP pl by (metis add_eq_0_iff_both_eq_0 not_numeral_le_zero unat_0 zero_le)
    then show ?thesis
      using unat_minus_one[of "strstart_'' s + prev_length_'' s"] uSP by simp
  qed
  have uCP1: "unat (cur + prev_length_'' s - 1) = unat cur + PL - 1"
  proof -
    have "cur + prev_length_'' s \<noteq> 0"
      using uCP pl by (metis add_eq_0_iff_both_eq_0 not_numeral_le_zero unat_0 zero_le)
    then show ?thesis
      using unat_minus_one[of "cur + prev_length_'' s"] uCP by simp
  qed
  have uS1: "unat (strstart_'' s + 1) = S + 1" and uc1: "unat (cur + 1) = unat cur + 1"
    using unat_inc[of "strstart_'' s"] unat_inc[of cur] sS cS unfolding S_def by simp_all
  have vw: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint w)" if "unat w < 65536" for w :: "32 word"
    unfolding uint_nat by (rule v8[rule_format, OF that])
  have vs: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + prev_length_'' s - 1))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + prev_length_'' s))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur + prev_length_'' s))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur + prev_length_'' s - 1))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur)"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (strstart_'' s + 1))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur + 1))"
    by (rule vw, use uSP uSP1 uCP uCP1 uS1 uc1 cS sS pl in \<open>simp add: S_def\<close>)+
  have F: "lm_first (lm_limit s) (strstart_'' s + 0x102) ret cl cur (sint (prev_length_'' s)) (strstart_'' s)
      (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + prev_length_'' s)))
      (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + prev_length_'' s - 1))) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>bl. r = Result bl \<and> int PL \<le> bl \<and> bl \<le> 258 \<and> (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and>
      (int PL < bl \<longrightarrow> lm_M s P bl t)\<rbrace>"
    if R: "ret \<noteq> 0 \<Longrightarrow> heap_w8 s (window_'' s +\<^sub>p uint cur) = heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s)) \<and>
      heap_w8 s (window_'' s +\<^sub>p uint (cur + 1)) = heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1))" for ret :: int and cl :: "32 word"
    unfolding sp hw_wb uSP uSP1
    apply (rule runs_to_weaken[OF lm_first_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] P0 Pc[unfolded S_def] Pn R,
          folded S_def PL_def]])
    unfolding lm_fp_def PL_def by simp
  show ?thesis
    unfolding longest_match_aligned'_split2
    apply runs_to_vcg
                         apply (simp_all only: vs)
           apply (rule F; auto)+
    done
qed

end

end
