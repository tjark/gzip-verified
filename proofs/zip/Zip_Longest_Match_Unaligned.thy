theory Zip_Longest_Match_Unaligned
  imports Zip_Longest_Match
begin

section \<open>\<open>longest_match_unaligned\<close> and \<open>longest_match\<close>\<close>

text \<open>
  The variant of \<open>longest_match\<close> that Gzip compiles with \<open>UNALIGNED_OK\<close> compares two bytes
  of the window at a time, as 16-bit values (\<open>USH_AT\<close>, change T13 in \<^file>\<open>../../code/gzip_core.c\<close>).
  Its proof follows that of \<open>longest_match_aligned\<close>: \<open>ush2_eq\<close> reduces the comparison of two such
  values to the comparison of both bytes, and the result satisfies the same specification.
  \<open>longest_match\<close> calls one of the two variants, as the variable \<open>unaligned_ok\<close> selects (T17).
\<close>

context zip_pre
begin

definition ua_loop :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (32 word \<times> 32 word, lifted_globals) res_monad" where
  "ua_loop strend match scan = finally (whileLoop (\<lambda>(match, scan) s. scan < strend) (\<lambda>(match, scan). do { scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (throw (match, scan)) skip; scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (throw (match, scan)) skip; scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (throw (match, scan)) skip; scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (throw (match, scan)) skip; return (match, scan) }) (match, scan))"

definition ua_scan :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> (32 word \<times> 32 word, lifted_globals) res_monad" where
  "ua_scan strend match scan = condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (return (match, scan)) (do { scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (return (match, scan)) (do { scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (return (match, scan)) (do { scan \<leftarrow> return (scan + 2); match \<leftarrow> return (match + 2); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); condition (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8)) \<noteq> SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) << 8))) (return (match, scan)) (ua_loop strend match scan) }) }) })"

definition uab_tail :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> (int, int \<times> 32 word \<times> 16 word, lifted_globals) exn_monad" where
  "uab_tail strend cur_match best_len scan scan_end = do { liftE (do { guard (\<lambda>_. sint strend - sint scan \<le> 2147483905); guard (\<lambda>_. sint scan - sint strend \<le> 2147483390); guard (\<lambda>_. sint strend - sint scan \<le> INT_MAX) }); len \<leftarrow> return (257 - (sint strend - sint scan)); scan \<leftarrow> return (strend - 0x101); (best_len, scan_end) \<leftarrow> condition (\<lambda>s. best_len < len) (do { modify (match_start_''_update (\<lambda>old. cur_match)); condition (\<lambda>s. sint (nice_match_'' s) \<le> len) (throw len) skip; liftE (do { x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int len))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int len))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int len - 1))); scan_end \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int len - 1))) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int len))) << 8))); return (len, scan_end) }) }) (return (best_len, scan_end)); return (best_len, scan, scan_end) }"

definition uab_scan :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> (int, int \<times> 32 word \<times> 16 word, lifted_globals) exn_monad" where
  "uab_scan strend cur_match best_len scan scan_end = do { scan \<leftarrow> return (3 + scan); match \<leftarrow> return (3 + cur_match); liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (match + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); (match, scan) \<leftarrow> liftE (ua_scan strend match scan); liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint match)); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)) }); scan \<leftarrow> liftE (condition (\<lambda>s. heap_w8 s (window_'' s +\<^sub>p uint scan) = heap_w8 s (window_'' s +\<^sub>p uint match)) (return (scan + 1)) (return scan)); uab_tail strend cur_match best_len scan scan_end }"

definition uab_next :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> (int, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 16 word, lifted_globals) exn_monad" where
  "uab_next limit chain_length cur_match best_len scan scan_end = do { guard (\<lambda>s. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint (cur_match && 0x7FFF))); cur_match \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint (cur_match && 0x7FFF)))); when (cur_match \<le> limit) (throw best_len); return (best_len, chain_length - 1, cur_match, scan, scan_end) }"

definition uab_chain :: "32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> (int, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 16 word, lifted_globals) exn_monad" where
  "uab_chain limit strend ret chain_length cur_match best_len scan scan_end = do { (best_len, scan, scan_end) \<leftarrow> condition (\<lambda>s. ret \<noteq> 0) (uab_scan strend cur_match best_len scan scan_end) (return (best_len, scan, scan_end)); uab_next limit chain_length cur_match best_len scan scan_end }"

definition ua_body :: "32 word \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> (int, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 16 word, lifted_globals) exn_monad" where
  "ua_body limit strend scan_start best_len chain_length cur_match scan scan_end = do { liftE (do { guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))) }); ret \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))) << 8)) = scan_end); ret \<leftarrow> liftE (condition (\<lambda>s. ret) (do { x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s. if SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint cur_match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1))) << 8)) = scan_start then 1 else 0) }) (return 0)); uab_chain limit strend ret chain_length cur_match best_len scan scan_end }"

lemma longest_match_unaligned'_split0: "longest_match_unaligned' cur_match = do { chain_length \<leftarrow> gets max_chain_length_''; scan \<leftarrow> gets strstart_''; best_len \<leftarrow> gets (\<lambda>s. sint (prev_length_'' s)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); limit \<leftarrow> gets lm_limit; strend \<leftarrow> gets (\<lambda>s. 0x101 + strstart_'' s); scan_start \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8))); scan_end \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))) << 8))); chain_length \<leftarrow> condition (\<lambda>s. good_match_'' s \<le> prev_length_'' s) (return (chain_length >> 2)) (return chain_length); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))); ret \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))) << 8)) = scan_end); ret::int \<leftarrow> condition (\<lambda>s. ret) (do { x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s. if SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint cur_match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1))) << 8)) = scan_start then 1 else 0) }) (return 0); finally (do { (best_len, scan, scan_end) \<leftarrow> condition (\<lambda>s. ret \<noteq> 0) (uab_scan strend cur_match best_len scan scan_end) (return (best_len, scan, scan_end)); guard (\<lambda>s. IS_VALID(16 word) s (prev_'' s +\<^sub>p uint (cur_match && 0x7FFF))); cur_match \<leftarrow> gets (\<lambda>s. UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p uint (cur_match && 0x7FFF)))); when (cur_match \<le> limit) (throw best_len); (best_len, chain_length, cur_match, scan, scan_end) \<leftarrow> whileLoop (\<lambda>(best_len, chain_length, cur_match, scan, scan_end) s. chain_length \<noteq> 0) (\<lambda>(best_len, chain_length, cur_match, scan, scan_end). ua_body limit strend scan_start best_len chain_length cur_match scan scan_end) (best_len, chain_length - 1, cur_match, scan, scan_end); return best_len }) }"
  unfolding longest_match_unaligned'_def ua_body_def uab_chain_def uab_next_def uab_scan_def uab_tail_def ua_scan_def ua_loop_def lm_limit_def by (rule refl)

definition ua_first :: "32 word \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow> (int, lifted_globals) res_monad" where
  "ua_first limit strend scan_start ret chain_length cur_match best_len scan scan_end = finally (do { x \<leftarrow> uab_chain limit strend ret chain_length cur_match best_len scan scan_end; (best_len, chain_length, cur_match, scan, scan_end) \<leftarrow> whileLoop (\<lambda>(best_len, chain_length, cur_match, scan, scan_end) s. chain_length \<noteq> 0) (\<lambda>(best_len, chain_length, cur_match, scan, scan_end). ua_body limit strend scan_start best_len chain_length cur_match scan scan_end) x; return best_len })"

lemma longest_match_unaligned'_split: "longest_match_unaligned' cur_match = do { chain_length \<leftarrow> gets max_chain_length_''; scan \<leftarrow> gets strstart_''; best_len \<leftarrow> gets (\<lambda>s. sint (prev_length_'' s)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) < 8388608); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint scan)); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))); limit \<leftarrow> gets lm_limit; strend \<leftarrow> gets (\<lambda>s. 0x101 + strstart_'' s); scan_start \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint scan)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + 1))) << 8))); scan_end \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len - 1))) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (scan + word_of_int best_len))) << 8))); chain_length \<leftarrow> condition (\<lambda>s. good_match_'' s \<le> prev_length_'' s) (return (chain_length >> 2)) (return chain_length); x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))); ret \<leftarrow> gets (\<lambda>s. SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len - 1))) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + word_of_int best_len))) << 8)) = scan_end); ret::int \<leftarrow> condition (\<lambda>s. ret) (do { x \<leftarrow> guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint (cur_match + 1))); x \<leftarrow> guard (\<lambda>s. unat (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1))) < 8388608); guard (\<lambda>s. IS_VALID(8 word) s (window_'' s +\<^sub>p uint cur_match)); gets (\<lambda>s. if SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint cur_match)) || (UCAST(8 \<rightarrow> 32 signed) (heap_w8 s (window_'' s +\<^sub>p uint (cur_match + 1))) << 8)) = scan_start then 1 else 0) }) (return 0); ua_first limit strend scan_start ret chain_length cur_match best_len scan scan_end }"
  unfolding ua_first_def longest_match_unaligned'_split0 uab_chain_def uab_next_def by (simp only: split_def bind_assoc return_bind)


definition ush2 :: "8 word \<Rightarrow> 8 word \<Rightarrow> 16 word" where
  "ush2 a b = SCAST(32 signed \<rightarrow> 16) (UCAST(8 \<rightarrow> 32 signed) a || (UCAST(8 \<rightarrow> 32 signed) b << 8))"

lemma ush2_lo: "UCAST(16 \<rightarrow> 8) (ush2 a b) = a"
  unfolding ush2_def by (rule bit_word_eqI) (auto simp: bit_simps)

lemma ush2_hi: "UCAST(16 \<rightarrow> 8) (ush2 a b >> 8) = b"
  unfolding ush2_def by (rule bit_word_eqI) (auto simp: bit_simps dest: bit_imp_le_length)

lemma ush2_eq: "ush2 a b = ush2 c d \<longleftrightarrow> a = c \<and> b = d"
  by (metis ush2_lo ush2_hi)

lemma u8_small: "unat (w :: 8 word) < 8388608"
  using unat_lt2p[of w] by simp

definition uw :: "lifted_globals \<Rightarrow> nat \<Rightarrow> 16 word" where
  "uw s i = ush2 (wb s i) (wb s (i + 1))"

definition uscp :: "lifted_globals \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> ('e::default, 32 word \<times> 32 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "uscp s S C r t \<longleftrightarrow> t = s \<and> (\<exists>m x ofs. r = Result (m, x) \<and> 3 \<le> ofs \<and> ofs \<le> 257 \<and> unat x = S + ofs \<and> unat m = C + ofs \<and>
     (\<forall>k. 3 \<le> k \<and> k < ofs \<longrightarrow> wb s (C + k) = wb s (S + k)))"

lemma ext_eq2:
  fixes n d :: nat and E :: "nat \<Rightarrow> bool"
  assumes eqE: "\<forall>k. 3 \<le> k \<and> k \<le> n + 1 \<longrightarrow> E k" and d: "\<forall>i. 2 \<le> i \<and> i \<le> d \<longrightarrow> E (n + i)" and d1: "1 \<le> d"
  shows "\<forall>k. 3 \<le> k \<and> k \<le> n + d \<longrightarrow> E k"
proof (intro allI impI)
  fix k
  assume k: "3 \<le> k \<and> k \<le> n + d"
  show "E k"
  proof (cases "k \<le> n + 1")
    case True
    then show ?thesis
      using eqE k by simp
  next
    case False
    have i: "2 \<le> k - n \<and> k - n \<le> d"
      using k False by arith
    have "E (n + (k - n))"
      by (rule d[rule_format, OF i])
    moreover have "n + (k - n) = k"
      using False by simp
    ultimately show ?thesis
      by simp
  qed
qed

lemma ua_loop_correct:
  fixes s :: lifted_globals and m0 x0 strend :: "32 word" and S C :: nat
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "S + 258 < 65536" "C + 258 < 65536"
    and ux0: "unat x0 = S + 9" and um0: "unat m0 = C + 9" and se: "unat strend = S + 257"
    and eq0: "\<forall>k. 3 \<le> k \<and> k \<le> 10 \<longrightarrow> wb s (C + k) = wb s (S + k)"
  shows "ua_loop strend m0 x0 \<bullet> s \<lbrace>uscp s S C\<rbrace>"
proof -
  define LI where "LI = (\<lambda>(r :: ((32 word \<times> 32 word) option, 32 word \<times> 32 word) exception_or_result) (t :: lifted_globals). t = s \<and>
    (\<forall>m x. r = Result (m, x) \<longrightarrow> (\<exists>j \<le> 31. unat x = S + 9 + 8 * j \<and> unat m = C + 9 + 8 * j \<and>
        (\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * j \<longrightarrow> wb s (C + k) = wb s (S + k)))) \<and>
    (\<forall>m x. r = Exn (m, x) \<longrightarrow> (\<exists>ofs. 3 \<le> ofs \<and> ofs \<le> 257 \<and> unat x = S + ofs \<and> unat m = C + ofs \<and>
        (\<forall>k. 3 \<le> k \<and> k < ofs \<longrightarrow> wb s (C + k) = wb s (S + k)))))"
  show ?thesis
    unfolding ua_loop_def ush2_def[symmetric]
    apply runs_to_vcg
    apply (rule runs_to_whileLoop_exn[where I = LI and R = "measure (\<lambda>((m :: 32 word, x :: 32 word), t :: lifted_globals). 65536 - unat x)"])
    subgoal by simp
    subgoal unfolding LI_def using ux0 um0 eq0 by (auto intro!: exI[of _ 0])
    subgoal premises p for mx t
    proof -
      obtain m x where mx: "mx = (m, x)"
        by (cases mx)
      obtain j where j: "j \<le> 31" "unat x = S + 9 + 8 * j" "unat m = C + 9 + 8 * j"
        and eq: "\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * j \<longrightarrow> wb s (C + k) = wb s (S + k)" and ts: "t = s"
        using p unfolding LI_def mx by blast
      have "\<not> x < strend"
        using p(1) unfolding mx by simp
      then have "S + 257 \<le> S + 9 + 8 * j"
        using j se by (simp add: word_less_nat_alt)
      then have j31: "j = 31"
        using j by simp
      have K: "\<forall>k. 3 \<le> k \<and> k < 257 \<longrightarrow> wb s (C + k) = wb s (S + k)"
        using eq unfolding j31 by simp
      show ?thesis
        unfolding mx ts uscp_def using K j j31 by (auto intro!: exI[of _ 257])
    qed
    subgoal premises p for f t
    proof -
      obtain m x where f: "f = (m, x)"
        by (cases f)
      show ?thesis
        using p unfolding LI_def uscp_def f by auto
    qed
    subgoal premises p for mx t
    proof -
      obtain m x where mx: "mx = (m, x)"
        by (cases mx)
      obtain j where j: "j \<le> 31" "unat x = S + 9 + 8 * j" "unat m = C + 9 + 8 * j"
        and eq: "\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * j \<longrightarrow> wb s (C + k) = wb s (S + k)" and ts: "t = s"
        using p unfolding LI_def mx by blast
      have "x < strend"
        using p(1) unfolding mx by simp
      then have j30: "Suc j \<le> 31"
        using j se by (simp add: word_less_nat_alt)
      define n where "n = 9 + 8 * j"
      define E where "E = (\<lambda>k. wb s (C + k) = wb s (S + k))"
      have ux: "unat x = S + n" and um: "unat m = C + n"
        using j unfolding n_def by simp_all
      have nb: "n + 9 \<le> 258" "S + 258 < 65536" "C + 258 < 65536" "9 \<le> n"
        using j30 bnd unfolding n_def by simp_all
      have eqE: "\<forall>k. 3 \<le> k \<and> k \<le> n + 1 \<longrightarrow> E k"
        using eq unfolding E_def n_def by simp
      have ux2: "unat (x + 2) = S + (n + 2)"
      proof -
        have "unat (x + 2) = unat x + 2"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by simp
      qed
      have vx2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (x + 2))"
        unfolding uint_nat ux2 by (rule v8[rule_format]) (use nb in simp)
      have ux3: "unat (3 + x) = S + (n + 3)"
      proof -
        have "unat (x + 3) = unat x + 3"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + x))"
        unfolding uint_nat ux3 by (rule v8[rule_format]) (use nb in simp)
      have ux4: "unat (4 + x) = S + (n + 4)"
      proof -
        have "unat (x + 4) = unat x + 4"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + x))"
        unfolding uint_nat ux4 by (rule v8[rule_format]) (use nb in simp)
      have ux5: "unat (5 + x) = S + (n + 5)"
      proof -
        have "unat (x + 5) = unat x + 5"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + x))"
        unfolding uint_nat ux5 by (rule v8[rule_format]) (use nb in simp)
      have ux6: "unat (6 + x) = S + (n + 6)"
      proof -
        have "unat (x + 6) = unat x + 6"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + x))"
        unfolding uint_nat ux6 by (rule v8[rule_format]) (use nb in simp)
      have ux7: "unat (7 + x) = S + (n + 7)"
      proof -
        have "unat (x + 7) = unat x + 7"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + x))"
        unfolding uint_nat ux7 by (rule v8[rule_format]) (use nb in simp)
      have ux8: "unat (8 + x) = S + (n + 8)"
      proof -
        have "unat (x + 8) = unat x + 8"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx8: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (8 + x))"
        unfolding uint_nat ux8 by (rule v8[rule_format]) (use nb in simp)
      have ux9: "unat (9 + x) = S + (n + 9)"
      proof -
        have "unat (x + 9) = unat x + 9"
          by (rule unat_plus_num) (use ux nb in simp)
        then show ?thesis
          using ux by (simp add: add.commute)
      qed
      have vx9: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (9 + x))"
        unfolding uint_nat ux9 by (rule v8[rule_format]) (use nb in simp)
      have um2: "unat (m + 2) = C + (n + 2)"
      proof -
        have "unat (m + 2) = unat m + 2"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by simp
      qed
      have vm2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (m + 2))"
        unfolding uint_nat um2 by (rule v8[rule_format]) (use nb in simp)
      have um3: "unat (3 + m) = C + (n + 3)"
      proof -
        have "unat (m + 3) = unat m + 3"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + m))"
        unfolding uint_nat um3 by (rule v8[rule_format]) (use nb in simp)
      have um4: "unat (4 + m) = C + (n + 4)"
      proof -
        have "unat (m + 4) = unat m + 4"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + m))"
        unfolding uint_nat um4 by (rule v8[rule_format]) (use nb in simp)
      have um5: "unat (5 + m) = C + (n + 5)"
      proof -
        have "unat (m + 5) = unat m + 5"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + m))"
        unfolding uint_nat um5 by (rule v8[rule_format]) (use nb in simp)
      have um6: "unat (6 + m) = C + (n + 6)"
      proof -
        have "unat (m + 6) = unat m + 6"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + m))"
        unfolding uint_nat um6 by (rule v8[rule_format]) (use nb in simp)
      have um7: "unat (7 + m) = C + (n + 7)"
      proof -
        have "unat (m + 7) = unat m + 7"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + m))"
        unfolding uint_nat um7 by (rule v8[rule_format]) (use nb in simp)
      have um8: "unat (8 + m) = C + (n + 8)"
      proof -
        have "unat (m + 8) = unat m + 8"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm8: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (8 + m))"
        unfolding uint_nat um8 by (rule v8[rule_format]) (use nb in simp)
      have um9: "unat (9 + m) = C + (n + 9)"
      proof -
        have "unat (m + 9) = unat m + 9"
          by (rule unat_plus_num) (use um nb in simp)
        then show ?thesis
          using um by (simp add: add.commute)
      qed
      have vm9: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (9 + m))"
        unfolding uint_nat um9 by (rule v8[rule_format]) (use nb in simp)
      have P1: "E (n + 2) \<and> E (n + 3)"
        if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x))) =
            ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m)))"
        using that unfolding hw_wb ux2 ux3 um2 um3 ush2_eq E_def by simp
      have P2: "E (n + 4) \<and> E (n + 5)"
        if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + x))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + x))) =
            ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + m))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + m)))"
        using that unfolding hw_wb ux4 ux5 um4 um5 ush2_eq E_def by simp
      have P3: "E (n + 6) \<and> E (n + 7)"
        if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (6 + x))) (heap_w8 s (window_'' s +\<^sub>p uint (7 + x))) =
            ush2 (heap_w8 s (window_'' s +\<^sub>p uint (6 + m))) (heap_w8 s (window_'' s +\<^sub>p uint (7 + m)))"
        using that unfolding hw_wb ux6 ux7 um6 um7 ush2_eq E_def by simp
      have P4: "E (n + 8) \<and> E (n + 9)"
        if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (8 + x))) (heap_w8 s (window_'' s +\<^sub>p uint (9 + x))) =
            ush2 (heap_w8 s (window_'' s +\<^sub>p uint (8 + m))) (heap_w8 s (window_'' s +\<^sub>p uint (9 + m)))"
        using that unfolding hw_wb ux8 ux9 um8 um9 ush2_eq E_def by simp
      show ?thesis
        unfolding mx prod.case ts
        apply runs_to_vcg
        apply (all \<open>(rule vx2 vm2 vx3 vm3 vx4 vm4 vx5 vm5 vx6 vm6 vx7 vm7 vx8 vm8 vx9 vm9 u8_small)?\<close>)
        subgoal premises q
        proof -
          have d: "\<forall>i. 2 \<le> i \<and> i \<le> 1 \<longrightarrow> E (n + i)"
            by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K0: "\<forall>k. 3 \<le> k \<and> k \<le> n + 1 \<longrightarrow> E k"
            by (rule ext_eq2[OF eqE d]) simp
          have K: "\<forall>k. 3 \<le> k \<and> k < n + 2 \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using K0 unfolding E_def by auto
          show ?thesis
            unfolding LI_def using K ux2 um2 nb by (auto intro!: exI[of _ "n + 2"])
        qed
        subgoal premises q
        proof -
          have d: "\<forall>i. 2 \<le> i \<and> i \<le> 3 \<longrightarrow> E (n + i)"
            using P1[OF q(1)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K0: "\<forall>k. 3 \<le> k \<and> k \<le> n + 3 \<longrightarrow> E k"
            by (rule ext_eq2[OF eqE d]) simp
          have K: "\<forall>k. 3 \<le> k \<and> k < n + 4 \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using K0 unfolding E_def by auto
          show ?thesis
            unfolding LI_def using K ux4 um4 nb by (auto intro!: exI[of _ "n + 4"])
        qed
        subgoal premises q
        proof -
          have d: "\<forall>i. 2 \<le> i \<and> i \<le> 5 \<longrightarrow> E (n + i)"
            using P1[OF q(1)] P2[OF q(2)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K0: "\<forall>k. 3 \<le> k \<and> k \<le> n + 5 \<longrightarrow> E k"
            by (rule ext_eq2[OF eqE d]) simp
          have K: "\<forall>k. 3 \<le> k \<and> k < n + 6 \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using K0 unfolding E_def by auto
          show ?thesis
            unfolding LI_def using K ux6 um6 nb by (auto intro!: exI[of _ "n + 6"])
        qed
        subgoal premises q
        proof -
          have d: "\<forall>i. 2 \<le> i \<and> i \<le> 7 \<longrightarrow> E (n + i)"
            using P1[OF q(1)] P2[OF q(2)] P3[OF q(3)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K0: "\<forall>k. 3 \<le> k \<and> k \<le> n + 7 \<longrightarrow> E k"
            by (rule ext_eq2[OF eqE d]) simp
          have K: "\<forall>k. 3 \<le> k \<and> k < n + 8 \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using K0 unfolding E_def by auto
          show ?thesis
            unfolding LI_def using K ux8 um8 nb by (auto intro!: exI[of _ "n + 8"])
        qed
        subgoal premises q
        proof -
          have d: "\<forall>i. 2 \<le> i \<and> i \<le> 9 \<longrightarrow> E (n + i)"
            using P1[OF q(1)] P2[OF q(2)] P3[OF q(3)] P4[OF q(4)] by (auto simp: le_Suc_eq numeral_eq_Suc)
          have K0: "\<forall>k. 3 \<le> k \<and> k \<le> n + 9 \<longrightarrow> E k"
            by (rule ext_eq2[OF eqE d]) simp
          have K: "\<forall>k. 3 \<le> k \<and> k \<le> 10 + 8 * Suc j \<longrightarrow> wb s (C + k) = wb s (S + k)"
            using K0 unfolding E_def n_def by auto
          show ?thesis
            unfolding LI_def using K ux8 um8 j30 unfolding n_def by (auto intro!: exI[of _ "Suc j"])
        qed
        subgoal using ux8 ux nb by simp
        done
    qed
    done
qed

lemma ext3:
  fixes d :: nat and E :: "nat \<Rightarrow> bool"
  assumes "\<forall>i. i < d \<longrightarrow> E (3 + i)"
  shows "\<forall>k. 3 \<le> k \<and> k < 3 + d \<longrightarrow> E k"
proof (intro allI impI)
  fix k
  assume k: "3 \<le> k \<and> k < 3 + d"
  have i: "k - 3 < d"
    using k by arith
  have "E (3 + (k - 3))"
    by (rule assms[rule_format, OF i])
  moreover have "3 + (k - 3) = k"
    using k by arith
  ultimately show "E k"
    by simp
qed

lemma ua_scan_correct:
  fixes s :: lifted_globals and m0 x0 strend :: "32 word" and S C :: nat
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "S + 258 < 65536" "C + 258 < 65536"
    and ux: "unat x0 = S + 3" and um: "unat m0 = C + 3" and se: "unat strend = S + 257"
  shows "ua_scan strend m0 x0 \<bullet> s \<lbrace>uscp s S C\<rbrace>"
proof -
  define E where "E = (\<lambda>k. wb s (C + k) = wb s (S + k))"
  define n where "n = (3::nat)"
  have nb: "n + 7 \<le> 258" "S + 258 < 65536" "C + 258 < 65536" "3 \<le> n"
    using bnd unfolding n_def by simp_all
  have ux0: "unat x0 = S + n" and um0: "unat m0 = C + n"
    using ux um unfolding n_def by simp_all
      have ux0_1: "unat (x0 + 1) = S + (n + 1)"
        using unat_inc[of x0] ux0 nb by simp
      have vx0_1: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (x0 + 1))"
        unfolding uint_nat ux0_1 by (rule v8[rule_format]) (use nb in simp)
      have ux0_2: "unat (x0 + 2) = S + (n + 2)"
      proof -
        have "unat (x0 + 2) = unat x0 + 2"
          by (rule unat_plus_num) (use ux0 nb in simp)
        then show ?thesis
          using ux0 by simp
      qed
      have vx0_2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (x0 + 2))"
        unfolding uint_nat ux0_2 by (rule v8[rule_format]) (use nb in simp)
      have ux0_3: "unat (3 + x0) = S + (n + 3)"
      proof -
        have "unat (x0 + 3) = unat x0 + 3"
          by (rule unat_plus_num) (use ux0 nb in simp)
        then show ?thesis
          using ux0 by (simp add: add.commute)
      qed
      have vx0_3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + x0))"
        unfolding uint_nat ux0_3 by (rule v8[rule_format]) (use nb in simp)
      have ux0_4: "unat (4 + x0) = S + (n + 4)"
      proof -
        have "unat (x0 + 4) = unat x0 + 4"
          by (rule unat_plus_num) (use ux0 nb in simp)
        then show ?thesis
          using ux0 by (simp add: add.commute)
      qed
      have vx0_4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + x0))"
        unfolding uint_nat ux0_4 by (rule v8[rule_format]) (use nb in simp)
      have ux0_5: "unat (5 + x0) = S + (n + 5)"
      proof -
        have "unat (x0 + 5) = unat x0 + 5"
          by (rule unat_plus_num) (use ux0 nb in simp)
        then show ?thesis
          using ux0 by (simp add: add.commute)
      qed
      have vx0_5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + x0))"
        unfolding uint_nat ux0_5 by (rule v8[rule_format]) (use nb in simp)
      have ux0_6: "unat (6 + x0) = S + (n + 6)"
      proof -
        have "unat (x0 + 6) = unat x0 + 6"
          by (rule unat_plus_num) (use ux0 nb in simp)
        then show ?thesis
          using ux0 by (simp add: add.commute)
      qed
      have vx0_6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + x0))"
        unfolding uint_nat ux0_6 by (rule v8[rule_format]) (use nb in simp)
      have ux0_7: "unat (7 + x0) = S + (n + 7)"
      proof -
        have "unat (x0 + 7) = unat x0 + 7"
          by (rule unat_plus_num) (use ux0 nb in simp)
        then show ?thesis
          using ux0 by (simp add: add.commute)
      qed
      have vx0_7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + x0))"
        unfolding uint_nat ux0_7 by (rule v8[rule_format]) (use nb in simp)
      have um0_1: "unat (m0 + 1) = C + (n + 1)"
        using unat_inc[of m0] um0 nb by simp
      have vm0_1: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (m0 + 1))"
        unfolding uint_nat um0_1 by (rule v8[rule_format]) (use nb in simp)
      have um0_2: "unat (m0 + 2) = C + (n + 2)"
      proof -
        have "unat (m0 + 2) = unat m0 + 2"
          by (rule unat_plus_num) (use um0 nb in simp)
        then show ?thesis
          using um0 by simp
      qed
      have vm0_2: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (m0 + 2))"
        unfolding uint_nat um0_2 by (rule v8[rule_format]) (use nb in simp)
      have um0_3: "unat (3 + m0) = C + (n + 3)"
      proof -
        have "unat (m0 + 3) = unat m0 + 3"
          by (rule unat_plus_num) (use um0 nb in simp)
        then show ?thesis
          using um0 by (simp add: add.commute)
      qed
      have vm0_3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + m0))"
        unfolding uint_nat um0_3 by (rule v8[rule_format]) (use nb in simp)
      have um0_4: "unat (4 + m0) = C + (n + 4)"
      proof -
        have "unat (m0 + 4) = unat m0 + 4"
          by (rule unat_plus_num) (use um0 nb in simp)
        then show ?thesis
          using um0 by (simp add: add.commute)
      qed
      have vm0_4: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + m0))"
        unfolding uint_nat um0_4 by (rule v8[rule_format]) (use nb in simp)
      have um0_5: "unat (5 + m0) = C + (n + 5)"
      proof -
        have "unat (m0 + 5) = unat m0 + 5"
          by (rule unat_plus_num) (use um0 nb in simp)
        then show ?thesis
          using um0 by (simp add: add.commute)
      qed
      have vm0_5: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (5 + m0))"
        unfolding uint_nat um0_5 by (rule v8[rule_format]) (use nb in simp)
      have um0_6: "unat (6 + m0) = C + (n + 6)"
      proof -
        have "unat (m0 + 6) = unat m0 + 6"
          by (rule unat_plus_num) (use um0 nb in simp)
        then show ?thesis
          using um0 by (simp add: add.commute)
      qed
      have vm0_6: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (6 + m0))"
        unfolding uint_nat um0_6 by (rule v8[rule_format]) (use nb in simp)
      have um0_7: "unat (7 + m0) = C + (n + 7)"
      proof -
        have "unat (m0 + 7) = unat m0 + 7"
          by (rule unat_plus_num) (use um0 nb in simp)
        then show ?thesis
          using um0 by (simp add: add.commute)
      qed
      have vm0_7: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (7 + m0))"
        unfolding uint_nat um0_7 by (rule v8[rule_format]) (use nb in simp)
  have P0: "E (n) \<and> E (n + 1)" if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))"
    using that unfolding hw_wb ux0 ux0_1 um0 um0_1 ush2_eq E_def by simp
  have P1: "E (n + 2) \<and> E (n + 3)" if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m0)))"
    using that unfolding hw_wb ux0_2 ux0_3 um0_2 um0_3 ush2_eq E_def by simp
  have P2: "E (n + 4) \<and> E (n + 5)" if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + x0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + m0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + m0)))"
    using that unfolding hw_wb ux0_4 ux0_5 um0_4 um0_5 ush2_eq E_def by simp
  have P3: "E (n + 6) \<and> E (n + 7)" if "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (6 + x0))) (heap_w8 s (window_'' s +\<^sub>p uint (7 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (6 + m0))) (heap_w8 s (window_'' s +\<^sub>p uint (7 + m0)))"
    using that unfolding hw_wb ux0_6 ux0_7 um0_6 um0_7 ush2_eq E_def by simp
  have K0: "\<forall>k. 3 \<le> k \<and> k < 3 \<longrightarrow> wb s (C + k) = wb s (S + k)"
    by (intro allI impI) auto
  have R0: "uscp s S C (Result (m0, x0)) s"
    unfolding uscp_def using K0 ux0 um0 nb unfolding n_def by (intro conjI exI[of _ m0] exI[of _ x0] exI[of _ 3]) auto
  have K1: "\<forall>k. 3 \<le> k \<and> k < 5 \<longrightarrow> wb s (C + k) = wb s (S + k)" if p: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))"
  proof -
    have "\<forall>i. i < 2 \<longrightarrow> E (3 + i)"
      using P0[OF p(1)] unfolding n_def by (auto simp: less_Suc_eq numeral_eq_Suc)
    then show ?thesis
      using ext3[of 2 E] unfolding E_def by simp
  qed
  have R1: "uscp s S C (Result (m0 + 2, x0 + 2)) s" if p1: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))"
    unfolding uscp_def using K1[OF p1] ux0_2 um0_2 nb unfolding n_def
    by (intro conjI exI[of _ "m0 + 2"] exI[of _ "x0 + 2"] exI[of _ 5]) auto
  have K2: "\<forall>k. 3 \<le> k \<and> k < 7 \<longrightarrow> wb s (C + k) = wb s (S + k)" if p: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))" "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m0)))"
  proof -
    have "\<forall>i. i < 4 \<longrightarrow> E (3 + i)"
      using P0[OF p(1)] P1[OF p(2)] unfolding n_def by (auto simp: less_Suc_eq numeral_eq_Suc)
    then show ?thesis
      using ext3[of 4 E] unfolding E_def by simp
  qed
  have R2: "uscp s S C (Result (4 + m0, 4 + x0)) s" if p1: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))" and p2: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m0)))"
    unfolding uscp_def using K2[OF p1 p2] ux0_4 um0_4 nb unfolding n_def
    by (intro conjI exI[of _ "4 + m0"] exI[of _ "4 + x0"] exI[of _ 7]) auto
  have K3: "\<forall>k. 3 \<le> k \<and> k < 9 \<longrightarrow> wb s (C + k) = wb s (S + k)" if p: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))" "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m0)))" "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + x0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + m0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + m0)))"
  proof -
    have "\<forall>i. i < 6 \<longrightarrow> E (3 + i)"
      using P0[OF p(1)] P1[OF p(2)] P2[OF p(3)] unfolding n_def by (auto simp: less_Suc_eq numeral_eq_Suc)
    then show ?thesis
      using ext3[of 6 E] unfolding E_def by simp
  qed
  have R3: "uscp s S C (Result (6 + m0, 6 + x0)) s" if p1: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))" and p2: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m0)))" and p3: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + x0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + m0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + m0)))"
    unfolding uscp_def using K3[OF p1 p2 p3] ux0_6 um0_6 nb unfolding n_def
    by (intro conjI exI[of _ "6 + m0"] exI[of _ "6 + x0"] exI[of _ 9]) auto
  have RL: "ua_loop strend (6 + m0) (6 + x0) \<bullet> s \<lbrace>uscp s S C\<rbrace>"
    if p1: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0))) (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 1))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0))) (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 1)))" and p2: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (x0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (m0 + 2))) (heap_w8 s (window_'' s +\<^sub>p uint (3 + m0)))" and p3: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + x0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (4 + m0))) (heap_w8 s (window_'' s +\<^sub>p uint (5 + m0)))" and p4: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (6 + x0))) (heap_w8 s (window_'' s +\<^sub>p uint (7 + x0))) = ush2 (heap_w8 s (window_'' s +\<^sub>p uint (6 + m0))) (heap_w8 s (window_'' s +\<^sub>p uint (7 + m0)))"
  proof -
    have "\<forall>i. i < 8 \<longrightarrow> E (3 + i)"
      using P0[OF p1] P1[OF p2] P2[OF p3] P3[OF p4] unfolding n_def by (auto simp: less_Suc_eq numeral_eq_Suc)
    then have e: "\<forall>k. 3 \<le> k \<and> k \<le> 10 \<longrightarrow> wb s (C + k) = wb s (S + k)"
      using ext3[of 8 E] unfolding E_def by auto
    have u6: "unat (6 + x0) = S + 9" "unat (6 + m0) = C + 9"
      using ux0_6 um0_6 unfolding n_def by simp_all
    show ?thesis
      by (rule ua_loop_correct[OF v8 bnd u6 se e])
  qed
  show ?thesis
    unfolding ua_scan_def ush2_def[symmetric]
    apply runs_to_vcg
    apply (all \<open>(rule vx0_2 vm0_2 vx0_3 vm0_3 vx0_4 vm0_4 vx0_5 vm0_5 vx0_6 vm0_6 vx0_7 vm0_7 u8_small)?\<close>)
    apply (all \<open>(rule R0 R1 R2 R3 RL; assumption)?\<close>)
    done
qed

definition uls_post :: "lifted_globals \<Rightarrow> 32 word \<Rightarrow> int \<Rightarrow> 32 word \<Rightarrow> 16 word \<Rightarrow>
    (int option, int \<times> 32 word \<times> 16 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "uls_post s cur bl sc e r t \<longleftrightarrow> (\<exists>L. 3 \<le> L \<and> L \<le> 258 \<and>
     (\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (unat cur + k) = wb s (unat sc + k)) \<and>
     (if bl < int L then t = match_start_''_update (\<lambda>_. cur) s \<and>
        (if sint (nice_match_'' s) \<le> int L then r = Exn (int L) else r = Result (int L, sc, uw s (unat sc + L - 1)))
      else t = s \<and> r = Result (bl, sc, e)))"

lemma uab_tail_correct:
  fixes s :: lifted_globals and cur sc y :: "32 word" and e :: "16 word" and bl :: int and L :: nat
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "unat sc + 258 < 65536"
    and uy: "unat y = unat sc + L" and L: "3 \<le> L" "L \<le> 258"
    and eqL: "\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (unat cur + k) = wb s (unat sc + k)"
  shows "uab_tail (0x101 + sc) cur bl y e \<bullet> s \<lbrace>\<lambda>r t. uls_post s cur bl sc e r t\<rbrace>"
proof -
  define S where "S = unat sc"
  have u2: "unat (0x101 + sc) = S + 257"
  proof -
    have "unat (sc + 0x101) = unat sc + 0x101"
      by (rule unat_plus_num) (use bnd in simp)
    then show ?thesis
      unfolding S_def by (simp add: add.commute)
  qed
  have s2: "sint (0x101 + sc) = int (S + 257)"
    unfolding u2[symmetric] by (rule sint_small32) (use u2 bnd in \<open>simp add: S_def\<close>)
  have sy: "sint y = int (S + L)"
    unfolding S_def uy[symmetric] by (rule sint_small32) (use uy bnd L in simp)
  have len: "257 - (sint (0x101 + sc) - sint y) = int L"
    unfolding s2 sy by simp
  have cbl: "(bl < 257 - (sint (0x101 + sc) - sint y)) \<longleftrightarrow> bl < int L"
    by (simp only: len)
  have g: "sint (0x101 + sc) - sint y \<le> 2147483905" "sint y - sint (0x101 + sc) \<le> 2147483390"
    "sint (0x101 + sc) - sint y \<le> INT_MAX"
    using s2 sy L by (simp_all add: INT_MAX_def)
  have scs: "0x101 + sc - 0x101 = sc"
    by simp
  have uL: "unat (sc + word_of_int (int L)) = S + L"
  proof -
    have ub: "unat (word_of_int (int L) :: 32 word) = L"
      using L by (simp add: unat_of_nat)
    have a: "unat sc + unat (word_of_int (int L) :: 32 word) < 2 ^ LENGTH(32)"
      using ub bnd L by simp
    show ?thesis
      using unat_add_lem[THEN iffD1, OF a] ub unfolding S_def by simp
  qed
  have ys: "sc + word_of_int (int L) = y"
    by (rule word_unat_eq_iff[THEN iffD2]) (use uL uy in \<open>simp add: S_def\<close>)
  have ysn: "sc + word_of_nat L = y"
    using ys by simp
  have yn0: "y \<noteq> 0"
    using uy L by (auto simp: unat_eq_zero[symmetric])
  have uy1: "unat (y - 1) = S + L - 1"
    using unat_minus_one[OF yn0] uy unfolding S_def by simp
  have va: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint y)" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (y - 1))"
    unfolding uint_nat uy1 uy by (rule v8[rule_format], use bnd L in \<open>simp add: S_def\<close>)+
  have w: "ush2 (heap_w8 s (window_'' s +\<^sub>p uint (y - 1))) (heap_w8 s (window_'' s +\<^sub>p uint y)) = uw s (S + L - 1)"
    unfolding hw_wb uy1 uy uw_def S_def[symmetric] using L by simp
  have lp1: "uls_post s cur bl sc e (Exn (int L)) (match_start_''_update (\<lambda>old. cur) s)"
    if "bl < int L" "sint (nice_match_'' s) \<le> int L"
    unfolding uls_post_def S_def[symmetric] using that L eqL unfolding S_def by (intro exI[of _ L]) simp
  have lp2: "uls_post s cur bl sc e (Result (int L, sc, uw s (S + L - 1))) (match_start_''_update (\<lambda>old. cur) s)"
    if "bl < int L" "\<not> sint (nice_match_'' s) \<le> int L"
    unfolding uls_post_def S_def[symmetric] using that L eqL unfolding S_def by (intro exI[of _ L]) simp
  have lp3: "uls_post s cur bl sc e (Result (bl, sc, e)) s"
    if "\<not> bl < int L"
    unfolding uls_post_def S_def[symmetric] using that L eqL unfolding S_def by (intro exI[of _ L]) simp
  show ?thesis
    unfolding uab_tail_def ush2_def[symmetric] cbl len scs ys
    apply (insert g va w lp1 lp2 lp3 u8_small ysn)
    apply runs_to_vcg
    apply simp_all
    done
qed

lemma uab_scan_correct:
  fixes s :: lifted_globals and cur sc :: "32 word" and e :: "16 word" and bl :: int
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and bnd: "unat sc + 258 < 65536" "unat cur + 258 < 65536"
  shows "uab_scan (0x101 + sc) cur bl sc e \<bullet> s \<lbrace>\<lambda>r t. uls_post s cur bl sc e r t\<rbrace>"
proof -
  have u2: "unat (0x101 + sc) = unat sc + 257"
  proof -
    have "unat (sc + 0x101) = unat sc + 0x101"
      by (rule unat_plus_num) (use bnd in simp)
    then show ?thesis
      by (simp add: add.commute)
  qed
  have u3: "unat (3 + sc) = unat sc + 3" "unat (3 + cur) = unat cur + 3"
    "unat (4 + sc) = unat sc + 4" "unat (4 + cur) = unat cur + 4"
  proof -
    have "unat (sc + 3) = unat sc + 3" "unat (cur + 3) = unat cur + 3"
      "unat (sc + 4) = unat sc + 4" "unat (cur + 4) = unat cur + 4"
      by (rule unat_plus_num, use bnd in simp)+
    then show "unat (3 + sc) = unat sc + 3" "unat (3 + cur) = unat cur + 3"
      "unat (4 + sc) = unat sc + 4" "unat (4 + cur) = unat cur + 4"
      by (simp_all add: add.commute)
  qed
  have v3: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + cur))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (3 + sc))"
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + cur))" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (4 + sc))"
    unfolding uint_nat u3 by (rule v8[rule_format], use bnd in simp)+
  show ?thesis
    unfolding uab_scan_def
    apply runs_to_vcg
    apply (all \<open>(rule v3 u8_small)?\<close>)
    apply (rule runs_to_weaken[OF ua_scan_correct[OF v8 bnd u3(1) u3(2) u2]])
    apply (unfold uscp_def)
    apply clarsimp
    subgoal premises q for m x ofs
    proof -
      have ux: "unat x = unat sc + ofs" and um: "unat m = unat cur + ofs" and ob: "3 \<le> ofs" "ofs \<le> 257"
        and eq: "\<forall>k. 3 \<le> k \<and> k < ofs \<longrightarrow> wb s (unat cur + k) = wb s (unat sc + k)"
        using q by simp_all
      have vm: "IS_VALID(8 word) s (window_'' s +\<^sub>p uint m)" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint x)"
        unfolding uint_nat ux um by (rule v8[rule_format], use bnd ob in simp)+
      have ux1: "unat (x + 1) = unat sc + (ofs + 1)"
        using unat_inc[of x] ux bnd ob by simp
      have T1: "uab_tail (0x101 + sc) cur bl (x + 1) e \<bullet> s \<lbrace>\<lambda>r t. uls_post s cur bl sc e r t\<rbrace>"
        if "heap_w8 s (window_'' s +\<^sub>p uint x) = heap_w8 s (window_'' s +\<^sub>p uint m)"
      proof -
        have "wb s (unat cur + ofs) = wb s (unat sc + ofs)"
          using that unfolding hw_wb ux um by simp
        then have e1: "\<forall>k. 3 \<le> k \<and> k < ofs + 1 \<longrightarrow> wb s (unat cur + k) = wb s (unat sc + k)"
          using eq by (auto simp: less_Suc_eq)
        show ?thesis
          by (rule uab_tail_correct[OF v8 bnd(1) ux1 _ _ e1]) (use ob in simp_all)
      qed
      have T0: "uab_tail (0x101 + sc) cur bl x e \<bullet> s \<lbrace>\<lambda>r t. uls_post s cur bl sc e r t\<rbrace>"
        by (rule uab_tail_correct[OF v8 bnd(1) ux _ _ eq]) (use ob in simp_all)
      show ?thesis
        apply runs_to_vcg
        apply (all \<open>(rule vm)?\<close>)
        apply (all \<open>(rule T1 T0; assumption?)?\<close>)
        done
    qed
    done
qed

lemma uab_next_correct:
  fixes s :: lifted_globals and cl cur limit sc :: "32 word" and e :: "16 word"
  assumes v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
  defines "c' \<equiv> UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (unat cur mod 32768)))"
  shows "uab_next limit cl cur bl sc e \<bullet> s \<lbrace>\<lambda>r t. t = s \<and>
    ((r = Exn bl \<and> c' \<le> limit) \<or> (r = Result (bl, cl - 1, c', sc, e) \<and> limit < c'))\<rbrace>"
proof -
  have v: "IS_VALID(16 word) s (prev_'' s +\<^sub>p int (unat cur mod 32768))"
    by (rule v16[rule_format]) simp
  show ?thesis
    unfolding uab_next_def uint_and7fff c'_def[symmetric]
    apply runs_to_vcg
    using v by (auto simp: c'_def not_le)
qed

definition ua_OI :: "lifted_globals \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow>
    (int option, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 16 word) exception_or_result \<Rightarrow> lifted_globals \<Rightarrow> bool" where
  "ua_OI s P r t \<longleftrightarrow> (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and>
    (\<forall>bl cl c sc e. r = Result (bl, cl, c, sc, e) \<longrightarrow> int (unat (prev_length_'' s)) \<le> bl \<and> bl \<le> 258 \<and>
       sc = strstart_'' s \<and> e = uw s (unat (strstart_'' s) + nat bl - 1) \<and>
       P (unat c) \<and> (int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t)) \<and>
    (\<forall>bl. r = Exn bl \<longrightarrow> int (unat (prev_length_'' s)) \<le> bl \<and> bl \<le> 258 \<and>
       (int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t))"

lemma uab_chain_correct:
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
  shows "uab_chain (lm_limit s) (0x101 + strstart_'' s) ret cl cm bl (strstart_'' s) (uw s (S + nat bl - 1)) \<bullet> u
    \<lbrace>\<lambda>r t. ua_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
proof -
  define C where "C = unat cm"
  have cS: "C < S"
    using Pc[OF I(3)] unfolding C_def .
  have nxt: "uab_next (lm_limit s) cl cm bl' (strstart_'' s) (uw s (S + nat bl' - 1)) \<bullet> u'
      \<lbrace>\<lambda>r t. ua_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
    if u': "u' = match_start_''_update (\<lambda>_. ms') s" and b: "int PL \<le> bl'" "bl' \<le> 258"
      and M: "int PL < bl' \<longrightarrow> lm_M s P bl' u'"
    for u' ms' bl'
  proof -
    have v16u: "\<forall>j < 65536. IS_VALID(16 word) u' (prev_'' u' +\<^sub>p int j)"
      using v16 unfolding u' by simp
    show ?thesis
      apply (rule runs_to_weaken[OF uab_next_correct[OF v16u]])
      using u' b M Pn[OF I(3)] unfolding ua_OI_def S_def PL_def by auto
  qed
  have v8u: "\<forall>j < 65536. IS_VALID(8 word) u (window_'' u +\<^sub>p int j)"
    using v8 unfolding u by simp
  have bndu: "unat (strstart_'' s) + 258 < 65536" "unat cm + 258 < 65536"
    using sS cS unfolding S_def C_def by simp_all
  have wbu: "wb u = wb s"
    unfolding u wb_def by simp
  have uwu: "uw u = uw s"
    unfolding uw_def wbu ..
  have nmu: "nice_match_'' u = nice_match_'' s"
    unfolding u by simp
  show ?thesis
    unfolding uab_chain_def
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
        apply (rule runs_to_weaken[OF uab_scan_correct[OF v8u bndu]])
        subgoal premises w for r t'
        proof -
          obtain L where L: "3 \<le> L" "L \<le> 258" and eqL: "\<forall>k. 3 \<le> k \<and> k < L \<longrightarrow> wb s (C + k) = wb s (S + k)"
            and cs: "if bl < int L then t' = match_start_''_update (\<lambda>_. cm) u \<and>
                (if sint (nice_match_'' s) \<le> int L then r = Exn (int L) else r = Result (int L, strstart_'' s, uw s (S + L - 1)))
              else t' = u \<and> r = Result (bl, strstart_'' s, uw s (S + nat bl - 1))"
            using w unfolding uls_post_def wbu uwu nmu C_def[symmetric] S_def[symmetric] by blast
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
                unfolding r ua_OI_def using tu[OF \<open>bl < int L\<close>] M L bL unfolding PL_def by auto
            next
              case False
              have r: "r = Result (int L, strstart_'' s, uw s (S + L - 1))"
                using cs \<open>bl < int L\<close> False by simp
              have "uab_next (lm_limit s) cl cm (int L) (strstart_'' s) (uw s (S + nat (int L) - 1)) \<bullet> t'
                  \<lbrace>\<lambda>r t. ua_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
                by (rule nxt[OF tu[OF \<open>bl < int L\<close>]]) (use L bL M tu[OF \<open>bl < int L\<close>] in simp_all)
              then show ?thesis
                using r by simp
            qed
          next
            case False
            have r: "r = Result (bl, strstart_'' s, uw s (S + nat bl - 1))" and tu': "t' = u"
              using cs False by simp_all
            have "uab_next (lm_limit s) cl cm bl (strstart_'' s) (uw s (S + nat bl - 1)) \<bullet> t'
                \<lbrace>\<lambda>r t. ua_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> fst (snd b) = cl - 1)\<rbrace>"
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

lemma ua_body_correct:
  fixes s u :: lifted_globals and P :: "nat \<Rightarrow> bool" and c cl sc :: "32 word" and bl :: int and e :: "16 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL"
    and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and OI: "ua_OI s P (Result (bl, cl, c, sc, e)) u" and cl0: "cl \<noteq> 0"
  shows "ua_body (lm_limit s) (0x101 + strstart_'' s) (uw s S) bl cl c sc e \<bullet> u
    \<lbrace>\<lambda>r t. ua_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> ((b, t), ((bl, cl, c, sc, e), u)) \<in>
      measure (\<lambda>((bl, cl, c, sc, e), t :: lifted_globals). unat (cl :: 32 word)))\<rbrace>"
proof -
  obtain ms where u: "u = match_start_''_update (\<lambda>_. ms) s"
    using OI unfolding ua_OI_def by blast
  have I: "int PL \<le> bl" "bl \<le> 258" "sc = strstart_'' s" "e = uw s (S + nat bl - 1)" "P (unat c)"
    "int PL < bl \<longrightarrow> lm_M s P bl u"
    using OI unfolding ua_OI_def S_def PL_def by simp_all
  define C where "C = unat c"
  have cS: "C < S"
    using Pc[OF I(5)] unfolding C_def .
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
    "IS_VALID(8 word) s (window_'' s +\<^sub>p uint c)" "IS_VALID(8 word) s (window_'' s +\<^sub>p uint (c + 1))"
    by (rule vw, use ucb ucb1 uc1 cS sS nbl in \<open>simp add: S_def C_def\<close>)+
  have cl1: "unat (cl - 1) < unat cl"
    using cl0 by (simp add: unat_minus_one word_neq_0_conv[symmetric] unat_gt_0)
  have ch: "uab_chain (lm_limit s) (0x101 + strstart_'' s) ret cl c bl (strstart_'' s) e \<bullet> (match_start_''_update (\<lambda>_. ms) s)
    \<lbrace>\<lambda>r t. ua_OI s P r t \<and> (\<forall>b. r = Result b \<longrightarrow> ((b, t), ((bl, cl, c, strstart_'' s, e), match_start_''_update (\<lambda>_. ms) s)) \<in>
      measure (\<lambda>((bl, cl, c, sc, e), t :: lifted_globals). unat (cl :: 32 word)))\<rbrace>"
    if R: "ret \<noteq> 0 \<Longrightarrow> ush2 (heap_w8 s (window_'' s +\<^sub>p uint c)) (heap_w8 s (window_'' s +\<^sub>p uint (c + 1))) = uw s S"
    for ret :: int
  proof -
    have R': "ret \<noteq> 0 \<Longrightarrow> wb s (unat c) = wb s S \<and> wb s (unat c + 1) = wb s (S + 1)"
      using R unfolding hw_wb uc1 uw_def ush2_eq C_def by simp
    show ?thesis
      unfolding I(4) S_def
      apply (rule runs_to_weaken[OF uab_chain_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] Pc[unfolded S_def] Pn refl
            I(1)[unfolded PL_def] I(2) I(5) I(6)[unfolded u PL_def] R'[unfolded S_def]]])
      using cl1 by (auto simp: case_prod_beta)
  qed
  show ?thesis
    unfolding ua_body_def u I(3) ush2_def[symmetric]
    apply runs_to_vcg
    apply (all \<open>(rule v6 u8_small)?\<close>)
    apply (rule ch; auto split: if_split_asm)+
    done
qed

lemma ua_chain_loop:
  fixes s u :: lifted_globals and P :: "nat \<Rightarrow> bool" and a :: "int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 16 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL"
    and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and OI: "ua_OI s P (Result a) u"
  shows "(whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word) st::lifted_globals. chain_length \<noteq> 0)
     (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word).
        ua_body (lm_limit s) (0x101 + strstart_'' s) (uw s S) best_len chain_length cur_match scan scan_end) a) \<bullet> u
    \<lbrace>ua_OI s P\<rbrace>"
  apply (rule runs_to_whileLoop_exn[where I = "ua_OI s P" and R = "measure (\<lambda>((bl, cl, c, sc, e), t :: lifted_globals). unat (cl :: 32 word))"])
  subgoal by simp
  subgoal by (rule OI)
  subgoal premises p using p(2) .
  subgoal premises p using p .
  subgoal premises p for b t
  proof -
    obtain bl cl c sc e where b: "b = (bl, cl, c, sc, e)"
      by (cases b) auto
    have cl0: "cl \<noteq> 0"
      using p(1) unfolding b by simp
    show ?thesis
      unfolding b prod.case S_def
      by (rule ua_body_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] Pc[unfolded S_def] Pn p(2)[unfolded b] cl0])
  qed
  done

lemma ua_fin:
  fixes r :: "(int option, int \<times> 32 word \<times> 32 word \<times> 32 word \<times> 16 word) exception_or_result"
  assumes OI: "ua_OI s P r t"
  shows "(\<forall>v. r = Result v \<longrightarrow> (case v of (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word) \<Rightarrow> return best_len) \<bullet> t
      \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. r = Exn v \<longrightarrow> lm_fp s P (Result v) t)\<rbrace>) \<and>
    (\<forall>e. r = Exception e \<longrightarrow> e \<noteq> default \<longrightarrow>
      (\<forall>v. Exception e = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. Exception e = Exn v \<longrightarrow> lm_fp s P (Result v) t))"
proof -
  obtain ms where tms: "t = match_start_''_update (\<lambda>_. ms) s"
    using OI unfolding ua_OI_def by blast
  have A: "\<forall>v. r = Result v \<longrightarrow> (case v of (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word) \<Rightarrow> return best_len) \<bullet> t
      \<lbrace>\<lambda>r t. (\<forall>v. r = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. r = Exn v \<longrightarrow> lm_fp s P (Result v) t)\<rbrace>"
  proof (intro allI impI)
    fix v
    assume rv: "r = Result v"
    obtain bl cl c sc e where v: "v = (bl, cl, c, sc, e)"
      by (cases v) auto
    have I: "int (unat (prev_length_'' s)) \<le> bl" "bl \<le> 258" "int (unat (prev_length_'' s)) < bl \<longrightarrow> lm_M s P bl t"
      using OI unfolding ua_OI_def rv v by simp_all
    have F: "lm_fp s P (Result bl) t"
      unfolding lm_fp_def using I tms by blast
    show "(case v of (best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word) \<Rightarrow> return best_len) \<bullet> t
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
      using OI unfolding ua_OI_def rx by simp_all
    have F: "lm_fp s P (Result x) t"
      unfolding lm_fp_def using I tms by blast
    show "(\<forall>v. Exception e = Result v \<longrightarrow> lm_fp s P (Result v) t) \<and> (\<forall>v. Exception e = Exn v \<longrightarrow> lm_fp s P (Result v) t)"
      using F unfolding e by (auto simp: Exn_def default_option_def)
  qed
  show ?thesis
    by (rule conjI[OF A B])
qed

lemma ua_first_correct:
  fixes s :: lifted_globals and P :: "nat \<Rightarrow> bool" and cur cl :: "32 word" and ret :: int
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL" "PL \<le> 258"
    and P0: "P (unat cur)" and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
    and R: "ret \<noteq> 0 \<Longrightarrow> wb s (unat cur) = wb s S \<and> wb s (unat cur + 1) = wb s (S + 1)"
  shows "ua_first (lm_limit s) (0x101 + strstart_'' s) (uw s S) ret cl cur (int PL) (strstart_'' s) (uw s (S + PL - 1)) \<bullet> s
    \<lbrace>lm_fp s P\<rbrace>"
proof -
  have ul: "uint (prev_length_'' s) \<le> 258"
    using pl unfolding uint_nat PL_def by linarith
  have upd: "match_start_''_update (\<lambda>_. match_start_'' s) s = s"
    by simp
  note A0 = uab_chain_correct[where s = s and u = "match_start_''_update (\<lambda>_. match_start_'' s) s" and ms = "match_start_'' s"
      and bl = "int PL" and cm = cur and ret = ret and cl = cl and P = P,
      OF v8 v16 sS[unfolded S_def] pl(1)[unfolded PL_def] Pc[unfolded S_def] Pn refl]
  have A: "uab_chain (lm_limit s) (0x101 + strstart_'' s) ret cl cur (int PL) (strstart_'' s) (uw s (S + PL - 1)) \<bullet> s
      \<lbrace>\<lambda>r t. ua_OI s P r t\<rbrace>"
    unfolding S_def
    apply (rule runs_to_weaken[OF A0[unfolded upd nat_int]])
    using P0 R pl ul by (simp_all add: PL_def S_def)
  have L: "(whileLoop (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word) st::lifted_globals. chain_length \<noteq> 0)
     (\<lambda>(best_len::int, chain_length::32 word, cur_match::32 word, scan::32 word, scan_end::16 word).
        ua_body (lm_limit s) (0x101 + strstart_'' s) (uw s S) best_len chain_length cur_match scan scan_end) a) \<bullet> u
    \<lbrace>ua_OI s P\<rbrace>" if "ua_OI s P (Result a) u" for a u
    unfolding S_def
    by (rule ua_chain_loop[OF v8 v16 sS[unfolded S_def] pl(1)[unfolded PL_def] Pc[unfolded S_def] Pn that])
  show ?thesis
    unfolding ua_first_def
    apply (rule runs_to_finally)
    apply (rule runs_to_bind)
    apply (rule runs_to_weaken[OF A])
    apply (intro conjI allI impI)
    subgoal premises p for r t v
      apply (rule runs_to_bind)
      apply (rule runs_to_weaken[OF L])
      subgoal using p by simp
      subgoal premises q for r' t'
        using ua_fin[OF q] by blast
      done
    subgoal premises p
      using ua_fin[OF p(1)] p by blast
    subgoal premises p
      using ua_fin[OF p(1)] p by blast
    done
qed

theorem longest_match_unaligned'_correct:
  fixes s :: lifted_globals and P :: "nat \<Rightarrow> bool" and cur :: "32 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL" "PL \<le> 258"
    and P0: "P (unat cur)" and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
  shows "longest_match_unaligned' cur \<bullet> s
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
  have uwS: "ush2 (wb s S) (wb s (S + 1)) = uw s S"
    unfolding uw_def ..
  have uwP: "ush2 (wb s (S + PL - 1)) (wb s (S + PL)) = uw s (S + PL - 1)"
    unfolding uw_def using pl by simp
  have F: "ua_first (lm_limit s) (0x101 + strstart_'' s)
      (ush2 (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s))) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1))))
      ret cl cur (sint (prev_length_'' s)) (strstart_'' s)
      (ush2 (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + prev_length_'' s - 1))) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + prev_length_'' s)))) \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>bl. r = Result bl \<and> int PL \<le> bl \<and> bl \<le> 258 \<and> (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and>
      (int PL < bl \<longrightarrow> lm_M s P bl t)\<rbrace>"
    if R: "ret \<noteq> 0 \<Longrightarrow> ush2 (heap_w8 s (window_'' s +\<^sub>p uint cur)) (heap_w8 s (window_'' s +\<^sub>p uint (cur + 1))) =
      ush2 (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s))) (heap_w8 s (window_'' s +\<^sub>p uint (strstart_'' s + 1)))"
    for ret :: int and cl :: "32 word"
  proof -
    have R': "ret \<noteq> 0 \<Longrightarrow> wb s (unat cur) = wb s S \<and> wb s (unat cur + 1) = wb s (S + 1)"
      using R unfolding hw_wb uc1 uS1 ush2_eq S_def by simp
    show ?thesis
      unfolding sp hw_wb uSP uSP1 uS1 S_def[symmetric] uwS uwP
      apply (rule runs_to_weaken[OF ua_first_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] P0 Pc[unfolded S_def] Pn R'[unfolded S_def],
            folded S_def PL_def]])
      unfolding lm_fp_def PL_def by simp
  qed
  show ?thesis
    unfolding longest_match_unaligned'_split ush2_def[symmetric]
    apply runs_to_vcg
    apply (all \<open>(rule vs u8_small)?\<close>)
    apply (rule F; auto)+
    done
qed

text \<open>\<open>longest_match\<close> calls one of the two variants, as \<open>unaligned_ok\<close> selects; both meet
  the same specification.\<close>

theorem longest_match'_correct:
  fixes s :: lifted_globals and P :: "nat \<Rightarrow> bool" and cur :: "32 word"
  defines "S \<equiv> unat (strstart_'' s)" and "PL \<equiv> unat (prev_length_'' s)"
  assumes v8: "\<forall>j < 65536. IS_VALID(8 word) s (window_'' s +\<^sub>p int j)"
    and v16: "\<forall>j < 65536. IS_VALID(16 word) s (prev_'' s +\<^sub>p int j)"
    and sS: "S \<le> 65274" and pl: "2 \<le> PL" "PL \<le> 258"
    and P0: "P (unat cur)" and Pc: "\<And>p. P p \<Longrightarrow> p < S"
    and Pn: "\<And>p. P p \<Longrightarrow> lm_limit s < UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768))) \<Longrightarrow>
       P (unat (UCAST(16 \<rightarrow> 32) (heap_w16 s (prev_'' s +\<^sub>p int (p mod 32768)))))"
  shows "longest_match' cur \<bullet> s
    \<lbrace>\<lambda>r t. \<exists>bl. r = Result bl \<and> int PL \<le> bl \<and> bl \<le> 258 \<and> (\<exists>ms. t = match_start_''_update (\<lambda>_. ms) s) \<and>
      (int PL < bl \<longrightarrow> lm_M s P bl t)\<rbrace>"
proof -
  note U = longest_match_unaligned'_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] P0 Pc[unfolded S_def] Pn,
      folded PL_def]
  note A = longest_match_aligned'_correct[OF v8 v16 sS[unfolded S_def] pl[unfolded PL_def] P0 Pc[unfolded S_def] Pn,
      folded PL_def]
  show ?thesis
    unfolding longest_match'_def
    apply runs_to_vcg
     apply (rule U; assumption)
    apply (rule A; assumption)
    done
qed

end

end
