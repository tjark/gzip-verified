(* Copyright (C) 2026 Tjark Weber
   SPDX-License-Identifier: GPL-3.0-or-later (see COPYING)
   Contains test data and text from GNU Gzip,
   Copyright (C) Free Software Foundation, Inc. and Jean-loup Gailly. *)

theory Deflate_Spec_Test
  imports Deflate_Spec "HOL-Library.Code_Target_Numeral"
begin

section \<open>Sanity checks of the DEFLATE specification\<close>

text \<open>
  The tests are run by evaluation (\<open>eval\<close>). \<open>HOL-Library.Code_Target_Numeral\<close> makes the
  generated code use the target language's integers, and the following code equation computes
  \<open>code_of\<close> in linear instead of quadratic time. Both only speed up evaluation; the tests still
  evaluate the definitions of the specification.
\<close>

lemma length_filter_nth_upt:
  "s \<le> length ls \<Longrightarrow> length (filter (\<lambda>s'. ls ! s' = x) [0..<s]) = count_list (take s ls) x"
proof (induction s)
  case 0
  then show ?case
    by simp
next
  case (Suc s)
  then show ?case
    by (simp add: take_Suc_conv_app_nth)
qed

lemma code_of_code [code]:
  "code_of ls s = next_code ls (ls ! s) +
     (if s \<le> length ls then count_list (take s ls) (ls ! s) else length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s]))"
  by (simp add: code_of_def length_filter_nth_upt)

text \<open>

  Each stream's expected result was checked against the system Gzip (\<open>gzip -dc\<close>) and against \<open>gzip_core.c\<close>.
  Most vectors come from, or are modelled on, the tests of Gzip's test suite; the rest
  exercise each case of the specification with hand-made streams.
\<close>

definition str :: "string \<Rightarrow> byte list" where
  "str s = map of_char s"

subsection \<open>Canonical Huffman codes\<close>

text \<open>The example of RFC 1951, section 3.2.2: lengths (3, 3, 3, 3, 3, 2, 4, 4) for A..H.\<close>

lemma "map (code_bits [3, 3, 3, 3, 3, 2, 4, 4]) [0..<8] =
    [[False, True, False], [False, True, True], [True, False, False], [True, False, True],
     [True, True, False], [False, False], [True, True, True, False], [True, True, True, True]]"
  by eval

text \<open>
  The fixed literal/length code of RFC 1951, section 3.2.6, at the ends of its ranges:
  00110000, 10111111, 110010000, 111111111, 0000000, 0010111, 11000000, 11000111.
\<close>

definition bits_of :: "nat \<Rightarrow> nat \<Rightarrow> bool list" where
  "bits_of n c = map (\<lambda>i. bit c (n - Suc i)) [0..<n]"

lemma "code_bits fixed_lit_lens 0 = bits_of 8 48"
  "code_bits fixed_lit_lens 143 = bits_of 8 191"
  "code_bits fixed_lit_lens 144 = bits_of 9 400"
  "code_bits fixed_lit_lens 255 = bits_of 9 511"
  "code_bits fixed_lit_lens 256 = bits_of 7 0"
  "code_bits fixed_lit_lens 279 = bits_of 7 23"
  "code_bits fixed_lit_lens 280 = bits_of 8 192"
  "code_bits fixed_lit_lens 287 = bits_of 8 199"
  by eval+

text \<open>Decoding inverts encoding for every symbol of the fixed codes.\<close>

lemma "\<forall>s<288. decode_sym fixed_lit_lens (code_bits fixed_lit_lens s @ [True]) 0
    = Some (s, fixed_lit_lens ! s)"
  "\<forall>s<30. decode_sym fixed_dist_lens (code_bits fixed_dist_lens s) 0 = Some (s, 5)"
  by eval+

text \<open>
  Which codes Gzip's \<open>huft_build\<close> and its callers accept: complete codes, the empty code,
  and incomplete codes with maximal length 1; never over-subscribed codes or lengths above 15.
\<close>

lemma "huft_ok fixed_lit_lens" "huft_ok (replicate 19 0)" "huft_ok [0, 1]"
  "huft_ok [1, 1]" "huft_ok [2, 2, 1]" "huft_ok (replicate 32 5)"
  "huft_ok ([1..<15] @ [15, 15])"
  by eval+

lemma "\<not> huft_ok fixed_dist_lens" "\<not> huft_ok [2]" "\<not> huft_ok [1, 1, 1]"
  "\<not> huft_ok [2, 2, 2]" "\<not> huft_ok [16, 16]"
  by eval+

text \<open>\<open>bl_lens\<close> puts the code length code lengths in the order of RFC 1951, section 3.2.7.\<close>

lemma "bl_lens [1, 2, 3, 4] = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]"
  "bl_lens [1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5] =
     [4, 4, 2, 7, 5, 3, 1, 6, 5, 7, 2, 4, 6, 1, 3, 5, 1, 2, 3]"
  by eval+

subsection \<open>Vectors from Gzip's test suite\<close>

text \<open>
  \<open>tests/reference\<close>: the DEFLATE data of \<open>printf %s STR | gzip\<close>.
\<close>

definition reference_empty :: "byte list" where
  "reference_empty = [3, 0]"

lemma "inflate reference_empty = Some ([])"
  by eval

definition reference_a :: "byte list" where
  "reference_a = [75, 4, 0]"

lemma "inflate reference_a = Some (str ''a'')"
  by eval

definition reference_b :: "byte list" where
  "reference_b = [75, 2, 0]"

lemma "inflate reference_b = Some (str ''b'')"
  by eval

definition reference_c :: "byte list" where
  "reference_c = [75, 6, 0]"

lemma "inflate reference_c = Some (str ''c'')"
  by eval

definition reference_yyy :: "byte list" where
  "reference_yyy = [171, 172, 172, 4, 0]"

lemma "inflate reference_yyy = Some (str ''yyy'')"
  by eval

definition reference_zzzzzzzzzzz :: "byte list" where
  "reference_zzzzzzzzzzz = [171, 170, 130, 3, 0]"

lemma "inflate reference_zzzzzzzzzzz = Some (str ''zzzzzzzzzzz'')"
  by eval

text \<open>
  \<open>tests/trailing-nul\<close>: the DEFLATE data of \<open>echo STR | gzip\<close>; data
  after the final block (here Gzip's trailer and the NUL byte of the test) is ignored.
\<close>

definition trailing_0 :: "byte list" where
  "trailing_0 = [51, 224, 2, 0]"

lemma "inflate trailing_0 = Some (str ''0'' @ [10])"
  by eval

definition trailing_00 :: "byte list" where
  "trailing_00 = [51, 48, 224, 2, 0]"

lemma "inflate trailing_00 = Some (str ''00'' @ [10])"
  by eval

definition trailing_1 :: "byte list" where
  "trailing_1 = [51, 228, 2, 0]"

lemma "inflate trailing_1 = Some (str ''1'' @ [10])"
  by eval

definition trailing_nul :: "byte list" where
  "trailing_nul = trailing_0 @ [18, 205] @ str ''J~'' @ [2, 0, 0, 0, 0]"

lemma "inflate trailing_nul = Some (str ''0'' @ [10])"
  by eval

text \<open>
  \<open>tests/unzip-valid\<close>: the DEFLATE data of the member of a .zip file (not written by
  Gzip).
\<close>

definition unzip_valid :: "byte list" where
  "unzip_valid = [77, 143, 77, 106, 197, 64, 12, 131, 247, 61, 133, 14, 16, 114, 135, 46, 11, 237, 162, 244, 4, 238,
    140, 200, 51, 204, 223, 139, 237, 251, 215, 9, 111, 209, 197, 128, 25, 75, 214, 167, 207, 121,
    178, 67, 151, 69, 71, 157, 109, 158, 48, 117, 72, 167, 111, 40, 115, 24, 139, 211, 227, 132,
    84, 93, 106, 69, 199, 1, 54, 245, 29, 223, 161, 246, 12, 194, 217, 215, 229, 138, 92, 174, 180,
    62, 67, 250, 142, 119, 14, 202, 0, 205, 209, 174, 132, 13, 45, 138, 135, 229, 205, 222, 103,
    157, 232, 98, 38, 41, 86, 219, 192, 35, 117, 98, 232, 179, 229, 160, 196, 80, 107, 59, 190,
    132, 133, 35, 255, 165, 128, 167, 248, 43, 106, 75, 111, 234, 66, 170, 188, 136, 35, 89, 163,
    249, 169, 69, 105, 168, 122, 1, 252, 132, 45, 142, 170, 102, 188, 238, 103, 165, 56, 226, 53,
    14, 94, 224, 255, 219, 45, 182, 198, 225, 188, 27, 25, 235, 253, 110, 196, 29, 31, 3, 143, 36,
    120, 200, 175, 38, 100, 158, 91, 77, 156, 153, 173, 89, 168, 155, 239, 111, 127]"

lemma "inflate unzip_valid = Some (str ''Lorem ipsum dolor sit amet, consectetur adipiscing elit. Quisque tempo'' @
    str ''r suscipit quam. Aenean est lorem, luctus commodo massa quis, egestas '' @
    str ''molestie nisl. Maecenas ac erat tempor, malesuada dolor ut, ultricies '' @
    str ''diam. Suspendisse eget augue eget neque consectetur pellentesque sed s'' @
    str ''ed massa. In hac habitasse platea dictumst.'' @ [10])"
  by eval

text \<open>
  \<open>tests/hufts\<close>: \<open>hufts-segv.gz\<close> once crashed Gzip; Gzip rejects it.
\<close>

definition hufts_segv :: "byte list" where
  "hufts_segv = [165, 45, 0, 4, 26, 75, 229, 126, 183, 234, 115, 183, 7, 126, 127, 240, 205, 194, 170, 163, 236,
    134, 56, 58, 132, 50, 236, 64, 190, 65, 10, 66, 119, 172, 29, 252, 183, 202, 81, 243, 63, 160,
    248, 17, 225, 251, 216, 181, 83, 150, 67, 148, 80, 186, 50, 10, 244, 235, 38, 200, 39]"

lemma "inflate hufts_segv = None"
  by eval

text \<open>
  \<open>tests/hufts\<close>: the stream of Gzip bug 33501 (a dynamic block with 287
  literal/length codes).
\<close>

definition bug33501 :: "byte list" where
  "bug33501 = [100, 0, 0, 0]"

lemma "inflate bug33501 = None"
  by eval

text \<open>
  \<open>tests/mixed\<close>: the first \<open>n\<close> bytes of the test's string, for \<open>n \<le> 64\<close>, compressed by
  \<open>gzip -1\<close> .. \<open>gzip -9\<close> (65 distinct streams). The test's sizes around 32 KiB and 128 KiB
  are too large for evaluation.
\<close>

definition mixed_pat :: "byte list" where
  "mixed_pat = str ''0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_-+=%0''"

definition mixed_vectors :: "(nat \<times> byte list) list" where
  "mixed_vectors = [(0, [3, 0]),
    (1, [51, 0, 0]),
    (2, [51, 48, 4, 0]),
    (3, [51, 48, 52, 2, 0]),
    (4, [51, 48, 52, 50, 6, 0]),
    (5, [51, 48, 52, 50, 54, 1, 0]),
    (6, [51, 48, 52, 50, 54, 49, 5, 0]),
    (7, [51, 48, 52, 50, 54, 49, 53, 3, 0]),
    (8, [51, 48, 52, 50, 54, 49, 53, 51, 7, 0]),
    (9, [51, 48, 52, 50, 54, 49, 53, 51, 183, 0, 0]),
    (10, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 4, 0]),
    (11, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 4, 0]),
    (12, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 2, 0]),
    (13, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 6, 0]),
    (14, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 1, 0]),
    (15, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 5, 0]),
    (16, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 3, 0]),
    (17, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 7, 0]),
    (18, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 0, 0]),
    (19, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 4, 0]),
    (20, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 2, 0]),
    (21, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 6, 0]),
    (22, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      1, 0]),
    (23, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 5, 0]),
    (24, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 3, 0]),
    (25, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 7, 0]),
    (26, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 0, 0]),
    (27, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 4, 0]),
    (28, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 2, 0]),
    (29, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 6, 0]),
    (30, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 1, 0]),
    (31, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 5, 0]),
    (32, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 3, 0]),
    (33, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 7, 0]),
    (34, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 0, 0]),
    (35, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 4, 0]),
    (36, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 2, 0]),
    (37, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 4, 0]),
    (38, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 2, 0]),
    (39, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 6, 0]),
    (40, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 1, 0]),
    (41, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113, 5,
      0]),
    (42, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 3, 0]),
    (43, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 7, 0]),
    (44, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 0, 0]),
    (45, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 4, 0]),
    (46, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 2, 0]),
    (47, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 6, 0]),
    (48, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 1, 0]),
    (49, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 5, 0]),
    (50, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 3, 0]),
    (51, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 7, 0]),
    (52, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 0, 0]),
    (53, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 4, 0]),
    (54, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 2, 0]),
    (55, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 6, 0]),
    (56, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 1, 0]),
    (57, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 5, 0]),
    (58, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 3, 0]),
    (59, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 11, 7, 0]),
    (60, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 11, 143, 0, 0]),
    (61, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 11, 143, 136,
      4, 0]),
    (62, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 11, 143, 136,
      140, 2, 0]),
    (63, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 11, 143, 136,
      140, 138, 7, 0]),
    (64, [51, 48, 52, 50, 54, 49, 53, 51, 183, 176, 76, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206,
      201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 114, 116, 114, 118, 113,
      117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12, 10, 14, 9, 13, 11, 143, 136,
      140, 138, 215, 5, 0])]"

text \<open>The 65 streams are checked in four groups, to keep each evaluation short.\<close>

lemma "\<forall>(n, z) \<in> set (take 16 mixed_vectors). inflate z = Some (take n mixed_pat)"
  by eval

lemma "\<forall>(n, z) \<in> set (take 16 (drop 16 mixed_vectors)). inflate z = Some (take n mixed_pat)"
  by eval

lemma "\<forall>(n, z) \<in> set (take 16 (drop 32 mixed_vectors)). inflate z = Some (take n mixed_pat)"
  by eval

lemma "\<forall>(n, z) \<in> set (drop 48 mixed_vectors). inflate z = Some (take n mixed_pat)"
  by eval

subsection \<open>Output of Gzip for all three block types\<close>

text \<open>
  The start of Gzip's \<open>algorithm.doc\<close>, \<open>gzip -1\<close> (dynamic block).
\<close>

definition doc_1 :: "byte list" where
  "doc_1 = [101, 84, 193, 110, 219, 48, 12, 189, 235, 43, 120, 107, 10, 100, 6, 218, 98, 200, 118, 44, 208,
    195, 138, 245, 88, 96, 64, 135, 29, 24, 155, 142, 133, 202, 146, 39, 201, 73, 211, 175, 223,
    163, 100, 99, 233, 118, 9, 2, 153, 124, 124, 124, 124, 228, 77, 67, 247, 238, 16, 162, 205,
    195, 104, 204, 243, 32, 212, 73, 239, 56, 219, 224, 137, 215, 15, 52, 39, 233, 104, 127, 166,
    119, 59, 17, 251, 142, 14, 250, 199, 38, 98, 58, 114, 180, 53, 58, 244, 230, 73, 198, 73, 220,
    167, 23, 123, 164, 155, 175, 187, 29, 253, 124, 122, 217, 237, 126, 53, 68, 143, 153, 122, 235,
    187, 68, 221, 60, 57, 219, 114, 6, 92, 202, 209, 250, 67, 34, 235, 77, 70, 89, 235, 167, 57,
    83, 199, 153, 17, 175, 60, 146, 180, 1, 165, 66, 219, 206, 49, 138, 111, 133, 66, 143, 130, 53,
    77, 139, 71, 153, 28, 183, 149, 24, 155, 41, 88, 159, 37, 82, 14, 164, 112, 83, 148, 163, 13,
    115, 90, 226, 183, 192, 47, 239, 125, 136, 99, 5, 154, 216, 70, 218, 116, 54, 101, 6, 248, 214,
    56, 241, 135, 60, 92, 163, 250, 195, 242, 134, 254, 162, 144, 179, 163, 85, 190, 0, 190, 187,
    253, 14, 21, 178, 164, 109, 81, 161, 102, 124, 136, 50, 136, 186, 253, 252, 165, 70, 53, 244,
    99, 16, 200, 184, 114, 238, 130, 36, 242, 33, 215, 158, 0, 113, 62, 13, 130, 10, 11, 181, 149,
    178, 185, 40, 99, 179, 118, 42, 96, 160, 20, 88, 21, 79, 242, 123, 94, 229, 112, 96, 22, 217,
    173, 229, 104, 243, 168, 93, 218, 100, 58, 73, 109, 180, 147, 142, 113, 75, 87, 85, 179, 43,
    26, 231, 148, 105, 47, 148, 249, 85, 121, 1, 13, 191, 113, 111, 115, 228, 120, 254, 0, 92, 187,
    52, 58, 107, 212, 87, 206, 81, 20, 165, 93, 148, 152, 48, 187, 204, 123, 39, 212, 14, 28, 25,
    207, 49, 53, 215, 198, 60, 85, 66, 137, 66, 164, 145, 115, 59, 208, 165, 72, 109, 24, 209, 100,
    82, 51, 157, 96, 56, 10, 94, 232, 219, 220, 247, 35, 120, 228, 40, 82, 100, 53, 53, 111, 29,
    76, 149, 247, 223, 76, 6, 37, 104, 87, 178, 154, 98, 23, 205, 175, 177, 41, 135, 40, 157, 129,
    170, 76, 154, 7, 118, 84, 198, 206, 185, 88, 0, 3, 143, 152, 65, 79, 194, 224, 183, 119, 161,
    125, 173, 16, 229, 111, 162, 22, 108, 6, 62, 138, 14, 200, 36, 251, 46, 180, 145, 183, 86, 38,
    205, 94, 32, 46, 232, 168, 99, 21, 190, 52, 83, 16, 170, 204, 189, 142, 206, 27, 62, 178, 117,
    69, 168, 81, 198, 16, 207, 240, 215, 125, 173, 169, 194, 66, 182, 209, 250, 178, 14, 176, 130,
    47, 251, 213, 73, 125, 69, 55, 165, 158, 205, 230, 20, 102, 135, 253, 19, 221, 195, 126, 118,
    106, 197, 218, 196, 42, 67, 173, 91, 52, 237, 33, 240, 80, 116, 73, 13, 109, 158, 97, 6, 20,
    50, 41, 140, 114, 82, 246, 9, 110, 118, 92, 214, 100, 109, 66, 231, 246, 240, 255, 94, 170,
    247, 251, 48, 195, 1, 115, 194, 162, 66, 204, 129, 21, 89, 155, 209, 163, 225, 150, 149, 93,
    247, 24, 251, 95, 103, 77, 119, 101, 111, 172, 79, 18, 213, 46, 139, 189, 63, 100, 87, 44, 156,
    4, 121, 83, 29, 148, 202, 172, 177, 16, 178, 92, 3, 47, 111, 25, 56, 197, 134, 13, 61, 246,
    101, 112, 5, 1, 126, 3, 160, 10, 174, 70, 7, 248, 2, 161, 30, 197, 249, 201, 103, 152, 200, 57,
    179, 178, 90, 138, 215, 44, 109, 169, 56, 2, 254, 168, 14, 212, 83, 81, 239, 139, 78, 75, 47,
    80, 77, 172, 78, 212, 175, 46, 248, 3, 172, 191, 184, 25, 21, 147, 56, 209, 53, 104, 234, 185,
    252, 75, 106, 113, 159, 112, 108, 7, 224, 151, 9, 169, 112, 101, 44, 10, 53, 6, 224, 68, 105,
    197, 175, 101, 112, 72, 114, 48, 61, 31, 209, 78, 26, 193, 155, 46, 108, 15, 229, 243, 128, 11,
    166, 219, 74, 220, 29, 25, 27, 119, 40, 87, 80, 193, 214, 189, 193, 41, 8, 29, 202, 52, 229,
    120, 127, 96, 243, 7]"

lemma "inflate doc_1 = Some (str ''1. Algorithm'' @ [10, 10] @
    str ''The deflation algorithm used by zip and gzip is a variation of'' @ [10] @
    str ''Lempel-Ziv 1977 [LZ77].  It finds duplicated strings in'' @ [10] @
    str ''the input data.  The second occurrence of a string is replaced by a'' @ [10] @
    str ''pointer to the previous string, in the form of a pair (distance,'' @ [10] @
    str ''length).  Distances are limited to 32K bytes, and lengths are limited'' @ [10] @
    str ''to 258 bytes. When a string does not occur anywhere in the previous'' @ [10] @
    str ''32K bytes, it is emitted as a sequence of literal bytes.  (In this'' @ [10] @
    str ''description, '' @ [39] @ str ''string'' @ [39] @
    str '' must be taken as an arbitrary sequence of bytes,'' @ [10] @
    str ''and is not restricted to printable characters.)'' @ [10, 10] @
    str ''Literals or match lengths are compressed with one Huffman tree, and'' @ [10] @
    str ''match distances are compressed with another tree. The trees are stored'' @ [10] @
    str ''in a compact form at the start of each block. The blocks can have any'' @ [10] @
    str ''size (except that the compressed data for one block must fit in'' @ [10] @
    str ''available memory). A block is terminated when zip determines that it'' @ [10] @
    str ''would be useful to start another block with fresh trees. (This is'' @ [10] @
    str ''somewhat similar to compress.)'' @ [10, 10] @
    str ''Duplicated strings are found using a hash table. All input strings of'' @ [10] @
    str ''length 3 are inserted in the hash table. A hash index is computed for'' @ [10] @
    str ''the next 3 bytes. If the hash chain for this index is not empty, all'' @ [10] @
    str ''strings in the chain are compared with the current input string, and'' @ [10] @
    str ''the longest match is selected.'' @ [10, 10] @
    str ''The hash chains are searched starting with the most recent strings, to'' @ [10] @
    str ''favor small distances and thus take advantage of the Huffman encoding.'' @ [10] @
    str ''The hash chains a'')"
  by eval

text \<open>
  The start of Gzip's \<open>algorithm.doc\<close>, \<open>gzip -6\<close> (dynamic block).
\<close>

definition doc_6 :: "byte list" where
  "doc_6 = [101, 84, 193, 110, 219, 48, 12, 189, 235, 43, 120, 91, 10, 100, 1, 218, 98, 200, 118, 44, 208,
    195, 138, 245, 88, 96, 64, 135, 29, 24, 155, 142, 133, 202, 146, 39, 201, 73, 211, 175, 223,
    163, 100, 47, 205, 122, 105, 29, 155, 124, 124, 124, 124, 228, 245, 134, 238, 220, 62, 68, 155,
    251, 193, 152, 167, 94, 168, 149, 206, 113, 182, 193, 19, 47, 31, 104, 74, 210, 210, 238, 68,
    111, 118, 36, 246, 45, 237, 245, 193, 38, 98, 58, 112, 180, 53, 58, 116, 230, 81, 134, 81, 220,
    231, 103, 123, 160, 235, 111, 219, 45, 253, 122, 124, 222, 110, 127, 111, 136, 30, 50, 117,
    214, 183, 137, 218, 105, 116, 182, 225, 12, 184, 148, 163, 245, 251, 68, 214, 155, 140, 178,
    214, 143, 83, 166, 150, 51, 35, 94, 121, 36, 105, 2, 74, 133, 166, 153, 98, 20, 223, 8, 42,
    160, 96, 77, 211, 226, 81, 70, 199, 77, 37, 198, 102, 12, 214, 103, 137, 148, 3, 41, 220, 24,
    229, 96, 195, 148, 230, 248, 53, 240, 203, 251, 46, 196, 161, 2, 141, 108, 35, 173, 90, 155,
    50, 3, 124, 109, 156, 248, 125, 238, 175, 80, 253, 126, 126, 135, 254, 162, 144, 179, 131, 85,
    190, 0, 190, 189, 249, 129, 98, 89, 210, 186, 168, 80, 51, 46, 162, 12, 162, 110, 190, 124,
    173, 81, 27, 250, 217, 139, 63, 115, 110, 3, 32, 125, 200, 181, 39, 64, 156, 142, 189, 68, 89,
    168, 45, 148, 205, 187, 50, 54, 107, 167, 2, 108, 165, 192, 170, 120, 146, 63, 211, 34, 135,
    67, 205, 200, 110, 41, 71, 171, 7, 133, 178, 201, 180, 146, 154, 104, 71, 29, 204, 154, 62,
    213, 250, 159, 104, 152, 82, 166, 157, 80, 230, 23, 229, 5, 52, 252, 141, 59, 155, 35, 199,
    211, 5, 112, 45, 111, 180, 75, 91, 57, 71, 81, 148, 102, 86, 98, 4, 96, 230, 157, 19, 106, 122,
    142, 140, 215, 49, 109, 174, 140, 121, 172, 132, 18, 133, 72, 3, 231, 166, 191, 16, 169, 9, 3,
    154, 76, 106, 166, 35, 124, 69, 193, 11, 125, 159, 186, 110, 0, 143, 28, 69, 138, 172, 166,
    230, 181, 23, 67, 248, 63, 147, 65, 169, 215, 105, 35, 107, 83, 236, 162, 79, 53, 54, 229, 16,
    49, 9, 171, 202, 107, 30, 216, 213, 177, 115, 46, 58, 3, 55, 102, 109, 82, 24, 117, 118, 46,
    52, 47, 21, 162, 60, 38, 106, 192, 166, 231, 131, 232, 128, 76, 178, 111, 66, 43, 121, 109,
    100, 212, 236, 25, 226, 29, 29, 117, 172, 194, 151, 102, 10, 66, 149, 185, 211, 209, 121, 195,
    7, 182, 174, 8, 53, 200, 16, 226, 9, 254, 186, 155, 195, 32, 44, 196, 26, 172, 47, 235, 112,
    84, 171, 232, 90, 181, 82, 223, 162, 155, 82, 207, 102, 115, 12, 147, 107, 117, 112, 216, 195,
    110, 114, 58, 128, 218, 196, 34, 67, 5, 44, 202, 116, 224, 213, 87, 53, 54, 180, 122, 130, 25,
    80, 200, 164, 48, 200, 81, 209, 18, 124, 234, 184, 172, 201, 210, 132, 206, 237, 254, 227, 94,
    170, 148, 93, 152, 224, 128, 41, 169, 123, 25, 162, 40, 178, 54, 163, 71, 195, 205, 43, 187,
    196, 99, 255, 235, 172, 233, 182, 228, 90, 159, 36, 42, 224, 108, 239, 139, 236, 250, 11, 39,
    65, 94, 85, 7, 165, 50, 105, 44, 132, 44, 215, 192, 203, 107, 6, 206, 236, 235, 135, 238, 140,
    0, 191, 1, 80, 5, 207, 165, 183, 5, 66, 61, 138, 243, 147, 79, 48, 145, 115, 230, 124, 93, 234,
    192, 74, 214, 226, 36, 252, 159, 125, 84, 190, 149, 251, 146, 47, 218, 169, 78, 212, 175, 46,
    248, 61, 172, 63, 187, 25, 133, 146, 56, 209, 53, 216, 212, 115, 121, 38, 53, 187, 79, 56, 54,
    125, 209, 17, 19, 82, 225, 254, 21, 26, 66, 210, 61, 106, 180, 216, 204, 111, 141, 65, 152,
    142, 15, 104, 39, 13, 224, 253, 222, 246, 80, 62, 247, 184, 96, 186, 173, 196, 237, 129, 177,
    113, 251, 178, 157, 10, 182, 236, 13, 54, 54, 180, 128, 218, 124, 100, 243, 23]"

lemma "inflate doc_6 = Some (str ''1. Algorithm'' @ [10, 10] @
    str ''The deflation algorithm used by zip and gzip is a variation of'' @ [10] @
    str ''Lempel-Ziv 1977 [LZ77].  It finds duplicated strings in'' @ [10] @
    str ''the input data.  The second occurrence of a string is replaced by a'' @ [10] @
    str ''pointer to the previous string, in the form of a pair (distance,'' @ [10] @
    str ''length).  Distances are limited to 32K bytes, and lengths are limited'' @ [10] @
    str ''to 258 bytes. When a string does not occur anywhere in the previous'' @ [10] @
    str ''32K bytes, it is emitted as a sequence of literal bytes.  (In this'' @ [10] @
    str ''description, '' @ [39] @ str ''string'' @ [39] @
    str '' must be taken as an arbitrary sequence of bytes,'' @ [10] @
    str ''and is not restricted to printable characters.)'' @ [10, 10] @
    str ''Literals or match lengths are compressed with one Huffman tree, and'' @ [10] @
    str ''match distances are compressed with another tree. The trees are stored'' @ [10] @
    str ''in a compact form at the start of each block. The blocks can have any'' @ [10] @
    str ''size (except that the compressed data for one block must fit in'' @ [10] @
    str ''available memory). A block is terminated when zip determines that it'' @ [10] @
    str ''would be useful to start another block with fresh trees. (This is'' @ [10] @
    str ''somewhat similar to compress.)'' @ [10, 10] @
    str ''Duplicated strings are found using a hash table. All input strings of'' @ [10] @
    str ''length 3 are inserted in the hash table. A hash index is computed for'' @ [10] @
    str ''the next 3 bytes. If the hash chain for this index is not empty, all'' @ [10] @
    str ''strings in the chain are compared with the current input string, and'' @ [10] @
    str ''the longest match is selected.'' @ [10, 10] @
    str ''The hash chains are searched starting with the most recent strings, to'' @ [10] @
    str ''favor small distances and thus take advantage of the Huffman encoding.'' @ [10] @
    str ''The hash chains a'')"
  by eval

text \<open>
  The start of Gzip's \<open>algorithm.doc\<close>, \<open>gzip -9\<close> (dynamic block).
\<close>

definition doc_9 :: "byte list" where
  "doc_9 = [101, 84, 193, 110, 219, 48, 12, 189, 235, 43, 120, 91, 10, 100, 1, 218, 98, 200, 118, 44, 208,
    195, 138, 245, 88, 96, 64, 135, 29, 24, 155, 142, 133, 202, 146, 39, 201, 73, 211, 175, 223,
    163, 100, 47, 205, 122, 105, 29, 155, 124, 124, 124, 124, 228, 245, 134, 238, 220, 62, 68, 155,
    251, 193, 152, 167, 94, 168, 149, 206, 113, 182, 193, 19, 47, 31, 104, 74, 210, 210, 238, 68,
    111, 118, 36, 246, 45, 237, 245, 193, 38, 98, 58, 112, 180, 53, 58, 116, 230, 81, 134, 81, 220,
    231, 103, 123, 160, 235, 111, 219, 45, 253, 122, 124, 222, 110, 127, 111, 136, 30, 50, 117,
    214, 183, 137, 218, 105, 116, 182, 225, 12, 184, 148, 163, 245, 251, 68, 214, 155, 140, 178,
    214, 143, 83, 166, 150, 51, 35, 94, 121, 36, 105, 2, 74, 133, 166, 153, 98, 20, 223, 8, 42,
    160, 96, 77, 211, 226, 81, 70, 199, 77, 37, 198, 102, 12, 214, 103, 137, 148, 3, 41, 220, 24,
    229, 96, 195, 148, 230, 248, 53, 240, 203, 251, 46, 196, 161, 2, 141, 108, 35, 173, 90, 155,
    50, 3, 124, 109, 156, 248, 125, 238, 175, 80, 253, 126, 126, 135, 254, 162, 144, 179, 131, 85,
    190, 0, 190, 189, 249, 129, 98, 89, 210, 186, 168, 80, 51, 46, 162, 12, 162, 110, 190, 124,
    173, 81, 27, 250, 217, 139, 63, 115, 110, 3, 32, 125, 200, 181, 39, 64, 156, 142, 189, 68, 89,
    168, 45, 148, 205, 187, 50, 54, 107, 167, 2, 108, 165, 192, 170, 120, 146, 63, 211, 34, 135,
    67, 205, 200, 110, 41, 71, 171, 7, 133, 178, 201, 180, 146, 154, 104, 71, 29, 204, 154, 62,
    213, 250, 159, 104, 152, 82, 166, 157, 80, 230, 23, 229, 5, 52, 252, 141, 59, 155, 35, 199,
    211, 5, 112, 45, 111, 180, 75, 91, 57, 71, 81, 148, 102, 86, 98, 4, 96, 230, 157, 19, 106, 122,
    142, 140, 215, 49, 109, 174, 140, 121, 172, 132, 18, 133, 72, 3, 231, 166, 191, 16, 169, 9, 3,
    154, 76, 106, 166, 35, 124, 69, 193, 11, 125, 159, 186, 110, 0, 143, 28, 69, 138, 172, 166,
    230, 181, 23, 67, 248, 63, 147, 65, 169, 215, 105, 35, 107, 83, 236, 162, 79, 53, 54, 229, 16,
    49, 9, 171, 202, 107, 30, 216, 213, 177, 115, 46, 58, 3, 55, 102, 109, 82, 24, 117, 118, 46,
    52, 47, 21, 162, 60, 38, 106, 192, 166, 231, 131, 232, 128, 76, 178, 111, 66, 43, 121, 109,
    100, 212, 236, 25, 226, 29, 29, 117, 172, 194, 151, 102, 10, 66, 149, 185, 211, 209, 121, 195,
    7, 182, 174, 8, 53, 200, 16, 226, 9, 254, 186, 155, 195, 32, 44, 196, 26, 172, 47, 235, 112,
    84, 171, 232, 90, 181, 82, 223, 162, 155, 82, 207, 102, 115, 12, 147, 107, 117, 112, 216, 195,
    110, 114, 58, 128, 218, 196, 34, 67, 5, 44, 202, 116, 224, 213, 87, 53, 54, 180, 122, 130, 25,
    80, 200, 164, 48, 200, 81, 209, 18, 124, 234, 184, 172, 201, 210, 132, 206, 237, 254, 227, 94,
    170, 148, 93, 152, 224, 128, 41, 169, 123, 25, 162, 40, 178, 54, 163, 71, 195, 205, 43, 187,
    196, 99, 255, 235, 172, 233, 182, 228, 90, 159, 36, 42, 224, 108, 239, 139, 236, 250, 11, 39,
    65, 94, 85, 7, 165, 50, 105, 44, 132, 44, 215, 192, 203, 107, 6, 206, 236, 235, 135, 238, 140,
    0, 191, 1, 80, 5, 207, 165, 183, 5, 66, 61, 138, 243, 147, 79, 48, 145, 115, 230, 124, 93, 234,
    192, 74, 214, 226, 36, 252, 159, 125, 84, 190, 149, 251, 146, 47, 218, 169, 78, 212, 175, 46,
    248, 61, 172, 63, 187, 25, 133, 146, 56, 209, 53, 216, 212, 115, 121, 38, 53, 187, 79, 56, 54,
    125, 209, 17, 19, 82, 225, 254, 21, 26, 66, 210, 61, 106, 180, 216, 204, 111, 141, 65, 152,
    142, 15, 104, 39, 13, 224, 253, 222, 246, 80, 62, 247, 184, 96, 186, 173, 196, 237, 129, 177,
    113, 251, 178, 157, 10, 182, 236, 13, 54, 54, 180, 128, 218, 124, 100, 243, 23]"

lemma "inflate doc_9 = Some (str ''1. Algorithm'' @ [10, 10] @
    str ''The deflation algorithm used by zip and gzip is a variation of'' @ [10] @
    str ''Lempel-Ziv 1977 [LZ77].  It finds duplicated strings in'' @ [10] @
    str ''the input data.  The second occurrence of a string is replaced by a'' @ [10] @
    str ''pointer to the previous string, in the form of a pair (distance,'' @ [10] @
    str ''length).  Distances are limited to 32K bytes, and lengths are limited'' @ [10] @
    str ''to 258 bytes. When a string does not occur anywhere in the previous'' @ [10] @
    str ''32K bytes, it is emitted as a sequence of literal bytes.  (In this'' @ [10] @
    str ''description, '' @ [39] @ str ''string'' @ [39] @
    str '' must be taken as an arbitrary sequence of bytes,'' @ [10] @
    str ''and is not restricted to printable characters.)'' @ [10, 10] @
    str ''Literals or match lengths are compressed with one Huffman tree, and'' @ [10] @
    str ''match distances are compressed with another tree. The trees are stored'' @ [10] @
    str ''in a compact form at the start of each block. The blocks can have any'' @ [10] @
    str ''size (except that the compressed data for one block must fit in'' @ [10] @
    str ''available memory). A block is terminated when zip determines that it'' @ [10] @
    str ''would be useful to start another block with fresh trees. (This is'' @ [10] @
    str ''somewhat similar to compress.)'' @ [10, 10] @
    str ''Duplicated strings are found using a hash table. All input strings of'' @ [10] @
    str ''length 3 are inserted in the hash table. A hash index is computed for'' @ [10] @
    str ''the next 3 bytes. If the hash chain for this index is not empty, all'' @ [10] @
    str ''strings in the chain are compared with the current input string, and'' @ [10] @
    str ''the longest match is selected.'' @ [10, 10] @
    str ''The hash chains are searched starting with the most recent strings, to'' @ [10] @
    str ''favor small distances and thus take advantage of the Huffman encoding.'' @ [10] @
    str ''The hash chains a'')"
  by eval

text \<open>All byte values in random order, \<open>gzip -9\<close> (stored block).\<close>

definition random_9 :: "byte list" where
  "random_9 = [1, 0, 1, 255, 254, 164, 246, 67, 201, 91, 94, 6, 48, 20, 22, 196, 131, 224, 60, 203, 146, 133, 80,
    245, 167, 173, 214, 4, 36, 58, 87, 64, 132, 2, 10, 240, 14, 51, 219, 24, 88, 52, 112, 233, 107,
    96, 152, 252, 209, 139, 186, 210, 149, 113, 254, 56, 83, 215, 34, 229, 100, 236, 176, 170, 168,
    190, 171, 184, 47, 128, 114, 37, 105, 3, 53, 68, 202, 19, 120, 255, 153, 228, 108, 43, 148,
    134, 143, 35, 9, 84, 251, 38, 182, 72, 249, 166, 75, 195, 163, 144, 95, 239, 103, 213, 177, 85,
    82, 179, 125, 188, 44, 207, 110, 212, 116, 136, 111, 191, 248, 15, 30, 102, 97, 1, 115, 104,
    25, 175, 217, 79, 28, 65, 92, 59, 70, 174, 46, 57, 98, 99, 158, 49, 238, 61, 159, 62, 220, 32,
    197, 244, 155, 130, 21, 138, 74, 123, 235, 140, 181, 86, 137, 5, 208, 193, 142, 243, 135, 77,
    162, 172, 211, 161, 40, 66, 121, 192, 101, 18, 126, 106, 73, 39, 226, 150, 17, 54, 12, 129,
    221, 7, 231, 63, 119, 223, 242, 55, 127, 230, 147, 41, 169, 165, 90, 118, 194, 189, 200, 81, 8,
    247, 50, 187, 16, 42, 93, 27, 185, 141, 216, 13, 0, 156, 237, 234, 29, 154, 117, 45, 222, 76,
    250, 204, 33, 160, 11, 198, 180, 199, 69, 232, 183, 145, 124, 31, 26, 253, 218, 23, 227, 78,
    151, 206, 241, 109, 89, 157, 205, 225, 178, 122, 71]"

lemma "inflate random_9 = Some ([164, 246] @ str ''C'' @ [201] @ str ''[^'' @ [6] @ str ''0'' @ [20, 22, 196, 131, 224] @
    str ''<'' @ [203, 146, 133] @ str ''P'' @ [245, 167, 173, 214, 4] @ str ''$:W@'' @
    [132, 2, 10, 240, 14] @ str ''3'' @ [219, 24] @ str ''X4p'' @ [233] @ str ''k'' @
    [96, 152, 252, 209, 139, 186, 210, 149] @ str ''q'' @ [254] @ str ''8S'' @ [215, 34, 229] @
    str ''d'' @ [236, 176, 170, 168, 190, 171, 184] @ str ''/'' @ [128] @ str ''r%i'' @ [3] @
    str ''5D'' @ [202, 19] @ str ''x'' @ [255, 153, 228] @ str ''l+'' @ [148, 134, 143] @
    str ''#'' @ [9] @ str ''T'' @ [251] @ str ''&'' @ [182] @ str ''H'' @ [249, 166] @
    str ''K'' @ [195, 163, 144] @ str ''_'' @ [239] @ str ''g'' @ [213, 177] @ str ''UR'' @
    [179] @ str ''}'' @ [188] @ str '','' @ [207] @ str ''n'' @ [212] @ str ''t'' @ [136] @
    str ''o'' @ [191, 248, 15, 30] @ str ''fa'' @ [1] @ str ''sh'' @ [25, 175, 217] @
    str ''O'' @ [28] @ str ''A'' @ [92] @ str '';F'' @ [174] @ str ''.9bc'' @ [158] @
    str ''1'' @ [238] @ str ''='' @ [159] @ str ''>'' @ [220] @ str '' '' @
    [197, 244, 155, 130, 21, 138] @ str ''J{'' @ [235, 140, 181] @ str ''V'' @
    [137, 5, 208, 193, 142, 243, 135] @ str ''M'' @ [162, 172, 211, 161] @ str ''(By'' @ [192] @
    str ''e'' @ [18] @ str ''~jI'' @ [39, 226, 150, 17] @ str ''6'' @ [12, 129, 221, 7, 231] @
    str ''?w'' @ [223, 242] @ str ''7'' @ [127, 230, 147] @ str '')'' @ [169, 165] @
    str ''Zv'' @ [194, 189, 200] @ str ''Q'' @ [8, 247] @ str ''2'' @ [187, 16] @ str ''*]'' @
    [27, 185, 141, 216, 13, 0, 156, 237, 234, 29, 154] @ str ''u-'' @ [222] @ str ''L'' @
    [250, 204] @ str ''!'' @ [160, 11, 198, 180, 199] @ str ''E'' @ [232, 183, 145] @
    str ''|'' @ [31, 26, 253, 218, 23, 227] @ str ''N'' @ [151, 206, 241] @ str ''mY'' @
    [157, 205, 225, 178] @ str ''zG'')"
  by eval

text \<open>A short repetition, \<open>gzip -1\<close> (fixed block, overlapping copy).\<close>

definition abc_1 :: "byte list" where
  "abc_1 = [75, 76, 74, 78, 4, 35, 0]"

lemma "inflate abc_1 = Some (str ''abcabcabc'')"
  by eval

text \<open>
  A run of 1000 bytes, \<open>gzip -6\<close> (matches of length 258 at distance 1).
\<close>

definition run_6 :: "byte list" where
  "run_6 = [75, 76, 28, 5, 163, 96, 20, 12, 119, 0, 0]"

lemma "inflate run_6 = Some (str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'' @
    str ''aaaaaaaaaaaaaaaaaaaa'')"
  by eval

text \<open>All byte values three times, \<open>gzip -9\<close> (distance 256).\<close>

definition bytes_9 :: "byte list" where
  "bytes_9 = [99, 96, 100, 98, 102, 97, 101, 99, 231, 224, 228, 226, 230, 225, 229, 227, 23, 16, 20, 18, 22, 17,
    21, 19, 151, 144, 148, 146, 150, 145, 149, 147, 87, 80, 84, 82, 86, 81, 85, 83, 215, 208, 212,
    210, 214, 209, 213, 211, 55, 48, 52, 50, 54, 49, 53, 51, 183, 176, 180, 178, 182, 177, 181,
    179, 119, 112, 116, 114, 118, 113, 117, 115, 247, 240, 244, 242, 246, 241, 245, 243, 15, 8, 12,
    10, 14, 9, 13, 11, 143, 136, 140, 138, 142, 137, 141, 139, 79, 72, 76, 74, 78, 73, 77, 75, 207,
    200, 204, 202, 206, 201, 205, 203, 47, 40, 44, 42, 46, 41, 45, 43, 175, 168, 172, 170, 174,
    169, 173, 171, 111, 104, 108, 106, 110, 105, 109, 107, 239, 232, 236, 234, 238, 233, 237, 235,
    159, 48, 113, 210, 228, 41, 83, 167, 77, 159, 49, 115, 214, 236, 57, 115, 231, 205, 95, 176,
    112, 209, 226, 37, 75, 151, 45, 95, 177, 114, 213, 234, 53, 107, 215, 173, 223, 176, 113, 211,
    230, 45, 91, 183, 109, 223, 177, 115, 215, 238, 61, 123, 247, 237, 63, 112, 240, 208, 225, 35,
    71, 143, 29, 63, 113, 242, 212, 233, 51, 103, 207, 157, 191, 112, 241, 210, 229, 43, 87, 175,
    93, 191, 113, 243, 214, 237, 59, 119, 239, 221, 127, 240, 240, 209, 227, 39, 79, 159, 61, 127,
    241, 242, 213, 235, 55, 111, 223, 189, 255, 240, 241, 211, 231, 47, 95, 191, 125, 255, 241,
    243, 215, 239, 63, 127, 255, 253, 103, 24, 245, 255, 136, 246, 63, 0]"

lemma "inflate bytes_9 = Some ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31] @
    str '' !'' @ [34] @ str ''#$%&'' @ [39] @
    str ''()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ['' @ [92] @ str '']^_'' @ [96] @
    str ''abcdefghijklmnopqrstuvwxyz{|}~'' @
    [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145,
    146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163,
    164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
    182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199,
    200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217,
    218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235,
    236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253,
    254, 255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31] @
    str '' !'' @ [34] @ str ''#$%&'' @ [39] @
    str ''()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ['' @ [92] @ str '']^_'' @ [96] @
    str ''abcdefghijklmnopqrstuvwxyz{|}~'' @
    [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145,
    146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163,
    164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
    182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199,
    200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217,
    218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235,
    236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253,
    254, 255, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 26, 27, 28, 29, 30, 31] @
    str '' !'' @ [34] @ str ''#$%&'' @ [39] @
    str ''()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ['' @ [92] @ str '']^_'' @ [96] @
    str ''abcdefghijklmnopqrstuvwxyz{|}~'' @
    [127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145,
    146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163,
    164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
    182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199,
    200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217,
    218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235,
    236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253,
    254, 255])"
  by eval

subsection \<open>Hand-made streams\<close>

text \<open>Accepted streams.\<close>

text \<open>An empty final stored block.\<close>

definition empty_stored :: "byte list" where
  "empty_stored = [1, 0, 0, 255, 255]"

lemma "inflate empty_stored = Some ([])"
  by eval

text \<open>An empty final fixed block.\<close>

definition empty_fixed :: "byte list" where
  "empty_fixed = [3, 0]"

lemma "inflate empty_fixed = Some ([])"
  by eval

text \<open>A stored, a fixed and a stored block; the copy reaches into the first block.\<close>

definition three_blocks :: "byte list" where
  "three_blocks = [0, 2, 0, 253, 255, 97, 98, 74, 6, 33, 64, 0, 1, 0, 254, 255, 33]"

lemma "inflate three_blocks = Some (str ''abcabca!'')"
  by eval

text \<open>
  A stored block after a fixed block: the stored block starts at the next byte boundary.
\<close>

definition stored_padding :: "byte list" where
  "stored_padding = [170, 0, 4, 2, 0, 253, 255, 121, 122]"

lemma "inflate stored_padding = Some (str ''xyz'')"
  by eval

text \<open>
  Lengths at the ends of the ranges of the length codes, among them 257 (code 284 with extra bits
  30) and 258 (code 285).
\<close>

definition fixed_lengths :: "byte list" where
  "fixed_lengths = [43, 4, 2, 4, 64, 2, 3, 15, 70, 0, 24, 241, 96, 20, 0, 0]"

lemma "inflate fixed_lengths = Some (str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'' @
    str ''qqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqqq'')"
  by eval

text \<open>Distances at the ends of the ranges of the distance codes, up to 300.\<close>

definition fixed_distances :: "byte list" where
  "fixed_distances = [91, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116,
    233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210,
    165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75,
    151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46,
    93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186,
    116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233,
    210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165,
    75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151,
    46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93,
    186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116,
    233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210,
    165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75,
    151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46,
    93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186,
    116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233,
    210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 210, 165,
    75, 151, 46, 93, 186, 116, 233, 210, 165, 75, 151, 46, 93, 186, 116, 233, 82, 32, 0, 66, 32, 6,
    18, 64, 26, 200, 0, 138, 3, 37, 128, 254, 7, 6, 0, 48, 172, 0]"

lemma "inflate fixed_distances = Some ([165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165, 165,
    165, 165, 165, 165, 165, 165, 165, 165])"
  by eval

text \<open>Literals at the ends of the two ranges of 8- and 9-bit fixed codes.\<close>

definition fixed_literals :: "byte list" where
  "fixed_literals = [99, 232, 159, 240, 31, 0]"

lemma "inflate fixed_literals = Some ([0, 143, 144, 255])"
  by eval

text \<open>
  A dynamic block with codes for a, b, c, end of block and length 3, and a single distance code of
  length 1, which Gzip accepts although the code is incomplete.
\<close>

definition dynamic_abc :: "byte list" where
  "dynamic_abc = [237, 192, 1, 4, 0, 0, 0, 131, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252, 0, 0, 0, 48, 236, 6]"

lemma "inflate dynamic_abc = Some (str ''abcccc'')"
  by eval

text \<open>A dynamic block without distance codes.\<close>

definition dynamic_no_dist :: "byte list" where
  "dynamic_no_dist = [237, 128, 1, 4, 0, 0, 0, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 32, 6]"

lemma "inflate dynamic_no_dist = Some (str ''ca'')"
  by eval

text \<open>Code lengths sent with runs of zeros (codes 17 and 18) of 3 to 138 zeros.\<close>

definition dynamic_runs :: "byte list" where
  "dynamic_runs = [237, 192, 129, 0, 0, 0, 0, 131, 48, 214, 202, 223, 225, 23, 153, 220, 0]"

lemma "inflate dynamic_runs = Some (str ''baaaa'')"
  by eval

text \<open>The previous length repeated (code 16).\<close>

definition dynamic_repeat :: "byte list" where
  "dynamic_repeat = [13, 193, 5, 13, 0, 0, 0, 2, 176, 172, 104, 255, 8, 176, 23, 55]"

lemma "inflate dynamic_repeat = Some (str ''fafaf'')"
  by eval

text \<open>
  Code 16 as the first code length repeats length 0, as in Gzip (RFC 1951 leaves this undefined;
  zlib rejects it).
\<close>

definition repeat_first :: "byte list" where
  "repeat_first = [13, 193, 5, 13, 0, 0, 0, 2, 48, 105, 138, 246, 143, 0, 59, 52]"

lemma "inflate repeat_first = Some (str ''ac'')"
  by eval

text \<open>
  A run of code 16 that continues from the literal/length lengths into the distance lengths.
\<close>

definition repeat_across :: "byte list" where
  "repeat_across = [13, 71, 133, 0, 0, 0, 0, 98, 205, 31, 161, 251, 3, 207, 1]"

lemma "inflate repeat_across = Some (str ''a'' @ [251] @ str ''a'' @ [251] @ str ''a'')"
  by eval

text \<open>Rejected streams.\<close>

text \<open>Block type 3.\<close>

definition btype_3 :: "byte list" where
  "btype_3 = [7, 0, 0]"

lemma "inflate btype_3 = None"
  by eval

text \<open>A stored block whose NLEN is not the complement of LEN.\<close>

definition stored_nlen :: "byte list" where
  "stored_nlen = [1, 2, 0, 0, 0, 97, 98]"

lemma "inflate stored_nlen = None"
  by eval

text \<open>A stored block with fewer bytes than LEN (Gzip: unexpected end of file)\<close>

definition stored_short :: "byte list" where
  "stored_short = [1, 4, 0, 251, 255, 97, 98, 99]"

lemma "inflate stored_short = None"
  by eval

text \<open>Literal/length symbol 286 in a fixed block.\<close>

definition fixed_286 :: "byte list" where
  "fixed_286 = [75, 28, 3, 0]"

lemma "inflate fixed_286 = None"
  by eval

text \<open>Distance symbol 30 in a fixed block.\<close>

definition fixed_dist_30 :: "byte list" where
  "fixed_dist_30 = [75, 4, 62, 0]"

lemma "inflate fixed_dist_30 = None"
  by eval

text \<open>A fixed block without end of block code (Gzip: unexpected end of file)\<close>

definition no_eob :: "byte list" where
  "no_eob = [75, 4]"

lemma "inflate no_eob = None"
  by eval

text \<open>
  A stream that ends after a block that is not final (Gzip: unexpected end of file)
\<close>

definition not_final :: "byte list" where
  "not_final = [74, 4, 0]"

lemma "inflate not_final = None"
  by eval

text \<open>A dynamic block with 287 literal/length codes.\<close>

definition hlit_287 :: "byte list" where
  "hlit_287 = [245, 192, 1, 4, 0, 0, 0, 131, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252, 0, 0, 0, 96, 12]"

lemma "inflate hlit_287 = None"
  by eval

text \<open>An incomplete literal/length code (three codes of length 2).\<close>

definition incomplete_lit :: "byte list" where
  "incomplete_lit = [237, 192, 1, 4, 0, 0, 0, 194, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 119, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 24, 1]"

lemma "inflate incomplete_lit = None"
  by eval

text \<open>An over-subscribed code length code (three codes of length 1).\<close>

definition oversubscribed_cl :: "byte list" where
  "oversubscribed_cl = [237, 128, 129, 4, 0, 0, 0, 64, 48]"

lemma "inflate oversubscribed_cl = None"
  by eval

text \<open>Code lengths running past the number of codes.\<close>

definition run_too_long :: "byte list" where
  "run_too_long = [237, 0, 128, 192, 223, 223, 159, 1]"

lemma "inflate run_too_long = None"
  by eval

text \<open>An incomplete distance code with codes of length 2.\<close>

definition incomplete_dist :: "byte list" where
  "incomplete_dist = [237, 130, 1, 4, 0, 0, 0, 130, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 0, 0, 0, 80, 113, 6]"

lemma "inflate incomplete_dist = None"
  by eval

text \<open>A copy before any output.\<close>

definition dist_too_far :: "byte list" where
  "dist_too_far = [3, 2, 0]"

lemma "inflate dist_too_far = None"
  by eval

text \<open>A copy from before the start of the output.\<close>

definition dist_past_start :: "byte list" where
  "dist_past_start = [75, 76, 2, 34, 0]"

lemma "inflate dist_past_start = None"
  by eval

text \<open>
  Gzip checks distances against the amount of output only while its window is still fresh, i.e.
  in the first 32 KiB of output (\<open>if (fresh && w <= d) return 1\<close>). This suffices: distances
  are at most 32768, so after that point no copy can reach before the start of the output. Gzip
  and the specification therefore reject the same streams for this reason.
\<close>

end
