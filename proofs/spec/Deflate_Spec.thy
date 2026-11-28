theory Deflate_Spec
  imports
    "HOL-Library.Word"
    "HOL-Library.Sublist"
    "HOL-Library.Monad_Syntax"
begin

section \<open>Abstract specification of DEFLATE (RFC 1951)\<close>

text \<open>
  The specification follows RFC 1951, restricted to the streams that Gzip's decoder accepts:
  Huffman codes must be complete, except that the distance code of fixed blocks is incomplete
  and that a code with a single symbol of length 1 (or no symbol at all) is accepted.
  Repeat code 16 at the start of the code lengths repeats length 0, as in Gzip.

  Decoding has two layers: \<open>inflate_blocks\<close> turns a bit stream into LZ77 tokens, and
  \<open>lz_decode\<close> turns tokens into bytes.
\<close>

type_synonym byte = "8 word"

subsection \<open>LZ77 tokens\<close>

datatype token = Lit byte | Copy nat nat \<comment> \<open>length, distance\<close>

fun lz_copy :: "nat \<Rightarrow> nat \<Rightarrow> byte list \<Rightarrow> byte list" where
  "lz_copy 0 d out = out"
| "lz_copy (Suc n) d out = lz_copy n d (out @ [out ! (length out - d)])"

fun lz_decode :: "token list \<Rightarrow> byte list \<Rightarrow> byte list option" where
  "lz_decode [] out = Some out"
| "lz_decode (Lit b # ts) out = lz_decode ts (out @ [b])"
| "lz_decode (Copy l d # ts) out =
     (if d = 0 \<or> length out < d then None else lz_decode ts (lz_copy l d out))"

subsection \<open>Bit streams\<close>

text \<open>Bytes are read least significant bit first.\<close>

definition byte_bits :: "byte \<Rightarrow> bool list" where
  "byte_bits b = map (bit b) [0..<8]"

definition bytes_bits :: "byte list \<Rightarrow> bool list" where
  "bytes_bits bs = concat (map byte_bits bs)"

text \<open>Numbers are stored least significant bit first.\<close>

fun bits_nat :: "bool list \<Rightarrow> nat" where
  "bits_nat [] = 0"
| "bits_nat (b # bs) = of_bool b + 2 * bits_nat bs"

text \<open>\<open>get_bits bs i n\<close> reads an \<open>n\<close>-bit number at position \<open>i\<close>.\<close>

definition get_bits :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option" where
  "get_bits bs i n = (if i + n \<le> length bs then Some (bits_nat (take n (drop i bs)), i + n) else None)"

subsection \<open>Canonical Huffman codes\<close>

text \<open>
  A code is given by the code lengths \<open>ls\<close> of its symbols; length 0 means that the symbol
  does not occur. Codes are sent most significant bit first.
\<close>

definition bl_count :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "bl_count ls n = (if n = 0 then 0 else count_list ls n)"

fun next_code :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "next_code ls 0 = 0"
| "next_code ls (Suc n) = 2 * (next_code ls n + bl_count ls n)"

definition code_of :: "nat list \<Rightarrow> nat \<Rightarrow> nat" where
  "code_of ls s = next_code ls (ls ! s) + length (filter (\<lambda>s'. ls ! s' = ls ! s) [0..<s])"

definition code_bits :: "nat list \<Rightarrow> nat \<Rightarrow> bool list" where
  "code_bits ls s = map (\<lambda>i. bit (code_of ls s) (ls ! s - Suc i)) [0..<ls ! s]"

definition decode_sym :: "nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option" where
  "decode_sym ls bs i =
     (case find (\<lambda>s. ls ! s \<noteq> 0 \<and> prefix (code_bits ls s) (drop i bs)) [0..<length ls] of
        None \<Rightarrow> None
      | Some s \<Rightarrow> Some (s, i + ls ! s))"

text \<open>
  Kraft sum scaled by \<open>2 ^ m\<close>. A code is complete if the sum is \<open>2 ^ m\<close>. Gzip's \<open>huft_build\<close>
  rejects over-subscribed codes (sum \<open>> 2 ^ m\<close>) and reports incomplete codes, which callers reject
  unless the maximal length is at most 1.
\<close>

definition kraft :: "nat \<Rightarrow> nat list \<Rightarrow> nat" where
  "kraft m ls = (\<Sum>l\<leftarrow>ls. if l = 0 then 0 else 2 ^ (m - l))"

definition huft_ok :: "nat list \<Rightarrow> bool" where
  "huft_ok ls \<longleftrightarrow> (let m = fold max ls 0 in
     m \<le> 15 \<and> (kraft m ls = 2 ^ m \<or> (kraft m ls < 2 ^ m \<and> m \<le> 1)))"

subsection \<open>Length and distance codes\<close>

definition len_base :: "nat list" where
  "len_base = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
     35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]"

definition len_extra :: "nat list" where
  "len_extra = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]"

definition dist_base :: "nat list" where
  "dist_base = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
     257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]"

definition dist_extra :: "nat list" where
  "dist_extra = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
     7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]"

definition fixed_lit_lens :: "nat list" where
  "fixed_lit_lens = replicate 144 8 @ replicate 112 9 @ replicate 24 7 @ replicate 8 8"

definition fixed_dist_lens :: "nat list" where
  "fixed_dist_lens = replicate 30 5"

text \<open>Order in which the code length code lengths are sent.\<close>

definition border :: "nat list" where
  "border = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]"

subsection \<open>Blocks\<close>

text \<open>Compressed data of a block with literal/length code \<open>lt\<close> and distance code \<open>dt\<close>.\<close>

partial_function (option) inflate_codes ::
  "nat list \<Rightarrow> nat list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (token list \<times> nat) option"
where
  "inflate_codes lt dt bs i = do {
     (s, i) \<leftarrow> decode_sym lt bs i;
     if s < 256 then do {
       (ts, i) \<leftarrow> inflate_codes lt dt bs i;
       Some (Lit (of_nat s) # ts, i)
     } else if s = 256 then Some ([], i)
     else if s < 286 then do {
       (e, i) \<leftarrow> get_bits bs i (len_extra ! (s - 257));
       (d, i) \<leftarrow> decode_sym dt bs i;
       if d < 30 then do {
         (e', i) \<leftarrow> get_bits bs i (dist_extra ! d);
         (ts, i) \<leftarrow> inflate_codes lt dt bs i;
         Some (Copy (len_base ! (s - 257) + e) (dist_base ! d + e') # ts, i)
       } else None
     } else None
   }"

text \<open>Stored blocks start at the next byte boundary.\<close>

definition get_bytes :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (byte list \<times> nat) option" where
  "get_bytes bs i n = (if i + 8 * n \<le> length bs then
     Some (map (\<lambda>k. of_nat (bits_nat (take 8 (drop (i + 8 * k) bs)))) [0..<n], i + 8 * n)
   else None)"

definition inflate_stored :: "bool list \<Rightarrow> nat \<Rightarrow> (token list \<times> nat) option" where
  "inflate_stored bs i = do {
     (n, i) \<leftarrow> get_bits bs ((i + 7) div 8 * 8) 16;
     (n', i) \<leftarrow> get_bits bs i 16;
     if n' \<noteq> 65535 - n then None else do {
       (xs, i) \<leftarrow> get_bytes bs i n;
       Some (map Lit xs, i)
     }
   }"

text \<open>Code lengths of dynamic blocks, with run-length codes 16, 17, 18.\<close>

partial_function (option) read_lens ::
  "nat list \<Rightarrow> nat \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat list \<Rightarrow> (nat list \<times> nat) option"
where
  "read_lens bt n bs i l acc =
    (if n \<le> length acc then Some (acc, i) else do {
       (s, i) \<leftarrow> decode_sym bt bs i;
       if s < 16 then read_lens bt n bs i s (acc @ [s])
       else if s = 16 then do {
         (r, i) \<leftarrow> get_bits bs i 2;
         if n < length acc + (3 + r) then None
         else read_lens bt n bs i l (acc @ replicate (3 + r) l)
       } else if s = 17 then do {
         (r, i) \<leftarrow> get_bits bs i 3;
         if n < length acc + (3 + r) then None
         else read_lens bt n bs i 0 (acc @ replicate (3 + r) 0)
       } else do {
         (r, i) \<leftarrow> get_bits bs i 7;
         if n < length acc + (11 + r) then None
         else read_lens bt n bs i 0 (acc @ replicate (11 + r) 0)
       }
     })"

fun get_bits_list :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat list \<times> nat) option" where
  "get_bits_list bs i w 0 = Some ([], i)"
| "get_bits_list bs i w (Suc n) = do {
     (x, i) \<leftarrow> get_bits bs i w;
     (xs, i) \<leftarrow> get_bits_list bs i w n;
     Some (x # xs, i)
   }"

text \<open>The code length code: \<open>cl ! j\<close> is the length of symbol \<open>border ! j\<close>.\<close>

definition bl_lens :: "nat list \<Rightarrow> nat list" where
  "bl_lens cl = map (\<lambda>s. case find (\<lambda>j. border ! j = s) [0..<length cl] of
     None \<Rightarrow> 0 | Some j \<Rightarrow> cl ! j) [0..<19]"

definition inflate_dynamic :: "bool list \<Rightarrow> nat \<Rightarrow> (token list \<times> nat) option" where
  "inflate_dynamic bs i = do {
     (hl, i) \<leftarrow> get_bits bs i 5;
     (hd, i) \<leftarrow> get_bits bs i 5;
     (hc, i) \<leftarrow> get_bits bs i 4;
     let nl = 257 + hl; let nd = 1 + hd;
     if 286 < nl \<or> 30 < nd then None else do {
       (cl, i) \<leftarrow> get_bits_list bs i 3 (4 + hc);
       let bt = bl_lens cl;
       if \<not> huft_ok bt then None else do {
         (lens, i) \<leftarrow> read_lens bt (nl + nd) bs i 0 [];
         let lt = take nl lens; let dt = drop nl lens;
         if huft_ok lt \<and> huft_ok dt then inflate_codes lt dt bs i else None
       }
     }
   }"

partial_function (option) inflate_blocks :: "bool list \<Rightarrow> nat \<Rightarrow> (token list \<times> nat) option" where
  "inflate_blocks bs i = do {
     (fin, i) \<leftarrow> get_bits bs i 1;
     (ty, i) \<leftarrow> get_bits bs i 2;
     (ts, i) \<leftarrow>
       (if ty = 0 then inflate_stored bs i
        else if ty = 1 then inflate_codes fixed_lit_lens fixed_dist_lens bs i
        else if ty = 2 then inflate_dynamic bs i
        else None);
     if fin = 1 then Some (ts, i) else do {
       (ts', i) \<leftarrow> inflate_blocks bs i;
       Some (ts @ ts', i)
     }
   }"

declare inflate_codes.simps [code] read_lens.simps [code] inflate_blocks.simps [code]

definition inflate :: "byte list \<Rightarrow> byte list option" where
  "inflate cs = do {
     (ts, _) \<leftarrow> inflate_blocks (bytes_bits cs) 0;
     lz_decode ts []
   }"

end
