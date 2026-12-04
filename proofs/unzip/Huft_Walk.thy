theory Huft_Walk
  imports Bit_Buffer
begin

section \<open>Walking Gzip's multi-level Huffman decoding tables\<close>

text \<open>
  Gzip decodes a Huffman code with a tree of lookup tables in \<open>huft_pool\<close>. An entry is
  \<open>(e, b, n, t)\<close>: \<open>e \<le> 16\<close> marks a leaf (\<open>e\<close> and \<open>n\<close> describe the symbol), \<open>e = 99\<close> an
  invalid code, and \<open>16 < e\<close> a pointer to the table at \<open>t\<close> that is indexed by the next
  \<open>e - 16\<close> bits. In every case \<open>b\<close> bits are consumed.

  \<open>P\<close> is the pool; \<open>None\<close> marks entries outside it. \<open>S\<close> is the (zero-padded) bit stream.
  \<open>walk f P t l S i\<close> looks up the table at \<open>t\<close> with \<open>l\<close> bits at position \<open>i\<close> and returns the
  index of the leaf and the position after the code, following at most \<open>f\<close> tables.

  Each lookup also checks \<open>l \<le> b + 8\<close>: the bits that the lookup reads beyond the code are at
  most 8. Gzip's tables satisfy this, and it bounds the lookahead in the bit buffer, which the
  rewind after the last block relies on.
\<close>

type_synonym ent = "nat \<times> nat \<times> nat \<times> nat"

definition sbits :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
  "sbits S i n = bits_nat (map S [i..<i + n])"

lemma pbits_sbits: "pbits cs i n = sbits (pbit cs) i n"
  by (simp add: pbits_def sbits_def)

fun walk :: "nat \<Rightarrow> (nat \<Rightarrow> ent option) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) option"
where
  "walk 0 P t l S i = None"
| "walk (Suc f) P t l S i =
     (if 16 < l then None else
      case P (t + sbits S i l) of
        None \<Rightarrow> None
      | Some (e, b, n, t') \<Rightarrow>
          if l < b \<or> b + 8 < l then None
          else if e \<le> 16 then Some (t + sbits S i l, i + b)
          else if e = 99 \<or> 32 < e then None
          else walk f P t' (e - 16) S (i + b))"

lemma walk_SomeE:
  assumes "walk f P t l S i = Some (idx, i')"
  obtains f0 e b n t' where "f = Suc f0" "l \<le> 16" "P (t + sbits S i l) = Some (e, b, n, t')" "b \<le> l"
    "l \<le> b + 8"
    "e \<le> 16 \<Longrightarrow> idx = t + sbits S i l \<and> i' = i + b"
    "16 < e \<Longrightarrow> e \<noteq> 99 \<and> e \<le> 32 \<and> walk f0 P t' (e - 16) S (i + b) = Some (idx, i')"
proof (cases f)
  case 0
  then show ?thesis using assms by simp
next
  case (Suc f0)
  show ?thesis
  proof (cases "P (t + sbits S i l)")
    case None
    then show ?thesis using assms Suc by (simp split: if_splits)
  next
    case (Some x)
    obtain e b n t' where x: "x = (e, b, n, t')"
      by (cases x) auto
    show ?thesis
      using assms Suc Some x
      by (intro that[of f0 e b n t']) (auto split: if_splits)
  qed
qed

end
