theory Gzip_C
  imports "AutoCorres2_Main.AutoCorres_Main"
begin

section \<open>Translation of \<^file>\<open>code/gzip_all.c\<close>\<close>

text \<open>
  The C parser translates a single file. \<^file>\<open>code/gzip_all.c\<close> includes Gzip's
  compressor and decompressor, extracted from Gzip's \<^file>\<open>code/bits.c\<close>,
  \<^file>\<open>code/trees.c\<close>, \<^file>\<open>code/deflate.c\<close>, \<^file>\<open>code/inflate.c\<close>,
  \<^file>\<open>code/util.c\<close>, \<^file>\<open>code/zip.c\<close>, \<^file>\<open>code/unzip.c\<close> and
  \<^file>\<open>code/gzip.c\<close> (with the headers \<^file>\<open>code/gzip.h\<close> and
  \<^file>\<open>code/tailor.h\<close>), and gnulib's CRC-32 (\<^file>\<open>code/gnulib/crc.c\<close>, with the
  table \<^file>\<open>code/gnulib/crc-sliceby8.h\<close>), so the translation covers all code that
  Gzip runs except gnulib's PCLMUL variant for x86-64.
\<close>

text \<open>The C parser's type of \<open>char\<close>, which is signed on ARM64 and unsigned otherwise.\<close>

if_architecture_context (ARM64)
begin
type_synonym c_char = "8 signed word"
end

if_architecture_context (ARM, ARM_HYP, RISCV64, X64)
begin
type_synonym c_char = "8 word"
end

include_C_file "code/tailor.h" for "gzip_all.c"
include_C_file "code/gzip.h" for "gzip_all.c"
include_C_file "code/gnulib/crc.h" for "gzip_all.c"
include_C_file "code/gnulib/crc-sliceby8.h" for "gzip_all.c"
include_C_file "code/util.c" for "gzip_all.c"
include_C_file "code/bits.c" for "gzip_all.c"
include_C_file "code/trees.c" for "gzip_all.c"
include_C_file "code/deflate.c" for "gzip_all.c"
include_C_file "code/zip.c" for "gzip_all.c"
include_C_file "code/inflate.c" for "gzip_all.c"
include_C_file "code/gzip.c" for "gzip_all.c"
include_C_file "code/unzip.c" for "gzip_all.c"
include_C_file "code/gnulib/crc.c" for "gzip_all.c"
install_C_file "code/gzip_all.c"

init-autocorres "gzip_all.c"

autocorres "gzip_all.c"

end
