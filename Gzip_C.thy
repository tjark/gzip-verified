theory Gzip_C
  imports "AutoCorres2_Main.AutoCorres_Main"
begin

section \<open>Translation of \<^file>\<open>code/gzip_all.c\<close>\<close>

text \<open>
  The C parser translates a single file. \<^file>\<open>code/gzip_all.c\<close> includes Gzip's
  compressor and decompressor (\<^file>\<open>code/gzip_core.c\<close>) and gnulib's CRC-32
  (\<^file>\<open>code/crc.c\<close>, with the table \<^file>\<open>code/crc-sliceby8.h\<close>), so the
  translation covers all code that Gzip runs except gnulib's PCLMUL variant for x86-64.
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

include_C_file "code/gzip_core.h" for "gzip_all.c"
include_C_file "code/gzip_core.c" for "gzip_all.c"
include_C_file "code/crc.h" for "gzip_all.c"
include_C_file "code/crc-sliceby8.h" for "gzip_all.c"
include_C_file "code/crc.c" for "gzip_all.c"
install_C_file "code/gzip_all.c"

init-autocorres "gzip_all.c"

autocorres "gzip_all.c"

end
