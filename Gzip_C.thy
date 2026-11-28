theory Gzip_C
  imports "AutoCorres2_Main.AutoCorres_Main"
begin

section \<open>Translation of \<^file>\<open>code/gzip_core.c\<close>\<close>

include_C_file "code/gzip_core.h" for "gzip_core.c"
install_C_file "code/gzip_core.c"

autocorres "gzip_core.c"

end
