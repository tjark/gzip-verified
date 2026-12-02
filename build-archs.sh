#!/usr/bin/env bash
#
# Build the Gzip session once for each AutoCorres2 target architecture.
#
# Usage: ./build-archs.sh [ARCH ...] [-- ISABELLE_BUILD_OPTION ...]
#
# ARCH is one of ARM, ARM_HYP, ARM64, RISCV64, X64 (default: all five).
# Options after "--" are passed to "isabelle build", e.g. "-- -v -o threads=8".
# Set ISABELLE to the isabelle executable if it is not on the PATH.
#
# AutoCorres2 fixes the architecture from the environment variable L4V_ARCH
# when its heap is built, and Isabelle's up-to-date check of heaps ignores
# environment variables. Each architecture therefore needs its own heap
# directory; see "Other architectures" in README.md for the setting.

set -u

ISABELLE="${ISABELLE:-isabelle}"
ALL_ARCHS=(ARM ARM_HYP ARM64 RISCV64 X64)

archs=()
while [ $# -gt 0 ] && [ "$1" != "--" ]; do
  archs+=("$1")
  shift
done
[ $# -gt 0 ] && shift
[ ${#archs[@]} -eq 0 ] && archs=("${ALL_ARCHS[@]}")

for arch in "${archs[@]}"; do
  case " ${ALL_ARCHS[*]} " in
    *" $arch "*) ;;
    *) echo "unknown architecture: $arch (known: ${ALL_ARCHS[*]})" >&2; exit 2 ;;
  esac
done

heaps () { L4V_ARCH="$1" "$ISABELLE" getenv -b ISABELLE_HEAPS; }

default_heaps="$(heaps ARM)" || { echo "cannot run $ISABELLE" >&2; exit 2; }
declare -A seen=()
for arch in "${archs[@]}"; do
  h="$(heaps "$arch")"
  other="${seen[$h]:-}"
  if [ "$arch" != ARM ] && [ "$h" = "$default_heaps" ]; then
    other=ARM
  fi
  if [ -n "$other" ] && [ "$other" != "$arch" ]; then
    echo "$arch and $other would share the heap directory $h;" \
         "see \"Other architectures\" in README.md" >&2
    exit 2
  fi
  seen[$h]="$arch"
done

cd "$(dirname "$0")" || exit 2

failed=()
for arch in "${archs[@]}"; do
  echo "=== $arch (heaps: $(heaps "$arch")) ==="
  L4V_ARCH="$arch" "$ISABELLE" build "$@" -D . || failed+=("$arch")
done

echo
if [ ${#failed[@]} -eq 0 ]; then
  echo "All architectures succeeded: ${archs[*]}"
else
  echo "Failed: ${failed[*]}"
  exit 1
fi
