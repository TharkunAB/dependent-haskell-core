#!/usr/bin/env bash
# Seed warm compiler caches (_build/{totality,O0,O2}) from another checkout
# using timestamp-preserving copy-on-write copies.
#
# Validates each cache directory against the active GHC's interface version
# (hiVersion) before touching the destination so stale interfaces are never
# copied.
#
# Usage:
#   scripts/seed-build.sh [--include-selfhost] <src-checkout-or-build> [dst-checkout-or-build]
#
# Environment:
#   DHCORE_GHC  Path to the Dependent Haskell ghc (default: ghc on PATH).
set -euo pipefail

ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
GHC=${DHCORE_GHC:-ghc}

usage() {
  echo "Usage: scripts/seed-build.sh [--include-selfhost] <src-checkout-or-build> [dst-checkout-or-build]" >&2
  exit "${1:-2}"
}

include_selfhost=0
pos=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --include-selfhost) include_selfhost=1; shift ;;
    -h|--help) usage 0 ;;
    -*) echo "FAIL seed-build: unknown option $1" >&2; usage 2 ;;
    *) pos+=("$1"); shift ;;
  esac
done

if [[ ${#pos[@]} -lt 1 || ${#pos[@]} -gt 2 ]]; then
  usage 2
fi

resolve_build_dir() {
  local raw=$1 create_dst=$2
  if [[ -d "$raw/_build" ]]; then
    (cd -- "$raw/_build" && pwd)
  elif [[ -d "$raw/O0" || -d "$raw/O2" || -d "$raw/totality" || -d "$raw/import-selfhost" ]]; then
    (cd -- "$raw" && pwd)
  elif [[ "$create_dst" -eq 1 && -d "$raw" ]]; then
    if [[ "$(basename -- "$raw")" == "_build" ]]; then
      (cd -- "$raw" && pwd)
    else
      mkdir -p "$raw/_build"
      (cd -- "$raw/_build" && pwd)
    fi
  elif [[ "$create_dst" -eq 1 ]]; then
    mkdir -p "$raw"
    (cd -- "$raw" && pwd)
  else
    echo "FAIL seed-build: no _build cache found under $raw" >&2
    exit 1
  fi
}

src_build=$(resolve_build_dir "${pos[0]}" 0)
dst_arg=${pos[1]:-$ROOT}
dst_build=$(resolve_build_dir "$dst_arg" 1)

if [[ "$src_build" == "$dst_build" ]]; then
  echo "FAIL seed-build: source and destination resolve to the same directory ($src_build)" >&2
  exit 1
fi

check_one_hi() {
  local hi=$1 out wanted got
  if ! out=$("$GHC" --show-iface "$hi" 2>&1); then
    echo "FAIL seed-build: GHC rejected $hi (likely stale hiVersion)" >&2
    printf '%s\n' "$out" | head -n 10 >&2
    return 1
  fi
  wanted=$(awk '/^Version: Wanted / { gsub(/,$/, "", $3); print $3; exit }' <<<"$out")
  got=$(awk '/^Version: Wanted / { getline; print $2; exit }' <<<"$out")
  if [[ -z "$wanted" || "$wanted" != "$got" ]]; then
    echo "FAIL seed-build: interface version mismatch in $hi (wanted ${wanted:-?}, got ${got:-?})" >&2
    return 1
  fi
  echo "$wanted"
}

# Verify both the oldest and newest .hi files in DIR against the active GHC so
# mixed-version directories are rejected cleanly.
check_hi_version() {
  local dir=$1
  local oldest newest ver_old ver_new
  oldest=$(find "$dir" -name '*.hi' -type f -printf '%T@ %p\n' 2>/dev/null | sort -n | head -n 1 | cut -d' ' -f2- || true)
  newest=$(find "$dir" -name '*.hi' -type f -printf '%T@ %p\n' 2>/dev/null | sort -n | tail -n 1 | cut -d' ' -f2- || true)
  if [[ -z "$oldest" ]]; then
    oldest=$(find "$dir" -name '*.hi' -type f | head -n 1 || true)
    newest=$oldest
  fi
  if [[ -z "$oldest" ]]; then
    echo "none"
    return 0
  fi
  ver_old=$(check_one_hi "$oldest") || return 1
  if [[ -n "$newest" && "$newest" != "$oldest" ]]; then
    ver_new=$(check_one_hi "$newest") || return 1
    if [[ "$ver_old" != "$ver_new" ]]; then
      echo "FAIL seed-build: mixed hiVersion inside $dir ($ver_old vs $ver_new)" >&2
      return 1
    fi
  fi
  echo "$ver_old"
}

candidates=(totality O0 O2)
if [[ "$include_selfhost" -eq 1 ]]; then
  candidates+=(import-selfhost/O0 import-selfhost/O1)
fi

to_copy=()
verified_ver=""

for sub in "${candidates[@]}"; do
  if [[ -d "$src_build/$sub" ]]; then
    ver=$(check_hi_version "$src_build/$sub") || exit 1
    if [[ "$ver" != "none" ]]; then
      if [[ -z "$ver" ]]; then
        echo "FAIL seed-build: empty hiVersion in $sub" >&2
        exit 1
      fi
      if [[ -n "$verified_ver" && "$verified_ver" != "$ver" ]]; then
        echo "FAIL seed-build: inconsistent hiVersion across source caches ($verified_ver vs $ver in $sub)" >&2
        exit 1
      fi
      verified_ver=$ver
      to_copy+=("$sub")
    fi
  fi
done

if [[ ${#to_copy[@]} -eq 0 ]]; then
  echo "FAIL seed-build: no compiled .hi caches found in $src_build" >&2
  exit 1
fi

cp_opts=(-a)
if cp --help 2>/dev/null | grep -q -- '--reflink'; then
  cp_opts+=(--reflink=auto)
fi

for sub in "${to_copy[@]}"; do
  parent=$(dirname -- "$dst_build/$sub")
  mkdir -p "$parent"
  rm -rf -- "$dst_build/$sub"
  cp "${cp_opts[@]}" "$src_build/$sub" "$dst_build/$sub"
done

# Unlink stale top-level binaries when O0 or O2 caches change: cp -a preserves
# source object mtimes, which can otherwise cause GHC to skip relinking an
# older executable in a reused worktree.
for sub in "${to_copy[@]}"; do
  if [[ "$sub" == "O0" || "$sub" == "O2" ]]; then
    rm -f -- \
      "$dst_build/main-O0" \
      "$dst_build/main-O2" \
      "$dst_build"/dhcore-* \
      "$dst_build"/test-* \
      "$dst_build/raw-checks" \
      "$dst_build/raw-ohs"
    break
  fi
done

echo "PASS seed-build: seeded (${to_copy[*]}) into $dst_build (hiVersion $verified_ver)"
