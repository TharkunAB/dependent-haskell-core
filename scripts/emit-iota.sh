#!/usr/bin/env bash
# Export, verify, bundle, and emit a Barker Iota bit-code or packed binary
# stream from a Dependent Haskell source file (.hs) or a binary .ohs artifact.
#
# This script is independent of any external renderer. It writes only the Iota
# payload to stdout (default) or to -o FILE, and sends all diagnostics and
# statistics to stderr.
#
# Pipeline:
#   1. (--hs only) dhcore-export -> temporary .ohs
#   2. dhcore-check --no-eval --show-assumptions --bundle BUNDLE.ohs [--entry NAME]
#      Verifies every binding with the GHC-free kernel and rejects assumed
#      dependencies in the bundled closure unless --allow-assumed is passed.
#   3. dhcore-comb -> raw Barker Iota (and optional --eval check), then wraps
#      the raw Bool bit-code according to --mode:
#        halt  (default): (b Omega) iota  ("00" b Omega "1", +19 iota leaves)
#                         True -> single iota leaf; False -> diverges on Omega.
#        total          : (b K) iota      ("00" b "0101011" "1", +5 iota leaves)
#                         True -> single iota leaf; False -> K.
#        raw            : unchanged b     (Scott True = K I, Scott False = K).
#   4. Validates the prefix tree and writes --format bits (ASCII 0/1) or
#      --format bin (4-byte ASCII magic "IOTA" + 8-byte big-endian uint64 bit
#      length + MSB-first packed bit bytes, zero-padded to a byte boundary).
#
# Usage:
#   scripts/emit-iota.sh (--hs FILE.hs | --ohs FILE.ohs) [OPTIONS]
#
# Options:
#   --hs FILE.hs             Export a Dependent Haskell module via dhcore-export
#   --ohs FILE.ohs           Start from an existing .ohs artifact
#   --entry NAME             Entry binding to tree-shake, compile, and verify
#   -I DIR, -i DIR           Search directory for .hs sources and .ohs imports (repeatable)
#   --dep FILE.ohs           Explicit upstream .ohs dependency (repeatable)
#   --opt 0|1|2              Optimization level for --hs export (default: 0)
#   --mode halt|total|raw    Iota wrapper mode (default: halt)
#   --format bits|bin        Output encoding: ASCII 0/1 or packed "IOTA" binary (default: bits)
#   -o FILE, --out FILE      Output path, or '-' for stdout (default: -)
#   --allow-assumed          Warn instead of failing on assumed bindings in the bundle
#   --mutate                 Run dhcore-check mutate control on the bundled .ohs
#   --eval                   Run GHC-free dhcore-comb evaluation check on the bundle
#   --expect true|false|any  Assert raw Scott Bool result during --eval (implies --eval)
#   --fuel N                 Step budget for --eval (default: 5000000)
#   --hi-dir DIR             Build/interface directory for --hs mode (default: temp dir)
#   --keep-bundle FILE       Save the verified standalone closed bundle .ohs to FILE
#   --keep-json FILE         Save the MicroHs combinator closure .json to FILE
#   -h, --help               Show this help text
#
# Environment variables (all optional; no hardcoded local paths):
#   DHCORE_BIN               Directory holding dhcore-export/check/comb (default: $ROOT/_build)
#   DHCORE_GHC               Dependent Haskell GHC binary (default: ghc)
#   DEPENDENT_LIBRARIES      Path to dependent-libraries checkout (default: $ROOT/../dependent-libraries)
set -euo pipefail

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd)

DHCORE_BIN="${DHCORE_BIN:-$ROOT/_build}"
DHCORE_GHC="${DHCORE_GHC:-ghc}"
DEPENDENT_LIBRARIES="${DEPENDENT_LIBRARIES:-$ROOT/../dependent-libraries}"

# Canonical Barker prefix bit-codes:
#   I = iota iota                         = 011                 (2 leaves)
#   K = iota (iota (iota iota))           = 0101011             (4 leaves)
#   S = iota (iota (iota (iota iota)))    = 010101011           (5 leaves)
#   S I I = ((S I) I)                     = 00010101011011011   (9 leaves)
#   Omega = (S I I) (S I I)               = 0 + SII + SII       (18 leaves)
OMEGA_BITS="00001010101101101100010101011011011"
K_BITS="0101011"

usage() {
  sed -n '2,50p' "$0" | sed 's/^# \{0,1\}//' >&2
  exit "${1:-2}"
}

die() {
  printf 'emit-iota: %s\n' "$*" >&2
  exit 1
}

HS_FILE=""
OHS_FILE=""
ENTRY=""
OPT_LEVEL="0"
MODE="halt"
FORMAT="bits"
OUT_PATH="-"
ALLOW_ASSUMED=0
RUN_MUTATE=0
RUN_EVAL=0
EXPECT="any"
FUEL="5000000"
HI_DIR=""
KEEP_BUNDLE=""
KEEP_JSON=""
INC_DIRS=()
DEP_FILES=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --hs)           [[ $# -ge 2 ]] || die "missing argument for --hs"; HS_FILE="$2"; shift 2 ;;
    --ohs)          [[ $# -ge 2 ]] || die "missing argument for --ohs"; OHS_FILE="$2"; shift 2 ;;
    --entry)        [[ $# -ge 2 ]] || die "missing argument for --entry"; ENTRY="$2"; shift 2 ;;
    -I|-i)          [[ $# -ge 2 ]] || die "missing argument for $1"; INC_DIRS+=("$2"); shift 2 ;;
    -I*|-i*)        INC_DIRS+=("${1:2}"); shift ;;
    --dep)          [[ $# -ge 2 ]] || die "missing argument for --dep"; DEP_FILES+=("$2"); shift 2 ;;
    --opt)          [[ $# -ge 2 ]] || die "missing argument for --opt"; OPT_LEVEL="$2"; shift 2 ;;
    --mode)         [[ $# -ge 2 ]] || die "missing argument for --mode"; MODE="$2"; shift 2 ;;
    --format)       [[ $# -ge 2 ]] || die "missing argument for --format"; FORMAT="$2"; shift 2 ;;
    -o|--out)       [[ $# -ge 2 ]] || die "missing argument for $1"; OUT_PATH="$2"; shift 2 ;;
    --allow-assumed) ALLOW_ASSUMED=1; shift ;;
    --mutate)       RUN_MUTATE=1; shift ;;
    --eval)         RUN_EVAL=1; shift ;;
    --expect)       [[ $# -ge 2 ]] || die "missing argument for --expect"; EXPECT="$2"; shift 2 ;;
    --fuel)         [[ $# -ge 2 ]] || die "missing argument for --fuel"; FUEL="$2"; shift 2 ;;
    --hi-dir)       [[ $# -ge 2 ]] || die "missing argument for --hi-dir"; HI_DIR="$2"; shift 2 ;;
    --keep-bundle)  [[ $# -ge 2 ]] || die "missing argument for --keep-bundle"; KEEP_BUNDLE="$2"; shift 2 ;;
    --keep-json)    [[ $# -ge 2 ]] || die "missing argument for --keep-json"; KEEP_JSON="$2"; shift 2 ;;
    -h|--help)      usage 0 ;;
    *)              die "unknown option: $1 (use --help)" ;;
  esac
done

[[ -n "$HS_FILE" && -n "$OHS_FILE" ]] && die "specify only one of --hs or --ohs"
[[ -z "$HS_FILE" && -z "$OHS_FILE" ]] && die "missing --hs FILE.hs or --ohs FILE.ohs"

case "$MODE" in
  halt|total|raw) ;;
  *) die "invalid --mode: $MODE (expected halt|total|raw)" ;;
esac

case "$FORMAT" in
  bits|bin) ;;
  *) die "invalid --format: $FORMAT (expected bits|bin)" ;;
esac

case "$EXPECT" in
  true|false) RUN_EVAL=1 ;;
  any) ;;
  *) die "invalid --expect: $EXPECT (expected true|false|any)" ;;
esac

case "$OPT_LEVEL" in
  0|1|2) ;;
  *) die "invalid --opt: $OPT_LEVEL (expected 0|1|2)" ;;
esac

DHCORE_EXPORT="$DHCORE_BIN/dhcore-export"
DHCORE_CHECK="$DHCORE_BIN/dhcore-check"
DHCORE_COMB="$DHCORE_BIN/dhcore-comb"

[[ -x "$DHCORE_CHECK" ]] || die "missing executable dhcore-check at $DHCORE_CHECK (set DHCORE_BIN)"
[[ -x "$DHCORE_COMB" ]]  || die "missing executable dhcore-comb at $DHCORE_COMB (set DHCORE_BIN)"

if [[ "$FORMAT" == "bin" ]]; then
  command -v perl >/dev/null 2>&1 || die "--format bin requires perl on PATH"
fi

WORK=$(mktemp -d)
cleanup() { rm -rf -- "$WORK"; }
trap cleanup EXIT

# ---------------------------------------------------------------------------
# Step 1: Export .hs -> .ohs (if --hs was given)
# ---------------------------------------------------------------------------
INPUT_OHS="$OHS_FILE"
if [[ -n "$HS_FILE" ]]; then
  [[ -f "$HS_FILE" ]] || die "source file not found: $HS_FILE"
  [[ -x "$DHCORE_EXPORT" ]] || die "missing executable dhcore-export at $DHCORE_EXPORT (set DHCORE_BIN)"
  LIBDIR=$("$DHCORE_GHC" --print-libdir) || die "failed to query GHC libdir via $DHCORE_GHC"

  EXPORT_OUT_DIR="${HI_DIR:-$WORK/ghc-out}"
  mkdir -p "$EXPORT_OUT_DIR"

  EXPORT_FLAGS=()
  for d in "${DEP_FILES[@]}"; do
    EXPORT_FLAGS+=(--dep "$d")
  done
  for d in "${INC_DIRS[@]}"; do
    EXPORT_FLAGS+=(-I "$d")
  done
  for d in "${DEPENDENT_BASE:-$DEPENDENT_LIBRARIES/dependent-base/src}" \
           "${DEPENDENT_MATH:-$DEPENDENT_LIBRARIES/dependent-math/src}" \
           "${DEPENDENT_CONTAINERS:-$DEPENDENT_LIBRARIES/dependent-containers/src}" \
           "${DEPENDENT_TRANSFORMERS:-$DEPENDENT_LIBRARIES/dependent-transformers/src}" \
           "${DEPENDENT_MTL:-$DEPENDENT_LIBRARIES/dependent-mtl/src}"; do
    if [[ -d "$d" ]]; then
      EXPORT_FLAGS+=(-I "$d")
    fi
  done
  if [[ -d "${DHCORE_LIB:-$ROOT/dhcore-lib/src}" ]]; then
    EXPORT_FLAGS+=(-I "${DHCORE_LIB:-$ROOT/dhcore-lib/src}")
  fi
  if [[ -d "$ROOT/src" ]]; then
    EXPORT_FLAGS+=(-I "$ROOT/src")
  fi

  INPUT_OHS="$WORK/exported.ohs"
  printf '[emit-iota] exporting %s (-O%s)\n' "$HS_FILE" "$OPT_LEVEL" >&2
  "$DHCORE_EXPORT" "${EXPORT_FLAGS[@]}" "$LIBDIR" "$EXPORT_OUT_DIR" "$OPT_LEVEL" "$HS_FILE" "$INPUT_OHS" >&2
else
  [[ -f "$INPUT_OHS" ]] || die ".ohs file not found: $INPUT_OHS"
fi

# ---------------------------------------------------------------------------
# Step 2: Verify with GHC-free dhcore-check and bundle/tree-shake to --entry
# ---------------------------------------------------------------------------
BUNDLE_OHS="${KEEP_BUNDLE:-$WORK/bundle.ohs}"
mkdir -p -- "$(dirname -- "$BUNDLE_OHS")"

CHECK_FLAGS=(--no-eval --show-assumptions --bundle "$BUNDLE_OHS")
for d in "${DEP_FILES[@]}"; do
  CHECK_FLAGS+=(--dep "$d")
done
for d in "${INC_DIRS[@]}"; do
  CHECK_FLAGS+=(-I "$d")
done
if [[ -n "$ENTRY" ]]; then
  CHECK_FLAGS+=(--entry "$ENTRY")
fi

CHECK_LOG="$WORK/check.log"
"$DHCORE_CHECK" "${CHECK_FLAGS[@]}" "$INPUT_OHS" plain >"$CHECK_LOG"
grep -E '^(signature:|BUNDLED |[0-9]+ checked|FAIL )' "$CHECK_LOG" >&2 || true

INSPECT_OUT=$("$DHCORE_CHECK" --inspect "$BUNDLE_OHS")
ASSUMED_COUNT=$(awk '/^bindings:/ { for (i = 1; i <= NF; i++) if ($i == "assumed,") print $(i-1) }' <<<"$INSPECT_OUT")
ASSUMED_COUNT="${ASSUMED_COUNT:-0}"

if [[ "$ASSUMED_COUNT" -ne 0 ]]; then
  ASSUMED_LINES=$(grep -E '\[assumes:|SKIP .* \(assumed' "$CHECK_LOG" || true)
  if [[ "$ALLOW_ASSUMED" -eq 0 ]]; then
    printf 'emit-iota: ERROR: bundled closure contains %s assumed binding(s) (pass --allow-assumed to override):\n%s\n' \
      "$ASSUMED_COUNT" "$ASSUMED_LINES" >&2
    exit 1
  else
    printf 'emit-iota: WARNING: bundled closure contains %s assumed binding(s):\n%s\n' \
      "$ASSUMED_COUNT" "$ASSUMED_LINES" >&2
  fi
fi

if [[ "$RUN_MUTATE" -eq 1 ]]; then
  printf '[emit-iota] running mutation control on bundled .ohs\n' >&2
  "$DHCORE_CHECK" "$BUNDLE_OHS" mutate | tail -n 3 >&2
fi

# ---------------------------------------------------------------------------
# Step 3: Lower to MicroHs combinators + Barker Iota and apply wrapper
# ---------------------------------------------------------------------------
COMB_FLAGS=(--fuel "$FUEL")
if [[ -n "$ENTRY" ]]; then
  COMB_FLAGS+=(--entry "$ENTRY")
fi

if [[ "$RUN_EVAL" -eq 1 ]]; then
  EVAL_REPORT=$("$DHCORE_COMB" "${COMB_FLAGS[@]}" --format eval "$BUNDLE_OHS")
  printf '%s\n' "$EVAL_REPORT" >&2
  if [[ "$EXPECT" == "true" ]]; then
    grep -Fq '[Scott Bool=True]' <<<"$EVAL_REPORT" \
      || die "dhcore-comb eval did not produce [Scott Bool=True] (required by --expect true)"
  elif [[ "$EXPECT" == "false" ]]; then
    grep -Fq '[Scott Bool=False]' <<<"$EVAL_REPORT" \
      || die "dhcore-comb eval did not produce [Scott Bool=False] (required by --expect false)"
  fi
fi

if [[ -n "$KEEP_JSON" ]]; then
  mkdir -p -- "$(dirname -- "$KEEP_JSON")"
  "$DHCORE_COMB" "${COMB_FLAGS[@]}" --format json -o "$KEEP_JSON" "$BUNDLE_OHS" >&2
fi

RAW_IOTA="$WORK/raw.iota"
WRAPPED_IOTA="$WORK/wrapped.iota"
"$DHCORE_COMB" "${COMB_FLAGS[@]}" --format iota -o "$RAW_IOTA" "$BUNDLE_OHS" >&2

RAW_BITS=$(tr -d '\r\n ' < "$RAW_IOTA")
case "$MODE" in
  halt)  printf '00%s%s1\n' "$RAW_BITS" "$OMEGA_BITS" > "$WRAPPED_IOTA" ;;
  total) printf '00%s%s1\n' "$RAW_BITS" "$K_BITS"     > "$WRAPPED_IOTA" ;;
  raw)   printf '%s\n' "$RAW_BITS"                    > "$WRAPPED_IOTA" ;;
esac

# Exact prefix-binary tree validation and metrics in pure awk.
TREE_METRICS=$(awk '
{
  gsub(/[[:space:]]+/, "", $0)
  n = length($0)
  top = 0; leaves = 0; apps = 0; maxd = 0; done_tree = 0
  for (i = 1; i <= n; i++) {
    c = substr($0, i, 1)
    if (done_tree) { print "ERROR trailing bits at " i; exit 1 }
    if (top > maxd) maxd = top
    if (c == "0") {
      apps++
      top++
      rem[top] = 2
    } else if (c == "1") {
      leaves++
      if (top == 0) {
        done_tree = 1
      } else {
        while (top > 0) {
          rem[top]--
          if (rem[top] > 0) break
          top--
        }
        if (top == 0) done_tree = 1
      }
    } else {
      print "ERROR invalid bit " c " at " i; exit 1
    }
  }
  if (!done_tree || top != 0) { print "ERROR truncated bit-code"; exit 1 }
  printf "leaves=%d apps=%d depth=%d bits=%d\n", leaves, apps, maxd, n
}' "$WRAPPED_IOTA") || die "invalid Barker Iota bit-code: $TREE_METRICS"

# ---------------------------------------------------------------------------
# Step 4: Emit bits or packed binary to stdout (-) or -o FILE
# ---------------------------------------------------------------------------
PAYLOAD_FILE="$WRAPPED_IOTA"
EXTRA_STATS=""
if [[ "$FORMAT" == "bin" ]]; then
  BIN_OUT="$WORK/wrapped.iotabin"
  perl -e '
    use strict;
    use warnings;
    binmode STDIN;
    binmode STDOUT;
    local $/;
    my $b = <STDIN>;
    $b =~ s/\s+//g;
    die "emit-iota: invalid bitstring for binary packing\n" if $b eq "" || $b =~ /[^01]/;
    my $len = length($b);
    my $hi = int($len / 4294967296);
    my $lo = $len - $hi * 4294967296;
    print "IOTA", pack("NNB*", $hi, $lo, $b);
  ' < "$WRAPPED_IOTA" > "$BIN_OUT"
  PAYLOAD_FILE="$BIN_OUT"
  BIN_BYTES=$(wc -c < "$BIN_OUT" | tr -d ' ')
  EXTRA_STATS=" bytes=$BIN_BYTES"
fi

if [[ "$OUT_PATH" == "-" ]]; then
  cat -- "$PAYLOAD_FILE"
  OUT_LABEL="stdout"
else
  mkdir -p -- "$(dirname -- "$OUT_PATH")"
  cp -- "$PAYLOAD_FILE" "$OUT_PATH"
  OUT_LABEL="$OUT_PATH"
fi

printf '[emit-iota] out=%s format=%s mode=%s assumed=%s %s%s\n' \
  "$OUT_LABEL" "$FORMAT" "$MODE" "$ASSUMED_COUNT" "$TREE_METRICS" "$EXTRA_STATS" >&2
