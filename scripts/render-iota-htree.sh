#!/usr/bin/env bash
# Evaluate and render a Barker Iota bit-code, packed "IOTA" binary stream, or
# MicroHs combinator closure (.json) using Combinate's call-by-need evaluator
# and H-tree layout renderer.
#
# This script is independent of dhcore. It reads any file path or '-' (stdin),
# auto-detecting ASCII 0/1 Iota bitstrings, packed "IOTA" binary streams, and
# JSON combinator closures.
#
# Usage:
#   scripts/render-iota-htree.sh [OPTIONS] INPUT
#
# Examples:
#   scripts/emit-iota.sh --hs importer/examples/SysFIotaCert.hs --entry certSelfApp \
#     | scripts/render-iota-htree.sh - --out-prefix out/certSelfApp --expect iota
#   scripts/render-iota-htree.sh certSelfApp.iotabin --out-prefix out/certSelfApp --expect iota
#
# Options:
#   INPUT                    Input file path or '-' for stdin
#   --out-prefix PATH        Output prefix for .svg and .png (default: <input-stem> or ./iota-htree)
#   --format auto|iota|bin|json
#                            Input format override (default: auto)
#   --expect iota|K|diverge|true|false|any
#                            Assert the evalShared reduction outcome (default: any)
#   --mode halt|total|raw    Wrapper semantics for --expect true|false (default: raw)
#   --width N                Output PNG width in pixels (default: 2400)
#   --height N               Output PNG height in pixels (default: same as --width)
#   --lod PX                 Sub-pixel arm cutoff in SVG px (default: auto)
#   --fuel N                 Max reduction steps for evalShared (default: 5000000)
#   --no-eval                Skip evalShared reduction check
#   --no-render              Skip SVG and PNG output (evaluate only)
#   --combinate-dir DIR      Combinate checkout (default: $COMBINATE_DIR or $ROOT/../Combinate)
#   -h, --help               Show this help text
#
# Environment variables (all optional; no hardcoded local paths):
#   COMBINATE_DIR            Path to Combinate checkout (default: $ROOT/../Combinate)
set -euo pipefail

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd)
ORIG_PWD=$(pwd)

COMBINATE_DIR="${COMBINATE_DIR:-$ROOT/../Combinate}"
RENDER_SCRIPT="$SCRIPT_DIR/render-htree.mts"

usage() {
  sed -n '2,35p' "$0" | sed 's/^# \{0,1\}//' >&2
  exit "${1:-2}"
}

die() {
  printf 'render-iota-htree: %s\n' "$*" >&2
  exit 1
}

abs_path() {
  local p="$1"
  case "$p" in
    /*) printf '%s' "$p" ;;
    *)  printf '%s/%s' "$ORIG_PWD" "$p" ;;
  esac
}

ARGS=()
SEEN_INPUT=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --combinate-dir)
      [[ $# -ge 2 ]] || die "missing argument for --combinate-dir"
      COMBINATE_DIR=$(abs_path "$2")
      shift 2
      ;;
    --out-prefix)
      [[ $# -ge 2 ]] || die "missing argument for --out-prefix"
      ARGS+=(--out-prefix "$(abs_path "$2")")
      shift 2
      ;;
    --format|--expect|--mode|--width|--height|--lod|--fuel)
      [[ $# -ge 2 ]] || die "missing argument for $1"
      ARGS+=("$1" "$2")
      shift 2
      ;;
    --no-eval|--no-render)
      ARGS+=("$1")
      shift
      ;;
    -h|--help)
      usage 0
      ;;
    -)
      SEEN_INPUT=1
      ARGS+=("-")
      shift
      ;;
    -*)
      die "unknown option: $1 (use --help)"
      ;;
    *)
      SEEN_INPUT=1
      ARGS+=("$(abs_path "$1")")
      shift
      ;;
  esac
done

[[ "$SEEN_INPUT" -eq 1 ]] || die "missing INPUT path or '-' for stdin (use --help)"
[[ -d "$COMBINATE_DIR" ]] || die "Combinate directory not found at $COMBINATE_DIR (set COMBINATE_DIR or pass --combinate-dir)"
[[ -f "$RENDER_SCRIPT" ]] || die "missing renderer script at $RENDER_SCRIPT"

cd "$COMBINATE_DIR"
exec npx tsx "$RENDER_SCRIPT" --combinate-dir "$COMBINATE_DIR" --cwd "$ORIG_PWD" "${ARGS[@]}"
