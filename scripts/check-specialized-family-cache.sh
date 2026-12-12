#!/usr/bin/env bash
# Check exact specialized family tables through source-hidden interfaces.
set -euo pipefail
test "$#" = 6
ghc=$1
importer=$2
reader=$3
libdir=$4
opt=$5
out=$6
examples=$(cd "$(dirname "$0")/../importer/examples/closed-family-classifier" && pwd)
pkg="$(dirname "$(command -v "$ghc")")/ghc-pkg"
base=$("$pkg" --global field base id --simple-output)
unit=dhcore-cache-family-0
mkdir -p "$out"
out=$(mktemp -d "$out/O$opt.XXXXXX")

for variant in original changed equal; do
  cell="$out/$variant"
  mkdir -p "$cell/native" "$cell/import" "$cell/src"
  provider="$cell/src/CacheFamily.hs"
  case "$variant" in
    original) cp "$examples/CacheFamily.hs" "$provider" ;;
    changed) sed 's/^type instance Obj NatH a = Int$/type instance Obj NatH a = Bool/' "$examples/CacheFamily.hs" > "$provider" ;;
    equal) sed '/^providerVersion = True$/s/True/False/' "$examples/CacheFamily.hs" > "$provider" ;;
  esac
  timeout 45 "$importer" --no-eval --emit-ohs "$cell/provider.ohs" "$libdir" "$cell/import" \
    "$opt" "$provider" > "$cell/issuer.log"
  for binding in providerKeep providerFlip; do
    grep -Eq "^OK   $binding :: .*\(F[0-9]+ " "$cell/issuer.log"
  done
  "$ghc" -v0 -package-env - -fforce-recomp -O"$opt" -c -dcore-lint -dstg-lint \
    -fno-zap-coercions -fno-erase-total-proofs -this-unit-id "$unit" \
    -hidir "$cell/native" -odir "$cell/native" "$provider"
  mv "$provider" "$cell/CacheFamily.source"
  ar rcs "$cell/native/libHS$unit.a" "$cell/native/CacheFamily.o"
  cat > "$cell/native/package.conf" <<END
name: dhcore-cache-family
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: CacheFamily
import-dirs: $cell/native
library-dirs: $cell/native
hs-libraries: HS$unit
depends: $base
END
  "$pkg" init "$cell/db"
  "$pkg" --package-db "$cell/db" update "$cell/native/package.conf"
done
if cmp -s "$out/original/native/CacheFamily.hi" "$out/equal/native/CacheFamily.hi"; then
  echo "FAIL independent implementation edit did not change the provider interface"
  exit 1
fi

mkdir "$out/client"
cp "$examples/CacheFamilyClient.hs" "$out/client/"
client="$out/client/CacheFamilyClient.hs"
issue_client() {
  local live=$1 seed=$2 cell=$3
  mkdir "$cell"
  timeout 45 "$importer" --no-eval --package-db "$live/db" --package "$unit" \
    --dep "$seed/provider.ohs" --emit-ohs "$cell/client.ohs" \
    "$libdir" "$cell" "$opt" "$client" > "$cell/issuer.log"
}

for variant in original changed equal; do
  live="$out/$variant"
  seed="$live"
  if [[ $variant == equal ]]; then seed="$out/original"; fi
  cell="$out/client-$variant"
  issue_client "$live" "$seed" "$cell"
  timeout 45 "$reader" --no-eval --show-assumptions --dep "$live/provider.ohs" \
    "$cell/client.ohs" > "$cell/reader.log"
  for binding in keepNat keepFlip; do
    grep -Eq "^OK   $binding :: .*\(F[0-9]+ " "$cell/issuer.log"
    grep -Eq "^OK   $binding :: .*\(F[0-9]+ " "$cell/reader.log"
    grep -Fxq "LOCAL ASSUMPTIONS $binding: none" "$cell/reader.log"
  done
done

cell="$out/client-stale"
issue_client "$out/changed" "$out/original" "$cell"
for binding in keepNat keepFlip; do
  grep -Fq "SKIP $binding: upstream .ohs specialized open family table disagrees with live GHC: Obj" \
    "$cell/issuer.log"
done
echo "PASS exact and stale specialized family tables at -O$opt"
