#!/usr/bin/env bash
# Run through ghc-build-job with separate DHCORE_BUILD_DIR and DHCORE_GHC.
set -euo pipefail
ulimit -c 0

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
: "${DHCORE_GHC:?Set DHCORE_GHC to the compiler under test}"
: "${DHCORE_BUILD_DIR:?Set DHCORE_BUILD_DIR to a separate absolute directory}"
export DHCORE_JOBS=${DHCORE_JOBS:-2}
ghc=$DHCORE_GHC
ghc_pkg="$(dirname "$(command -v "$ghc")")/ghc-pkg"
libdir=$("$ghc" --print-libdir)
build=$DHCORE_BUILD_DIR
fixture="$root/importer/examples"
libs="$root/../dependent-libraries"
src="$root/dhcore-lib/src"
comb="$src/Data/Combinator/Dependent.hs"
unit=dhcore-binary-premise-fixtures-0
mkdir -p "$build/O0" "$build/O2"

if [[ -n ${DHCORE_SEED_BUILD:-} ]]; then
    "$root/scripts/seed-build.sh" "$DHCORE_SEED_BUILD" "$build"
fi

issuer=${DHCORE_PREMISE_IMPORTER:-}
if [[ -z "$issuer" ]]; then
    source "$root/scripts/import-dep.sh"
    build_dep_importer
    issuer="$build/dhcore-import-dep"
fi

ghc_runner="$root/scripts/ghc.sh"
deps=(-package array -package binary -package bytestring -package containers)
for opt in O0 O2; do
    # Lint the changed proof itself without invalidating every dependency.
    "$ghc_runner" "$opt" --make -"$opt" -v0 -rtsopts "${deps[@]}" \
        -i"$root/importer" "$root/importer/DepCheck.hs" -o "$build/dhcore-check-$opt"
    "$ghc_runner" "$opt" -"$opt" -v0 -fforce-recomp -dcore-lint -dstg-lint \
        -c "$root/src/DHCore/Dep/Logical/DeclaredBinaryPremises.hs"
    "$ghc_runner" "$opt" --make -"$opt" -v0 -rtsopts "${deps[@]}" \
        -i"$root/importer" -main-is BinaryPremiseChecks "$root/importer/BinaryPremiseChecks.hs" -o "$build/model-$opt"
done

iface_decl() {
    local file=$1 binding=$2
    awk -v binding="$binding" '
      $1 == binding && $2 == "::" { printing = 1 }
      printing && /^[^[:space:]]/ { exit }
      printing { print }
    ' "$file"
}

check_result_bit() {
    local file=$1 binding=$2 status=$3
    iface_decl "$file" "$binding" | tee "$file.$binding" | rg -Fx "  LogicalResult: $status"
}

for opt in O0 O2; do
    out="$build/artifact-$opt"
    pkg="$out/package"
    db="$out/package-db"
    import_dir="$out/import"
    native="$out/native"
    client="$out/client-source"
    mkdir -p "$pkg" "$import_dir" "$native" "$client"
    cp "$fixture/MixedProvider.hs" "$out/"
    cp "$fixture/BinaryArtifactClient.hs" "$fixture/MixedStatic.hs" "$fixture/MixedNative.hs" "$client/"
    "$issuer" --no-eval -i "$src" -i "$libs/dependent-base/src" -i "$libs/dependent-math/src" \
        --emit-ohs "$out/Comb.ohs" "$libdir" "$import_dir" "${opt#O}" "$comb" >"$out/comb.log" 2>&1
    "$issuer" --no-eval --emit-ohs "$out/MixedProvider.ohs" \
        "$libdir" "$import_dir" "${opt#O}" "$out/MixedProvider.hs" >"$out/mixed-provider.log" 2>&1

    flags=(-package-env - -"$opt" -v0 -dcore-lint -dstg-lint)
    "$ghc" "${flags[@]}" --make -no-link -fwrite-totality -fomit-interface-pragmas \
        -i -i"$src" -i"$libs/dependent-base/src" -i"$libs/dependent-math/src" \
        -package ghc-internal -package ghc-experimental -this-unit-id "$unit" \
        -odir "$pkg" -hidir "$pkg" "$comb" "$out/MixedProvider.hs"
    mv "$out/MixedProvider.hs" "$out/MixedProvider.source"
    "$ghc" --show-iface "$pkg/Data/Combinator/Dependent.hi" >"$out/Comb.iface"
    "$ghc" --show-iface "$pkg/MixedProvider.hi" >"$out/MixedProvider.iface"
    check_result_bit "$out/Comb.iface" andBool certified
    check_result_bit "$out/Comb.iface" orBool certified
    check_result_bit "$out/MixedProvider.iface" first 'declared premises'
    check_result_bit "$out/MixedProvider.iface" second 'declared premises'
    iface_decl "$out/MixedProvider.iface" mixedAdvisory >"$out/MixedProvider.iface.mixedAdvisory"
    rg -Fx '  Totality: total' "$out/MixedProvider.iface.mixedAdvisory"
    if rg -Fq 'LogicalResult:' "$out/MixedProvider.iface.mixedAdvisory"; then
        echo "unexpected native result certificate on mixedAdvisory"
        exit 1
    fi

    if [[ ! -d "$db" ]]; then "$ghc_pkg" init "$db"; fi
    mapfile -d '' -t objects < <(find "$pkg" -name '*.o' -print0)
    ar rcs "$pkg/libHS$unit.a" "${objects[@]}"
    hidden=$(find "$pkg" -name '*.hi' -printf '%P\n' |
        sed -e 's/\.hi$//' -e 's!/!.!g' -e '/^MixedProvider$/d' -e '/^Data\.Combinator\.Dependent$/d' |
        paste -sd ' ')
    base_ids=$(
        for package in base ghc-experimental ghc-internal; do
            "$ghc_pkg" --global field "$package" id --simple-output
        done | paste -sd ' '
    )
    cat >"$out/provider.conf" <<EOF
name: dhcore-binary-premise-fixtures
version: 0
id: $unit
key: $unit
exposed: True
exposed-modules: Data.Combinator.Dependent MixedProvider
hidden-modules: $hidden
import-dirs: $pkg
library-dirs: $pkg
hs-libraries: HS$unit
depends: $base_ids
EOF
    "$ghc_pkg" --package-db "$db" update "$out/provider.conf"

    flags+=(-i -package-db "$db" -package-id "$unit" -odir "$native" -hidir "$native")
    "$ghc" "${flags[@]}" -c "$client/MixedStatic.hs" >"$out/finite.log" 2>&1
    if "$ghc" "${flags[@]}" -fforce-recomp -DCHECK_BOTTOM -c "$client/MixedStatic.hs" >"$out/bottom.log" 2>&1 ||
        [[ $(rg -c '\[GHC-89317\]' "$out/bottom.log") != 4 ]]; then
        cat "$out/bottom.log"
        exit 1
    fi
    for bad in badFirst badSecond badAnd badOr; do
        rg -Fq "$bad =" "$out/bottom.log"
    done
    "$ghc" "${flags[@]}" --make -rtsopts "$client/MixedNative.hs" -o "$native/controls"
    timeout 30 "$native/controls" +RTS -M1G -RTS | tee "$out/native.log"

    "$issuer" --no-eval --dep "$out/MixedProvider.ohs" --package-db "$db" --package "$unit" \
        --emit-ohs "$out/Client.ohs" "$libdir" "$import_dir" "${opt#O}" "$client/BinaryArtifactClient.hs" >"$out/client.log" 2>&1

    timeout 30 "$build/model-O2" --mutate "$out/MixedProvider.ohs" "$out/LoopProvider.ohs" +RTS -M1G -RTS
    for host in O0 O2; do
        check="$build/dhcore-check-$host"
        "$check" --no-eval --check-declared-premises "$out/Comb.ohs" >"$out/comb-proof-$host.log"
        "$check" --no-eval --check-declared-premises --dep "$out/MixedProvider.ohs" \
            "$out/Client.ohs" >"$out/mixed-proof-$host.log"
        "$check" --no-eval --check-declared-premises "$out/LoopProvider.ohs" >"$out/loop-proof-$host.log"
        for binding in andBool orBool; do
            rg -Fx "BINARY Data.Combinator.Dependent.$binding: proved for two finite inputs" "$out/comb-proof-$host.log"
        done
        rg -Fx 'BINARY MixedProvider.first: proved with logical first input and programmatic second input' "$out/mixed-proof-$host.log"
        rg -Fx 'BINARY MixedProvider.second: proved with programmatic first input and logical second input' "$out/mixed-proof-$host.log"
        rg -Fx 'BINARY MixedProvider.mixedAdvisory: proved for two finite inputs' "$out/mixed-proof-$host.log"
        rg -Fx 'BINARY MixedProvider.second: unsupported' "$out/loop-proof-$host.log"
        timeout 30 "$build/model-$host" "$out/Comb.ohs" +RTS -M1G -RTS
    done
done

echo 'PASS binary premises at O0 and O2'
