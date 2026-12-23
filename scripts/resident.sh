#!/usr/bin/env bash
# Same CPU and release flags as the trial driver. Independent merged requests.
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
cpu=${1:-20}
out=${2:?Supply CPU and a new output directory}
mkdir -- "$out"
mkdir -p build
run=$(mktemp -d "$PWD/build/resident.XXXXXXXXXX")
trap 'rm -rf -- "$run"' EXIT
export RUSTFLAGS="-C target-cpu=native" CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}"
export MALLOC_MMAP_THRESHOLD_=33554432 MALLOC_TRIM_THRESHOLD_=67108864
export GLIBC_TUNABLES=glibc.malloc.hugetlb=1
common=(--hash-prg --joint-mask --tuned --aligned)
for profile in baseline pcs binding-only binding; do
    features=hash-prg,joint-mask,tuned,aligned
    flags=()
    if [[ $profile == pcs || $profile == binding ]]; then
        flags+=(--nizk-pcs)
        features+=,nizk-pcs
    fi
    if [[ $profile == binding-only || $profile == binding ]]; then
        flags+=(--binding-rows)
        features+=,binding-rows
    fi
    bash run.sh "${common[@]}" "${flags[@]}" build
    target="$PWD/build/target-hash-prg-joint-mask-tuned-aligned"
    if [[ $profile != baseline ]]; then target+="-nizk-$profile"; fi
    cargo build --release --locked --example resident --features "$features" --target-dir "$target"
    taskset -c "$cpu" "$target/release/examples/resident" "$cpu" "$run/$profile" 30 3 > "$out/$profile.csv"
done
