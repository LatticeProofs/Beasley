#!/usr/bin/env bash
# Run from this checkout. Never benchmark concurrently with other jobs.
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
cpu=${CPU:-20}
export RUST_TEST_THREADS=1
invoke() {
    local map=$1 layout=$2 pcs=$3 gkr=$4
    shift 4
    local flags=()
    [[ $map == mds ]] && flags+=(--mds)
    [[ $layout == original ]] || flags+=("--$layout")
    [[ $pcs == default ]] || flags+=(--tuned)
    [[ $gkr == separate ]] || flags+=("--$gkr")
    taskset -c "$cpu" bash run.sh "${flags[@]}" "$@"
}

check_all() {
    python3 -I -B scripts/check_profiles.py
    for map in shake96 mds; do
        invoke "$map" original default separate build
        invoke "$map" original tuned separate build
        for layout in original packed joint-mask; do
            for pcs in default tuned; do
                for gkr in separate joint-gkr aligned; do
                    local peer="$map"
                    if [[ $layout != original ]]; then peer+="-$layout"; fi
                    if [[ $gkr != separate && $pcs == tuned ]] ||
                       [[ $gkr == separate && $pcs == default ]]; then
                        peer+="-tuned"
                    fi
                    # A separate proof is checked against the other PCS.
                    # A joint proof is checked against separate sumcheck.
                    if [[ $gkr == separate && $pcs == default ]]; then
                        invoke "$map" "$layout" tuned separate build
                    fi
                    export QFRS_CROSS_BIN="$PWD/build/target-$peer/release/beasley-qfrs"
                    echo "Testing $map $layout $pcs $gkr"
                    invoke "$map" "$layout" "$pcs" "$gkr" test
                done
            done
        done
    done
    python3 -I -B tests/profile_eval.py "$cpu"
}

measure() {
    local map=$1 variant=$2 layout=$3 pcs=$4 gkr=$5 schedule=$6 mode=$7
    local result="$out/$variant-$map-$schedule-$mode"
    local args=()
    [[ $schedule == merged ]] && args+=(--merged)
    [[ $mode == cold ]] && args+=(--cold)
    echo "Measuring $result"
    invoke "$map" "$layout" "$pcs" "$gkr" bench "${args[@]}" \
        --cpu "$cpu" --warmup 3 --samples 30 --out "$result"
}

measure_all() {
    mkdir -p "$(dirname "$out")"
    mkdir "$out"
    # Interleave the two endpoints, then measure intermediate variants.
    for mode in cold resident; do
        for schedule in split merged; do
            for map in mds shake96; do
                measure "$map" baseline original default separate "$schedule" "$mode"
                measure "$map" ABCDE joint-mask tuned aligned "$schedule" "$mode"
            done
        done
    done
    for map in mds shake96; do
        measure "$map" A packed default separate split cold
        measure "$map" AB joint-mask default separate split cold
        measure "$map" ABC joint-mask tuned separate split cold
        measure "$map" ABCD joint-mask tuned joint-gkr split cold
        measure "$map" C original tuned separate split cold
        measure "$map" CD original tuned joint-gkr split cold
        measure "$map" CDE original tuned aligned split cold
    done
    python3 -I -B scripts/report.py "$out"
}

case ${1:-} in
    test) check_all ;;
    bench) out=${2:?supply a fresh result directory}; measure_all ;;
    *) echo "Usage: CPU=20 bash scripts/acceptance.sh test | bench runs/new" >&2; exit 2 ;;
esac
