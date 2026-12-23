#!/usr/bin/env bash
# One entry point for all mappings and both exchange schedules.
set -euo pipefail
umask 077
ulimit -c 0
cd -- "$(dirname -- "$0")"
base=$PWD
revision=fde2947ad7d3b9a7ea603711da63739faf26ae21

usage() {
    cat <<'HELP'
Usage: bash run.sh [--mds|--hash-prg] [--packed|--joint-mask] [--tuned] [--joint-gkr|--aligned] [--nizk-pcs] [--binding-rows] COMMAND [OPTIONS]
  build                  Build the release executable
  demo [--merged]        Verify a fresh transcript and compare with direct Eval
  test                   Run component tests and both protocol suites
  bench --out DIR [--cpu N] [--cold] [--merged] [--warmup N] [--samples N]
Defaults: SHAKE96 mapping, split exchange, resident workers, demo command.
Experimental switches go before COMMAND. Use disposable keys, fresh slots and
the same profile for every role. See ACCEPTANCE.md for security limitations.
HELP
}

# Validate before downloading or building. A misspelled mode must never
# silently select a different exchange.
export QFRS_MAP=shake96 QFRS_LAYOUT=original QFRS_TUNED=0 QFRS_GKR=separate QFRS_NIZK=baseline
while (( $# )); do
    case "$1" in
        --mds|--hash-prg)
            [[ $QFRS_MAP == shake96 ]] || { usage >&2; exit 2; }
            QFRS_MAP=${1#--} ;;
        --packed|--joint-mask)
            [[ $QFRS_LAYOUT == original ]] || { usage >&2; exit 2; }
            QFRS_LAYOUT=${1#--} ;;
        --tuned) QFRS_TUNED=1 ;;
        --nizk-pcs)
            if [[ $QFRS_NIZK == binding-only ]]; then QFRS_NIZK=binding
            elif [[ $QFRS_NIZK == baseline ]]; then QFRS_NIZK=pcs
            else usage >&2; exit 2; fi ;;
        --binding-rows)
            if [[ $QFRS_NIZK == pcs ]]; then QFRS_NIZK=binding
            elif [[ $QFRS_NIZK == baseline ]]; then QFRS_NIZK=binding-only
            else usage >&2; exit 2; fi ;;
        --joint-gkr|--aligned)
            [[ $QFRS_GKR == separate ]] || { usage >&2; exit 2; }
            QFRS_GKR=${1#--} ;;
        *) break ;;
    esac
    shift
done
features=()
profile=$QFRS_MAP
if [[ $QFRS_MAP != shake96 ]]; then features+=(--features "$QFRS_MAP"); fi
if [[ $QFRS_LAYOUT != original ]]; then
    features+=(--features "$QFRS_LAYOUT")
    profile+="-$QFRS_LAYOUT"
fi
if [[ $QFRS_TUNED == 1 ]]; then
    features+=(--features tuned)
    profile+="-tuned"
fi
if [[ $QFRS_GKR != separate ]]; then
    features+=(--features "$QFRS_GKR")
    profile+="-$QFRS_GKR"
fi
action=${1:-demo}
if (( $# )); then shift; fi
if [[ $QFRS_NIZK != baseline ]]; then
    if [[ $profile != hash-prg-joint-mask-tuned-aligned ]]; then
        echo 'Use --hash-prg --joint-mask --tuned --aligned with the NIZK profiles' >&2
        exit 2
    fi
    if [[ $QFRS_NIZK != binding-only ]]; then features+=(--features nizk-pcs); fi
    if [[ $QFRS_NIZK != pcs ]]; then features+=(--features binding-rows); fi
    profile+="-nizk-$QFRS_NIZK"
fi
case "$action" in
    help|-h|--help) usage; exit 0 ;;
    build|test) (( $# == 0 )) || { usage >&2; exit 2; } ;;
    demo)
        if (( $# > 1 )) || { (( $# == 1 )) && [[ $1 != --merged ]]; }; then
            usage >&2
            exit 2
        fi
        ;;
    bench)
        if [[ ${1:-} == --help || ${1:-} == -h ]]; then
            exec python3 -I -B scripts/bench.py --help
        fi
        ;;
    *) usage >&2; exit 2 ;;
esac

# Install a complete, patched dependency or leave the checkout untouched.
prepare_longfellow() (
    if [[ ! -e upstream ]]; then
        mkdir -p build
        stage=$(mktemp -d "$base/build/longfellow.XXXXXXXX")
        trap 'rm -rf -- "$stage"' EXIT
        git init -q "$stage"
        git -C "$stage" remote add origin https://github.com/longfellow-zk/longfellow-zk.git
        git -C "$stage" fetch --quiet --depth=1 origin "$revision"
        git -C "$stage" checkout --quiet --detach "$revision"
        git -C "$stage" apply "$base/longfellow.patch"
        mv -T -- "$stage" upstream
        trap - EXIT
    fi
    if [[ $(git -C upstream rev-parse HEAD) != "$revision" ]]; then
        echo 'Unexpected Longfellow revision' >&2
        exit 1
    fi
    git -C upstream apply --reverse --check "$base/longfellow.patch"
    if ! git -C upstream diff --no-color --abbrev=12 HEAD -- | cmp - "$base/longfellow.patch"; then
        echo 'Review unexpected local changes in upstream' >&2
        exit 1
    fi
)

export CARGO_TARGET_DIR="$base/build/target-$profile"
export QFRS_BIN="$CARGO_TARGET_DIR/release/beasley-qfrs"
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
# Local glibc settings let the short-lived workers reuse large buffers.
export MALLOC_MMAP_THRESHOLD_=33554432 MALLOC_TRIM_THRESHOLD_=67108864
export GLIBC_TUNABLES="${GLIBC_TUNABLES:+$GLIBC_TUNABLES:}glibc.malloc.hugetlb=1"

prepare_longfellow
cargo build --release --locked "${features[@]}"
case "$action" in
    build) ;;
    demo) bash scripts/demo.sh "$@" ;;
    test)
        cargo test --locked --release "${features[@]}" --test components
        bash tests/protocol.sh "$QFRS_BIN"
        ;;
    bench) python3 -I -B scripts/bench.py "$@" ;;
esac
