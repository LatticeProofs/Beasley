#!/usr/bin/env bash
# Run both wire formats against a binary already built for QFRS_MAP.
set -euo pipefail
umask 077
ulimit -c 0
if (( $# != 1 )) || [[ $1 != /* || ! -f $1 || ! -x $1 ]]; then
    echo "usage: QFRS_MAP=shake96|mds|hash-prg $0 /absolute/path/to/beasley-qfrs" >&2
    exit 2
fi
case "${QFRS_MAP:-}" in
    shake96|mds|hash-prg) ;;
    *) echo "missing or invalid QFRS_MAP" >&2; exit 2 ;;
esac
export QFRS_LAYOUT="${QFRS_LAYOUT:-original}"
export QFRS_TUNED="${QFRS_TUNED:-0}"
export QFRS_GKR="${QFRS_GKR:-separate}"
case "$QFRS_GKR" in
    separate|joint-gkr|aligned) ;;
    *) echo "invalid QFRS_GKR" >&2; exit 2 ;;
esac
case "$QFRS_LAYOUT" in
    original|packed|joint-mask) ;;
    *) echo "invalid QFRS_LAYOUT" >&2; exit 2 ;;
esac
case "$QFRS_TUNED" in
    0|1) ;;
    *) echo "invalid QFRS_TUNED" >&2; exit 2 ;;
esac
# Supply a different mapping, layout, GKR or PCS build explicitly for cross checks.
if [[ -n ${QFRS_CROSS_BIN:-} ]] && {
    [[ $QFRS_CROSS_BIN != /* || ! -f $QFRS_CROSS_BIN || ! -x $QFRS_CROSS_BIN ]] ||
    [[ $1 -ef $QFRS_CROSS_BIN ]]
}; then
    echo "QFRS_CROSS_BIN must be the absolute path to a different executable" >&2
    exit 2
fi
command -v python3 >/dev/null || { echo "python3 required" >&2; exit 2; }
tests=$(cd -- "$(dirname -- "$0")" && pwd -P)

# Give each suite its own one-use keys, slots and private working directory.
for suite in split merged; do
    tmp=$(mktemp -d -- "${TMPDIR:-/tmp}/qfrs-$suite.XXXXXXXXXX")
    trap 'rm -rf -- "$tmp"' EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    trap 'exit 129' HUP
    (cd -- "$tmp" && TMPDIR="$PWD" python3 -I -B "$tests/$suite.py" "$1")
    rm -rf -- "$tmp"
    trap - EXIT INT TERM HUP
done
