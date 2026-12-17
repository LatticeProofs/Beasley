#!/usr/bin/env bash
# Run both wire formats against a binary already built for QFRS_MAP.
set -euo pipefail
umask 077
ulimit -c 0
if (( $# != 1 )) || [[ $1 != /* || ! -f $1 || ! -x $1 ]]; then
    echo "usage: QFRS_MAP=shake96|mds $0 /absolute/path/to/beasley-qfrs" >&2
    exit 2
fi
case "${QFRS_MAP:-}" in
    shake96|mds) ;;
    *) echo "missing or invalid QFRS_MAP" >&2; exit 2 ;;
esac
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
