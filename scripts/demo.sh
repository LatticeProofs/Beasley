#!/usr/bin/env bash
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
B="${QFRS_BIN:-$PWD/build/target-shake96/release/beasley-qfrs}"
D="$(mktemp -d "$PWD/build/example.XXXXXXXX")"
trap 'rm -rf -- "$D"' EXIT
cd "$D"
"$B" setup setup
"$B" keygen setup server
pk=server/public.bin
if [[ ${1:-} == --merged ]]; then
    head -c 16 /dev/urandom >x
    "$B" merged-request setup "$pk" x state request
    "$B" merged-blind-eval setup server request response
    "$B" merged-verify setup "$pk" request response
    "$B" merged-finalize setup "$pk" state request response final
else
    "$B" --public-file client.public pre-client setup "$pk" client preq
    "$B" --public-file server.public pre-server setup server preq prep
    head -c 16 /dev/urandom >x
    "$B" --public-file client.public request setup "$pk" client prep x state request
    "$B" --public-file server.public blind-eval setup server request response
    "$B" verify setup "$pk" preq prep request response
    "$B" --public-file client.public finalize setup "$pk" state request response final
fi
"$B" eval setup server x direct
cmp final direct
echo "PASS: independent public verification and Finalize == Eval"
