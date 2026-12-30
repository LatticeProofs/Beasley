#!/usr/bin/env bash
# Apply the published adapter to an exact Longfellow v2 checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
base=$PWD
revision=fde2947ad7d3b9a7ea603711da63739faf26ae21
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
prepare_longfellow
