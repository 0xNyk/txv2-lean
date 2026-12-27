#!/usr/bin/env bash
# Fetch the pinned third-party sources used by the differential checks and build
# the Agave cross-check binary and the Firedancer parser harness.
#
#   Agave transaction-view 10.1.0   blueshift-gg/agave-sdk  c166a83aac9916df582248527c81256b0e2aec05
#   SDK crates (typed signatures)   blueshift-gg/solana-sdk 68650ae75301f169e060698457594c9339b1bb4f
#   Firedancer fd_txn_parse         firedancer-io/firedancer PR #13202 head d6512209ff3b1dacc88d6675a3221869b4113a74
#
# Nothing is vendored in this repository. Checkouts land in gitignored .deps/ folders.
# Environment:
#   CARGO   cargo to use (default: cargo). agave-sdk needs Rust >= 1.98.1.
#   CC      C compiler (default: cc)
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cargo_bin="${CARGO:-cargo}"
cc_bin="${CC:-cc}"

fetch() { # url dir commit
  local url="$1" dir="$2" commit="$3"
  if [ ! -d "$dir/.git" ]; then
    git clone -q --filter=blob:none --no-checkout "$url" "$dir"
  fi
  if ! git -C "$dir" cat-file -e "$commit^{commit}" 2>/dev/null; then
    git -C "$dir" fetch -q origin "$commit"
  fi
  git -C "$dir" checkout -q "$commit"
  echo "checked out $commit in ${dir#"$here"/}"
}

mkdir -p "$here/.deps" "$here/firedancer/.deps"
fetch https://github.com/blueshift-gg/agave-sdk "$here/.deps/agave-sdk" c166a83aac9916df582248527c81256b0e2aec05
fetch https://github.com/blueshift-gg/solana-sdk "$here/.deps/solana-sdk" 68650ae75301f169e060698457594c9339b1bb4f
fetch https://github.com/firedancer-io/firedancer "$here/firedancer/.deps/firedancer" d6512209ff3b1dacc88d6675a3221869b4113a74

(cd "$here" && "$cargo_bin" build)
"$cc_bin" -O2 -Wall -I"$here/firedancer/.deps/firedancer" \
  -o "$here/firedancer/fd_harness" \
  "$here/firedancer/fd_harness.c" \
  "$here/firedancer/.deps/firedancer/src/ballet/txn/fd_txn_parse.c"
echo "built crosscheck/target/debug/txv2-crosscheck and crosscheck/firedancer/fd_harness"
