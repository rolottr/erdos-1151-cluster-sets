#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT

checkout() {
  local url=$1 pin=$2 dest=$3
  git init -q "$dest"
  git -C "$dest" fetch -q --depth=1 "$url" "$pin"
  git -C "$dest" checkout -q --detach FETCH_HEAD
  test "$(git -C "$dest" rev-parse HEAD)" = "$pin"
}

checkout https://github.com/AllenGrahamHart/FormalConjectures-Bench c5ecf630e05c25e25c9d65d9e2065139b86ece7a "$root/hart"
checkout https://github.com/google-deepmind/formal-conjectures 233a10e857ef78e79fd9fe661d37db724089170a "$root/hart/.cache/formal-conjectures"
checkout https://github.com/peilinliu66-dev/jsp956-erdos1151-formalization bbc47020388df1615b4d5e57e08ff5a9f5b21524 "$root/liu"

check_project() (
  cd "$1"
  shift
  lake exe cache get
  lake build
  cat | lake env lean --stdin
  git diff --exit-code HEAD -- '*.lean' lake-manifest.json lean-toolchain
)

check_project "$root/hart/formalizations/erdos1151" <<'LEAN'
import Erdos1151Formalization.Main
#check Erdos1151Formalization.erdos1151_nonempty_fixed_point
#print axioms Erdos1151Formalization.erdos1151_nonempty_fixed_point
LEAN
check_project "$root/liu" <<'LEAN'
import Erdos1151.Main
#check Erdos1151.erdos_1151
#print axioms Erdos1151.erdos_1151
#check Erdos1151.erdos_1151_polynomial
#print axioms Erdos1151.erdos_1151_polynomial
#check Erdos1151.rational_chebyshev_strong_divergence_all
#print axioms Erdos1151.rational_chebyshev_strong_divergence_all
LEAN
echo UPSTREAM_OK
