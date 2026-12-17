#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
  lake exe cache get
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lake build Necessity
python3 scripts/prepare.py
lake build +Erdos1151.Readings:olean +Erdos1151.ReadingsDenominator:olean +Erdos1151.ReadingsDomain:olean Erdos1151
if ! lake env lean StatementChecks.lean > .lake/statements.log; then
  cat .lake/statements.log
  exit 1
fi
lake env lean Audit.lean | tee .lake/axioms.log
python3 scripts/audit.py
echo VERIFY_OK
