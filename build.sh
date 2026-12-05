#!/usr/bin/env bash
# Rebuild and check the improved q(5) bounds on top of the upstream Lean project.
# Upstream: hzyhhzy/laver-table-results @ 788199b (Lean 4.33.1, no Mathlib).
set -euo pipefail
UPSTREAM=https://github.com/hzyhhzy/laver-table-results.git
COMMIT=788199b7fa10a0eb4187da18b473613eb6fa42fe
HERE="$(cd "$(dirname "$0")" && pwd)"
WORK="${1:-$HERE/_build}"
if [ ! -d "$WORK/.git" ]; then git clone -q "$UPSTREAM" "$WORK"; fi
git -C "$WORK" checkout -q "$COMMIT"
PROJ="$WORK/laver_table_lower_bounds/lean"
cp "$HERE"/lean/ImprovedBound.lean "$HERE"/lean/StrongerBound.lean "$PROJ/LaverLowerBounds/"
grep -q "LaverLowerBounds.StrongerBound" "$PROJ/LaverLowerBounds.lean" || \
  printf 'import LaverLowerBounds.ImprovedBound\nimport LaverLowerBounds.StrongerBound\n' >> "$PROJ/LaverLowerBounds.lean"
cd "$PROJ"
lake build 2>&1 | tee "$HERE/build.log" | grep -E "error|axioms|Build completed"
# Fail if anything new uses sorry or extra axioms.
if grep -E "(ImprovedBound|StrongerBound).*depends on axioms" -A3 "$HERE/build.log" | grep -q sorryAx; then
  echo "FAIL: sorryAx found"; exit 1; fi
! grep -nE "sorry|native_decide|^axiom" "$HERE"/lean/*.lean
echo "OK: improved bounds verified"
