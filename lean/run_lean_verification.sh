#!/usr/bin/env bash
set -euo pipefail

# Standalone clean-room Lean 4.31.0 build, axiom audit, and kernel replay script.
# Zero personal paths; works with standard `lake build` + `lake env leanchecker`
# or with a local pre-populated Mathlib v4.31.0 cache via MATHLIB_CACHE_DIR.
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

if [ -n "${MATHLIB_CACHE_DIR:-}" ] && [ ! -e ".lake/packages" ]; then
  if [ -d "$MATHLIB_CACHE_DIR" ]; then
    mkdir -p .lake
    ln -s "$MATHLIB_CACHE_DIR" .lake/packages
  else
    echo "ERROR: MATHLIB_CACHE_DIR does not exist."
    exit 1
  fi
fi

echo "=== [0] Lean toolchain, Mathlib commit & clean status, input SHA-256 ==="
lean --version
if [ ! -d ".lake/packages/mathlib/.git" ]; then
  echo "ERROR: .lake/packages/mathlib/.git missing. Run 'lake exe cache get' or set MATHLIB_CACHE_DIR."
  exit 1
fi
MATHLIB_HEAD="$(git -C ".lake/packages/mathlib" rev-parse HEAD)"
echo "Mathlib commit: ${MATHLIB_HEAD}"
if [ "${MATHLIB_HEAD}" != "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f" ]; then
  echo "ERROR: unexpected Mathlib commit (expected fabf563a7c95a166b8d7b6efca11c8b4dc9d911f)!"
  exit 1
fi
MSTAT="$(git -C ".lake/packages/mathlib" status --short)"
if [ -z "${MSTAT}" ]; then
  echo "Mathlib git status: CLEAN"
else
  echo "ERROR: Mathlib working tree is DIRTY!"
  echo "${MSTAT}"
  exit 1
fi

sha256sum \
  lakefile.toml \
  lean-toolchain \
  lake-manifest.json \
  WernerPovmLhv.lean \
  WernerPovmLhv/Q5.lean \
  WernerPovmLhv/I60Design.lean \
  WernerPovmLhv/PolytopeQ122.lean \
  WernerPovmLhv/CoupledLhv.lean \
  VerifyAxioms.lean

echo "=== [1] Forbidden token & declaration audit ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' WernerPovmLhv WernerPovmLhv.lean; then
  echo "ERROR: forbidden token found!"
  exit 1
fi
if grep -rnE '^\s*import\s+Mathlib\.Tactic\s*$' WernerPovmLhv WernerPovmLhv.lean; then
  echo "ERROR: bare import Mathlib.Tactic found!"
  exit 1
fi
echo "OK: zero forbidden tokens (sorry/admit/axiom/native_decide/unsafe) and zero bare Mathlib.Tactic imports."

echo "=== [2] Clean build with lake build ==="
rm -rf .lake/build
lake build

echo "=== [3] Verify 100% of public theorems & non-private lemmas via #print axioms ==="
DECL_COUNT="$(grep -rnE '^\s*(@\[[^]]+\]\s+)?(theorem|lemma)\s+' WernerPovmLhv WernerPovmLhv.lean | wc -l | tr -d ' ')"
AUDIT_COUNT="$(grep -c '^#print axioms ' VerifyAxioms.lean | tr -d ' ')"
echo "Public theorem/lemma declarations in source: ${DECL_COUNT}"
echo "Axiom print statements in VerifyAxioms.lean: ${AUDIT_COUNT}"
if [ "${DECL_COUNT}" != "${AUDIT_COUNT}" ]; then
  echo "ERROR: declaration count (${DECL_COUNT}) != axiom audit count (${AUDIT_COUNT})!"
  exit 1
fi
lake env lean VerifyAxioms.lean

echo "=== [4] Independent kernel replay with lake env leanchecker --verbose ==="
for mod in WernerPovmLhv.Q5 WernerPovmLhv.I60Design WernerPovmLhv.PolytopeQ122 WernerPovmLhv.CoupledLhv WernerPovmLhv; do
  echo "--- leanchecker --verbose ${mod} ---"
  lake env leanchecker --verbose "${mod}"
done

echo "=== [ALL LEAN 4.31.0 CHECKS PASSED] ==="
