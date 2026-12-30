#!/usr/bin/env bash
# Entry point for local verification and GitHub Actions.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
# Fetch only the transitive dependencies of the Mathlib imports in Basic.
# Pass --offline after the first build to reuse the installed dependencies.
case "${1:-}" in
  '') lake exe cache get $(awk '$1=="import" && $2 ~ /^Mathlib\./ {print $2}' AffineRank/Basic.lean) ;;
  --offline) ;;
  *) echo 'usage: bash verify-lean.sh [--offline]' >&2; exit 2 ;;
esac
lake build AffineRank
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose AffineRank
