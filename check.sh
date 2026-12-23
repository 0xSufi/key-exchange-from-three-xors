#!/bin/sh
# Builds the proofs and replays them in Lean's kernel with the checker of the crypto-notes repository.
#
# usage: NOTES=/path/to/crypto-notes MATHLIB=/path/to/mathlib4 [JOBS=8] ./check.sh
#
# NOTES is a checkout of https://github.com/anthropics/crypto-notes (checked at commit a9d52cd) that holds at least
#   notes/000017-index-of-encryption-and-complexity-notes, notes/000018-pke-from-three-xors/lean,
#   notes/000053-pke-from-lpn-beyond-alekhnovich/lean and notes/000068-pke-from-plain-minrank/lean.
# MATHLIB is Mathlib at commit d13f23b723b8a846827a245b89c10fc7d3f11612 after `lake exe cache get`.
set -e
here=$(cd "$(dirname "$0")" && pwd)
: "${NOTES:?set NOTES to a checkout of crypto-notes}" "${MATHLIB:?set MATHLIB to a compiled Mathlib}"
export MATHLIB
cd "$NOTES/notes/000017-index-of-encryption-and-complexity-notes/lean"
exec python3 check.py "$here/lean"
