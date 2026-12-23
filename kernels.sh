#!/bin/sh
# Checks the theorems in two kernels other than Lean's (con-leche and nanoda), and audits what the statements reach.
# Run ./check.sh first: this reads the modules that it compiled. kernels/claims.txt names the folder they are in,
# which follows the path of this folder, so it has to be edited if this folder moves.
#   NOTES    a checkout of https://github.com/anthropics/crypto-notes
#   MATHLIB  a compiled Mathlib at the commit named in the README
#   LEAN435  the unpacked release of Lean 4.35.0, which ships the two kernels
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
: "${NOTES:?}" "${MATHLIB:?}" "${LEAN435:?}"
OUT=$NOTES/notes/000017-index-of-encryption-and-complexity-notes/lean/out
LEAN_PATH=$(ls -d "$MATHLIB"/.lake/build/lib/lean "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':' | sed 's/:$//')
export HERE OUT NOTES LEAN435 LEAN_PATH
cd "$HERE/kernels"
python3 "$NOTES/tools/lean/check.py" audit
exec python3 "$NOTES/tools/lean/check.py" kernels
