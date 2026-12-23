#!/bin/sh
# Runs the two files of this folder in Lean. Run ../check.sh first: this reads the modules that it compiled.
#   NOTES    a checkout of https://github.com/anthropics/crypto-notes
#   MATHLIB  a compiled Mathlib at the commit named in the README
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
: "${NOTES:?}" "${MATHLIB:?}"
OUT=$NOTES/notes/000017-index-of-encryption-and-complexity-notes/lean/out
PROJECT=$(ls -d "$OUT"/*key-exchange-from-three-xors_lean | head -1)
LEAN_PATH=$PROJECT:$OUT/000018-pke-from-three-xors_lean:$OUT/shared:$OUT/common:$OUT/bridges:$(ls -d "$MATHLIB"/.lake/build/lib/lean "$MATHLIB"/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':' | sed 's/:$//')
export LEAN_PATH
cd "$HERE/../lean"
for file in Axioms Reach; do
  lean "$HERE/$file.lean"
done
