#!/bin/sh
# Checks the whole development with Lean 4.19.0 (no other library).
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/STliFT build/RelRoots
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by' STliFT/*.lean RelRoots/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in Ring Powers Field Order Rationals Sequences Reals; do
  echo "$m"
  "$LEAN" -j1 -o "build/RelRoots/$m.olean" "RelRoots/$m.lean"
done
for m in Defs Ring Basic Link Positive Window21 Data Gap21 Seed21 Base Order Frames Solve Correct \
    Family Law Growth Limit Joint Near NearPair Examples Main Audit Real Infimum Value; do
  echo "$m"
  "$LEAN" -j1 -o "build/STliFT/$m.olean" "STliFT/$m.lean"
done
echo "all files checked"
