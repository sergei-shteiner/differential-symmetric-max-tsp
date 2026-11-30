#!/bin/sh
set -eu
cd "$(dirname "$0")"
build_dir=$(mktemp -d)
trap 'rm -f "$build_dir/GapTransfer.olean" "$build_dir/PathCoverBarrier.olean"; rmdir "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
lean -o "$build_dir/GapTransfer.olean" GapTransfer.lean
lean -o "$build_dir/PathCoverBarrier.olean" PathCoverBarrier.lean
wheel=../497-498-alternating-wheel
lean -R "$wheel" "$wheel/WheelArithmetic.lean"
lean -R "$wheel" "$wheel/WheelEntropy.lean"
lean -R "$wheel" "$wheel/LeanPortGadget.lean"
