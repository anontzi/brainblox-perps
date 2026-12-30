#!/bin/sh
# Builds the Lean verifier and vault with lean-svm and checks the theorem. Needs git and `lake` (install elan).
set -eu
cd "$(dirname "$0")"
here=$PWD
rev=8393f43f591e5caf7a0b4e68725d0d231bc7bc44
svm=${LEAN_SVM_DIR:-$here/.lean-svm}
[ -d "$svm" ] || git clone https://github.com/aeyakovenko/lean-svm "$svm"
git -C "$svm" checkout -q "$rev"
cp MlDsa.lean LeanVault.lean LeanVaultProof.lean "$svm/Examples/"
mkdir -p build
cd "$svm"
lake build lean-svm Examples.MlDsa Examples.LeanVault
# The theorem. The build prints the axioms it depends on.
lake build Examples.LeanVaultProof > "$here/build/proof.log" 2>&1 || { cat "$here/build/proof.log"; exit 1; }
grep "LeanVault.withdraw_needs_both" "$here/build/proof.log"
export LEAN_PATH=.lake/build/lib/lean
.lake/build/bin/lean-svm build Examples.MlDsa MlDsa.entry -o "$here/build/mldsa.so" --certify
.lake/build/bin/lean-svm build Examples.LeanVault LeanVault.entry -o "$here/build/leanvault.so" --certify
