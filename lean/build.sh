#!/bin/sh
# Builds the Lean verifier, vault and balance guard with lean-svm and checks the theorems. Needs git and `lake` (install elan).
set -eu
cd "$(dirname "$0")"
here=$PWD
rev=8393f43f591e5caf7a0b4e68725d0d231bc7bc44
svm=${LEAN_SVM_DIR:-$here/.lean-svm}
[ -d "$svm" ] || git clone https://github.com/aeyakovenko/lean-svm "$svm"
git -C "$svm" checkout -q "$rev"
cp MlDsa.lean LeanVault.lean LeanVaultProof.lean Guard.lean GuardProof.lean "$svm/Examples/"
mkdir -p build
cd "$svm"
lake build lean-svm Examples.MlDsa Examples.LeanVault Examples.Guard
# The theorem. The build prints the axioms it depends on.
lake build Examples.LeanVaultProof > "$here/build/proof.log" 2>&1 || { cat "$here/build/proof.log"; exit 1; }
grep "LeanVault.withdraw_needs_both" "$here/build/proof.log"
lake build Examples.GuardProof > "$here/build/guard-proof.log" 2>&1 || { cat "$here/build/guard-proof.log"; exit 1; }
grep "Guard.floor_holds" "$here/build/guard-proof.log"
export LEAN_PATH=.lake/build/lib/lean
.lake/build/bin/lean-svm build Examples.MlDsa MlDsa.entry -o "$here/build/mldsa.so" --certify
.lake/build/bin/lean-svm build Examples.LeanVault LeanVault.entry -o "$here/build/leanvault.so" --certify
.lake/build/bin/lean-svm build Examples.Guard Guard.entry -o "$here/build/guard.so" --certify
