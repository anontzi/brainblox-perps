#!/usr/bin/env bash
# On a big-memory pod: compile Percolator's core program, check it against their listed hash, then run its kernel proof.
# Progress in /root/out/log.txt; /root/out/compiled and /root/out/finished mark the two stages.
set -euxo pipefail
mkdir -p /root/out /root/work
exec > /root/out/log.txt 2>&1
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq && apt-get install -y -qq curl git time python3 ca-certificates >/dev/null
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH=/root/.elan/bin:$PATH
cd /root/work
git clone -q https://github.com/aeyakovenko/percolator-lean && cd percolator-lean
git checkout -q a6c7e9d
lake build lean-svm:lean-svm Percolator.Core.Program
mkdir -p build
LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Program Percolator.Core.program -o build/percolator.so --certify
sha256sum build/percolator.so | tee /root/out/sha256
grep -q "$(cut -d' ' -f1 /root/out/sha256)" programs.json
gzip -9c build/percolator.so | base64 -w0 > /root/out/percolator.so.gz.b64
touch /root/out/compiled
# The proof that the compiled file does what the Lean program says.
status=0
MIN_GB=150 PARALLEL=1 CERTIFY_JOBS=8 timeout 9000 scripts/certify-programs.sh --core Percolator.Core.program || status=$?
cp build/certify-programs/summary.txt /root/out/summary.txt || true
echo "$status" > /root/out/finished
