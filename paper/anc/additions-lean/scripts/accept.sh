#!/usr/bin/env bash
# Run from the pinned workspace after installing the dependency cache.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/logs .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
source scripts/gate.sh
date -Is
lean --version
lake --version
bwrap --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
python3 -I -B scripts/gen_arithmetic.py --check
python3 -I -B scripts/gen_challenge.py --check
python3 -I -B scripts/source_manifest.py >.lake/logs/pre.sha256
gate build
lake build >.lake/logs/build.log 2>&1
tail -1 .lake/logs/build.log
AUDIT_BWRAP="$(command -v bwrap)" bash scripts/audit.sh
gate comparator
COMPARATOR_BWRAP="$PWD/scripts/gated-bwrap.sh" taskset -c "$(awk '/Cpus_allowed_list/{print $2}' /proc/self/status | cut -d- -f1 | cut -d, -f1)" \
  lake comparator --config comparator.json >.lake/logs/comparator.log 2>&1
tail -5 .lake/logs/comparator.log
python3 -I -B scripts/source_manifest.py >.lake/logs/post.sha256
cmp .lake/logs/pre.sha256 .lake/logs/post.sha256
sha256sum --check --quiet .lake/logs/post.sha256
cp .lake/logs/post.sha256 SOURCE.sha256
cp .lake/audit/axioms.log AXIOMS.txt
date -Is
echo 'ACCEPTANCE PASS'
