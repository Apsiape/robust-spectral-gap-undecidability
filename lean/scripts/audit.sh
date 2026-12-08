#!/usr/bin/env bash
# Independent audit of a built checkout. Run from the lean/ folder after `lake exe cache get` and
# `lake build`; it uses the toolchain pinned in lean-toolchain and writes everything to .lake/audit/.
#   1. Axioms: elaborates RobustGap/Audit.lean, AuditC3a.lean and AuditC3b.lean and requires that each
#      of the 26 targets in scripts/targets.txt depends on exactly [propext, Classical.choice, Quot.sound].
#   2. Sorry count: `sorry` (as a word, comments included) in the default library RobustGap/ must be 0.
#   3. Statements: builds the Challenge library, exports Challenge and RobustGap.Solution with the
#      toolchain's leanexport, and compares the two exports with scripts/compare_exports.py.
#   4. Kernels: replays the Solution export with `leanchecker --from-export` and with nanoda.
# Optional: AUDIT_BWRAP=/path/to/bwrap runs each export in a read-only, network-free bubblewrap sandbox.
# Prints "AUDIT PASS" and exits 0 only if every step passes.
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd -P)
OUT=.lake/audit
mkdir -p "$OUT"
rm -f "$OUT"/*
fail() { echo "== AUDIT FAIL: $1"; exit 1; }
export LEAN_NUM_THREADS=1

TC=$(lean --print-prefix)
LEANEXPORT=${LEANEXPORT:-$TC/bin/leanexport}
LEANCHECKER=${LEANCHECKER:-$TC/bin/leanchecker}
NANODA=${NANODA:-$TC/bin/nanoda_bin}
echo "== toolchain: $(lean --version)"

# 1. Axioms of the 26 targets.
for f in RobustGap/Audit.lean RobustGap/AuditC3a.lean RobustGap/AuditC3b.lean; do
  rc=0; lake env lean -j1 -M6144 "$f" >> "$OUT/axioms.log" 2>&1 || rc=$?
  echo "== lake env lean -j1 -M6144 $f EXIT=$rc"
  [ "$rc" -eq 0 ] || { cat "$OUT/axioms.log"; fail "$f"; }
done
grep "depends on axioms" "$OUT/axioms.log" || true
missing=0
while read -r t; do
  [ -n "$t" ] || continue
  grep -qF "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$OUT/axioms.log" || {
    echo "== target without the exact standard axiom line: $t"; missing=$((missing + 1)); }
done < scripts/targets.txt
lines=$(grep -c "depends on axioms" "$OUT/axioms.log" || true)
echo "== axiom lines: $lines; targets: $(grep -c . scripts/targets.txt); targets not exactly [propext, Classical.choice, Quot.sound]: $missing"
[ "$missing" -eq 0 ] && [ "$lines" -eq "$(grep -c . scripts/targets.txt)" ] || fail "axioms"

# 2. Sorry count of the default library.
sorries=$( (grep -w -o sorry RobustGap/*.lean || true) | wc -l)
echo "== sorry in RobustGap/*.lean ($(ls RobustGap/*.lean | wc -l) files): $sorries"
[ "$sorries" -eq 0 ] || fail "sorry in the default library"

# 3. Challenge build, exports and comparison.
rc=0; lake build Challenge > "$OUT/challenge-build.log" 2>&1 || rc=$?
tail -n 1 "$OUT/challenge-build.log"
echo "== lake build Challenge EXIT=$rc; 'declaration uses sorry' warnings (one per target when built): $(grep -c 'declaration uses .sorry.' "$OUT/challenge-build.log" || true)"
[ "$rc" -eq 0 ] || fail "lake build Challenge"
LP=$(lake env printenv LEAN_PATH)
TARGETS=$(tr '\n' ' ' < scripts/targets.txt)
BUILTINS="Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
export_module() {  # <Dotted.Module> <outfile>
  local rc=0
  if [ -n "${AUDIT_BWRAP:-}" ]; then
    # shellcheck disable=SC2086
    "$AUDIT_BWRAP" --ro-bind / / --tmpfs /home --tmpfs /root --tmpfs /tmp --dir /tmp/home \
      --ro-bind "$ROOT" "$ROOT" --ro-bind "$TC" "$TC" \
      --dev /dev --proc /proc --clearenv --tmpfs /run --tmpfs /var \
      --setenv PATH "$TC/bin:/usr/bin:/bin" --setenv LEAN_ABORT_ON_PANIC 1 --setenv LEAN_PATH "$LP" \
      --setenv HOME /tmp/home --setenv LEAN_NUM_THREADS 1 --unshare-all --die-with-parent --new-session \
      --chdir "$ROOT" -- "$LEANEXPORT" "$1" -- $TARGETS $BUILTINS > "$2" 2> "$2.err" || rc=$?
  else
    # shellcheck disable=SC2086
    env LEAN_PATH="$LP" LEAN_NUM_THREADS=1 "$LEANEXPORT" "$1" -- $TARGETS $BUILTINS > "$2" 2> "$2.err" || rc=$?
  fi
  echo "== export $1 EXIT=$rc BYTES=$(stat -c %s "$2") SHA256=$(sha256sum "$2" | cut -d' ' -f1)"
  if [ "$rc" -ne 0 ] || [ ! -s "$2" ]; then head -c 600 "$2.err"; fail "export $1"; fi
}
export_module Challenge "$OUT/Challenge.ndjson"
export_module RobustGap.Solution "$OUT/Solution.ndjson"
rc=0; python3 -I -B scripts/compare_exports.py "$OUT/Challenge.ndjson" "$OUT/Solution.ndjson" scripts/targets.txt \
  > "$OUT/secondary-check.log" 2>&1 || rc=$?
cat "$OUT/secondary-check.log"; echo "== SECONDARY CHECK EXIT=$rc"
[ "$rc" -eq 0 ] || fail "export comparison"

# 4. Two kernels on the Solution export.
rc=0; "$LEANCHECKER" --from-export "$OUT/Solution.ndjson" > "$OUT/leanchecker.log" 2>&1 || rc=$?
cat "$OUT/leanchecker.log"; echo "== LEANCHECKER EXIT=$rc"
[ "$rc" -eq 0 ] && grep -q "accepts the solution" "$OUT/leanchecker.log" || fail "leanchecker"
cat > "$OUT/nanoda.json" <<EOF
{
  "use_stdin": false,
  "export_file_path": "$ROOT/$OUT/Solution.ndjson",
  "num_threads": 1,
  "nat_extension": true,
  "string_extension": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true
}
EOF
rc=0; "$NANODA" "$OUT/nanoda.json" > "$OUT/nanoda.log" 2>&1 || rc=$?
cat "$OUT/nanoda.log"; echo "== NANODA EXIT=$rc"
[ "$rc" -eq 0 ] || fail "nanoda"
echo "AUDIT PASS"
