#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SKIP_LEAN=0

for arg in "$@"; do
  case "$arg" in
    --skip-lean)
      SKIP_LEAN=1
      ;;
    *)
      echo "Usage: $0 [--skip-lean]" >&2
      exit 2
      ;;
  esac
done

TMPD="$(mktemp -d)"
cleanup() {
  rm -rf "$TMPD"
}
trap cleanup EXIT

echo "[1/4] Python exact verifier (AST zero-assert + 3-mode -I parity)..."
python3 -I -B -c '
import ast, pathlib, sys
tree = ast.parse(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
if asserts:
    sys.stderr.write(f"FORBIDDEN bare assert in verify.py at lines: {asserts}\n")
    sys.exit(1)
' "$DIR/verify.py"

PY_OUT_1="$(python3 -I -B "$DIR/verify.py")"
PY_OUT_2="$(python3 -I -O -B "$DIR/verify.py")"
PY_OUT_3="$(python3 -I -B -W error "$DIR/verify.py")"
if [ "$PY_OUT_1" != "$PY_OUT_2" ] || [ "$PY_OUT_1" != "$PY_OUT_3" ]; then
  echo "ERROR: Python 3-mode parity mismatch" >&2
  exit 1
fi
echo "  $PY_OUT_1"

echo "[2/4] Python mutation-kill suite..."
python3 -I -B "$DIR/verify.py" --test

echo "[3/4] Strict ISO C11 verifier (-O3 + ASan/UBSan + tamper checks + kernel benchmark)..."
gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic "$DIR/verify.c" -o "$TMPD/verify_o3"
gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  -Wall -Wextra -Werror -pedantic "$DIR/verify.c" -o "$TMPD/verify_san"

C_OUT_O3="$("$TMPD/verify_o3" --cert "$DIR/certificate.json")"
C_OUT_SAN="$("$TMPD/verify_san" --cert "$DIR/certificate.json")"
if [ "$PY_OUT_1" != "$C_OUT_O3" ] || [ "$PY_OUT_1" != "$C_OUT_SAN" ]; then
  echo "ERROR: Python vs C11 stdout parity mismatch" >&2
  echo "  PY : $PY_OUT_1" >&2
  echo "  O3 : $C_OUT_O3" >&2
  echo "  SAN: $C_OUT_SAN" >&2
  exit 1
fi
echo "  C11_PARITY_OK: $C_OUT_O3"

sed 's/"total_axioms": 0/"total_axioms": 1/' "$DIR/certificate.json" > "$TMPD/bad_axioms.json"
if cmp -s "$DIR/certificate.json" "$TMPD/bad_axioms.json"; then
  echo "ERROR: negative tamper bad_axioms was a no-op" >&2
  exit 1
fi
if "$TMPD/verify_o3" --cert "$TMPD/bad_axioms.json" --lean-dir "$DIR/lean" >/dev/null 2>&1; then
  echo "ERROR: C11 -O3 accepted tampered axioms certificate" >&2
  exit 1
fi

sed 's/"total_power": 426/"total_power": 427/' "$DIR/certificate.json" > "$TMPD/bad_power.json"
if cmp -s "$DIR/certificate.json" "$TMPD/bad_power.json"; then
  echo "ERROR: negative tamper bad_power was a no-op" >&2
  exit 1
fi
if "$TMPD/verify_san" --cert "$TMPD/bad_power.json" --lean-dir "$DIR/lean" >/dev/null 2>&1; then
  echo "ERROR: C11 ASan/UBSan accepted tampered power certificate" >&2
  exit 1
fi

BENCH_O3_CHK="$("$TMPD/verify_o3" --bench 200000)"
BENCH_SAN_CHK="$("$TMPD/verify_san" --bench 200000)"
CHK_O3="$(printf '%s\n' "$BENCH_O3_CHK" | sed -n 's/.*checksum=\([0-9]*\).*/\1/p')"
CHK_SAN="$(printf '%s\n' "$BENCH_SAN_CHK" | sed -n 's/.*checksum=\([0-9]*\).*/\1/p')"
if [ -z "$CHK_O3" ] || [ "$CHK_O3" != "$CHK_SAN" ]; then
  echo "ERROR: C11 benchmark checksum mismatch between -O3 and ASan/UBSan" >&2
  exit 1
fi
echo "  $("$TMPD/verify_o3" --bench 2000000)"

if [ "$SKIP_LEAN" -eq 1 ]; then
  echo "[4/4] Lean 4 verification skipped (--skip-lean)."
  echo "ALL_NON_LEAN_CHECKS_PASSED"
  exit 0
fi

echo "[4/4] Cold Lean 4 build + leanchecker --fresh + zero-axiom audit..."
if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: lake not found on PATH (pass --skip-lean to skip Lean checks)" >&2
  exit 1
fi

cp -R "$DIR/lean" "$TMPD/lean_cold"
rm -rf "$TMPD/lean_cold/.lake"

LOCK_FILE="${LEAN_BUILD_LOCK:-/tmp/lean_build.lock}"
flock "$LOCK_FILE" bash -euo pipefail -c '
  cd "$1"
  BUILD_LOG="$2/lake_build.log"
  lake build >"$BUILD_LOG" 2>&1
  if grep -E "warning:|error:" "$BUILD_LOG"; then
    echo "ERROR: Lean build emitted warnings or errors" >&2
    cat "$BUILD_LOG" >&2
    exit 1
  fi
  lake env leanchecker --fresh SpectralPhaseObstruction
  AXIOM_LOG="$2/verify_axioms.log"
  lake env lean VerifyAxioms.lean >"$AXIOM_LOG" 2>&1
  if grep -E "warning:|error:" "$AXIOM_LOG"; then
    echo "ERROR: VerifyAxioms.lean emitted warnings or errors" >&2
    cat "$AXIOM_LOG" >&2
    exit 1
  fi
  TOTAL_LINES="$(grep -c "does not depend on any axioms" "$AXIOM_LOG")"
  BAD_LINES="$(grep -c "depends on axioms:" "$AXIOM_LOG" || true)"
  if [ "$TOTAL_LINES" -ne 197 ] || [ "$BAD_LINES" -ne 0 ]; then
    echo "ERROR: expected 197 zero-axiom theorems, got total=$TOTAL_LINES bad=$BAD_LINES" >&2
    cat "$AXIOM_LOG" >&2
    exit 1
  fi
  echo "  LEAN_VERIFIED theorems=${TOTAL_LINES}/197 axioms=[] leanchecker_fresh=0"
' _ "$TMPD/lean_cold" "$TMPD"

echo "ALL_CHECKS_PASSED"
