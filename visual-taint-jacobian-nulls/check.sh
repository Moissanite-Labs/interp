#!/usr/bin/env bash
set -euo pipefail

export CUDA_VISIBLE_DEVICES=""
export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TMPDIR_RUN="$(mktemp -d)"
trap 'rm -rf "${TMPDIR_RUN:?}"' EXIT

SKIP_LEAN=0
for arg in "$@"; do
  case "$arg" in
    --skip-lean) SKIP_LEAN=1 ;;
    *)
      echo "usage: $0 [--skip-lean]" >&2
      exit 2
      ;;
  esac
done

echo "[1/3] Python 3-mode parity and mutation suite"
python3 -I -B "$SCRIPT_DIR/verify.py" > "$TMPDIR_RUN/py_std.out"
python3 -I -O -B "$SCRIPT_DIR/verify.py" > "$TMPDIR_RUN/py_opt.out"
python3 -I -B -W error "$SCRIPT_DIR/verify.py" > "$TMPDIR_RUN/py_werr.out"
diff -u "$TMPDIR_RUN/py_std.out" "$TMPDIR_RUN/py_opt.out"
diff -u "$TMPDIR_RUN/py_std.out" "$TMPDIR_RUN/py_werr.out"
python3 -I -B "$SCRIPT_DIR/verify.py" --test > "$TMPDIR_RUN/py_test.out"
tail -n 3 "$TMPDIR_RUN/py_test.out"

echo "[2/3] C11 (-O3 and ASan/UBSan) byte-identical parity, negative tests, and benchmark"
cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic \
  "$SCRIPT_DIR/verify.c" -o "$TMPDIR_RUN/verify_o3"
cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic \
  "$SCRIPT_DIR/verify.c" -o "$TMPDIR_RUN/verify_asan"

(
  cd "$SCRIPT_DIR"
  "$TMPDIR_RUN/verify_o3" > "$TMPDIR_RUN/c_o3.out"
  "$TMPDIR_RUN/verify_asan" > "$TMPDIR_RUN/c_asan.out"
)
diff -u "$TMPDIR_RUN/py_std.out" "$TMPDIR_RUN/c_o3.out"
diff -u "$TMPDIR_RUN/py_std.out" "$TMPDIR_RUN/c_asan.out"

python3 -I -B - "$SCRIPT_DIR" "$TMPDIR_RUN" << 'PY'
import hashlib
import json
import pathlib
import subprocess
import sys

root = pathlib.Path(sys.argv[1])
tmpd = pathlib.Path(sys.argv[2])
c_bin = str(tmpd / "verify_asan")
orig_text = (root / "certificate.json").read_text(encoding="utf-8")

def check_rejected(tag: str, mutated: str) -> None:
    if mutated == orig_text:
        raise RuntimeError(f"mutation {tag} was a no-op")
    p = tmpd / f"bad_{tag}.json"
    p.write_text(mutated, encoding="utf-8")
    r_c = subprocess.run([c_bin, "--cert", str(p)], cwd=str(root), capture_output=True, text=True)
    r_p = subprocess.run([sys.executable, "-I", "-B", str(root / "verify.py"), "--cert", str(p)], capture_output=True, text=True)
    if r_c.returncode == 0 or r_p.returncode == 0:
        raise RuntimeError(f"false accept on {tag}: c={r_c.returncode} py={r_p.returncode}")

check_rejected("dup_key", orig_text.replace('"grid_n": 8', '"grid_n": 8, "grid_n": 8', 1))
bad = json.loads(orig_text)
bad["logits"]["raw"][0] += 1
check_rejected("tampered_logit", json.dumps(bad))

bad = json.loads(orig_text)
bad["signal"][0][0] = 0
payload = {k: v for k, v in bad.items() if k != "sha256"}
bad["sha256"] = hashlib.sha256(
    json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
).hexdigest()
check_rejected("resigned_signal", json.dumps(bad))

bad = json.loads(orig_text)
bad["amplification"]["raw_over_box"] = [104, 10]
check_rejected("unreduced_fraction", json.dumps(bad))
print("c11_and_py_negative_tamper_checks=4/4 rejected")
PY

(
  cd "$SCRIPT_DIR"
  "$TMPDIR_RUN/verify_o3" --bench 2000 | tail -n 1
)

if [ "$SKIP_LEAN" -eq 0 ]; then
  echo "[3/3] Lean 4.36.0 cold build, leanchecker --fresh, and empty-axiom audit"
  [ -d "$HOME/.elan/bin" ] && export PATH="$HOME/.elan/bin:$PATH"
  [ -d "$HOME/.local/bin" ] && export PATH="$HOME/.local/bin:$PATH"
  command -v lake >/dev/null 2>&1 || { echo "lake not found in PATH" >&2; exit 1; }
  command -v leanchecker >/dev/null 2>&1 || { echo "leanchecker not found in PATH" >&2; exit 1; }

  cp -r "$SCRIPT_DIR/lean" "$TMPDIR_RUN/lean"
  rm -rf "${TMPDIR_RUN:?}/lean/.lake"
  (
    cd "$TMPDIR_RUN/lean"
    lake build 2>&1 | tee "$TMPDIR_RUN/lake_build.log"
    if grep -iE '(^|: )warning:' "$TMPDIR_RUN/lake_build.log" >/dev/null; then
      echo "unexpected Lean compiler warning" >&2
      exit 1
    fi
    lake env leanchecker --fresh VisualTaint
    lake env lean VerifyAxioms.lean > "$TMPDIR_RUN/axioms.log"
  )
  python3 -I -B - "$TMPDIR_RUN/axioms.log" << 'PY'
import pathlib
import sys

lines = [ln.strip() for ln in pathlib.Path(sys.argv[1]).read_text(encoding="utf-8").splitlines() if ln.strip()]
bad = [ln for ln in lines if "does not depend on any axioms" not in ln]
if bad:
    raise RuntimeError(f"non-empty axiom output: {bad[:5]}")
if len(lines) != 111:
    raise RuntimeError(f"expected 111 axiom checks, got {len(lines)}")
print(f"lean_axioms_empty={len(lines)}/111")
PY
else
  echo "[3/3] Lean check skipped (--skip-lean)"
fi

echo "ALL CHECKS PASSED"
