#!/usr/bin/env bash
# Offline check of the whole bundle. Usage: ./r4.sh
# Reads the bundle, builds Lean in lean/.lake, removes that build, and changes nothing else.
set -euo pipefail
export LC_ALL=C
unset CDPATH BASH_ENV ENV LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC LAKE_HOME LAKE ELAN_TOOLCHAIN 2>/dev/null || true

EXPECTED_COUNT=51
EXPECTED_TREE_SHA="48fc5617dfd50546154ab98adf0019f05e2b28bf0c5937b2a9c3e75b0dce4c83"
EXPECTED_VERDICT_SHA="19d007b5d80d63412dae1f578f5cf0a7b03b83903dc6646179f48831cf44ff0f"
EXPECTED_RECEIPT_SHA="32bab4ad9bce2dcc4e0f0caa068d80e0e8970b72100046ac35e0662b91334ad1"

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

# Walk every component of a path without following links. Prints the clean absolute path.
# The macOS system links /tmp, /var and /etc are the only links accepted.
plain_path() {
  local raw="$1" out="" part rest
  case "$raw" in /*) ;; *) raw="$PWD/$raw" ;; esac
  rest="${raw#/}/"
  while [ -n "$rest" ]; do
    part="${rest%%/*}"
    rest="${rest#*/}"
    case "$part" in
      ""|.) continue ;;
      ..) out="${out%/*}"; continue ;;
    esac
    out="$out/$part"
    if [ -L "$out" ]; then
      case "$out:$(readlink "$out")" in
        /tmp:private/tmp|/tmp:/private/tmp|/var:private/var|/var:/private/var|/etc:private/etc|/etc:/private/etc)
          out="/private$out" ;;
        *) return 1 ;;
      esac
    fi
  done
  printf '%s\n' "${out:-/}"
}

# Files of the bundle, relative, sorted. Everything that is not a directory counts.
list_files() {
  find "$ROOT" ! -type d ! -path "$ROOT/SHA256SUMS" -print \
    | awk -v n="${#ROOT}" '{ print substr($0, n + 2) }' | sort
}

list_dirs() {
  find "$ROOT" -mindepth 1 -type d -print \
    | awk -v n="${#ROOT}" '{ print substr($0, n + 2) }' | sort
}

# Directories implied by a file list on stdin.
parent_dirs() {
  awk '{ p = $0; while (sub(/\/[^\/]*$/, "", p)) print p }' | sort -u
}

run_clean() {
  # run_clean NAME COMMAND...: stdout to NAME.out, and any stderr byte or bad exit is a failure.
  local name="$1"
  shift
  if ! "$@" > "$TMPDIR_R4/$name.out" 2> "$TMPDIR_R4/$name.err"; then
    head -c 4000 "$TMPDIR_R4/$name.out" >&2
    head -c 4000 "$TMPDIR_R4/$name.err" >&2
    echo "FAIL: step $name failed" >&2
    return 1
  fi
  if [ -s "$TMPDIR_R4/$name.err" ]; then
    head -c 4000 "$TMPDIR_R4/$name.err" >&2
    echo "FAIL: step $name wrote to stderr" >&2
    return 1
  fi
}

wait_all() {
  local pid bad=0
  for pid in "$@"; do
    wait "$pid" || bad=1
  done
  [ "$bad" -eq 0 ] || fail "a parallel step failed"
}

harness() {
  python3 -I -B -c 'import sys, runpy; sys.path.insert(0, "vendor"); sys.argv = ["counterfactual_harness"] + sys.argv[1:]; runpy.run_module("counterfactual_harness", run_name="__main__")' "$@"
}

TMPDIR_R4=""
MADE_LAKE=0
ROOT=""
cleanup() {
  local pids
  pids="$(jobs -p)"
  if [ -n "$pids" ]; then
    kill $pids 2>/dev/null || true
    wait 2>/dev/null || true
  fi
  if [ -n "$TMPDIR_R4" ]; then rm -rf "$TMPDIR_R4"; fi
  if [ "$MADE_LAKE" -eq 1 ] && [ -n "$ROOT" ]; then rm -rf "$ROOT/lean/.lake"; fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

stage1() {
  echo "=== [1/5] Links, file set and digests ==="
  local dir bad manifest names count tree sums
  [ ! -L "$0" ] || fail "symlinked script"
  dir="$(dirname "$0")"
  [ ! -L "$dir" ] || fail "symlinked bundle directory"
  ROOT="$(plain_path "$dir")" || fail "symlink in the path of the bundle"
  [ -d "$ROOT" ] && [ -f "$ROOT/r4.sh" ] || fail "bundle root not found"

  if [ -L "$ROOT/lean/.lake" ] || [ -e "$ROOT/lean/.lake" ]; then
    fail "lean/.lake already exists, a cold build is required"
  fi
  bad="$(find "$ROOT" -type l -print)"
  [ -z "$bad" ] || fail "symlink in bundle: $bad"

  manifest="$ROOT/SHA256SUMS"
  [ -f "$manifest" ] || fail "SHA256SUMS missing"
  bad="$(grep -vE '^[0-9a-f]{64}  [A-Za-z0-9_.][A-Za-z0-9_./-]*$' "$manifest" || true)"
  [ -z "$bad" ] || fail "malformed line in SHA256SUMS"
  names="$(awk '{ print $2 }' "$manifest")"
  bad="$(printf '%s\n' "$names" | grep -E '(^|/)\.\.?(/|$)|//|/$' || true)"
  [ -z "$bad" ] || fail "path traversal in SHA256SUMS"
  [ -z "$(tail -c 1 "$manifest")" ] || fail "SHA256SUMS has no final newline"
  [ "$names" = "$(printf '%s\n' "$names" | sort -u)" ] || fail "SHA256SUMS is not strictly sorted"
  count="$(wc -l < "$manifest" | tr -d ' ')"
  [ "$count" = "$EXPECTED_COUNT" ] || fail "expected $EXPECTED_COUNT entries, found $count"

  [ "$names" = "$(list_files)" ] || fail "file set differs from SHA256SUMS"
  [ "$(printf '%s\n' "$names" | parent_dirs)" = "$(list_dirs)" ] || fail "unexpected directory in bundle"

  tree="$(grep -v '  r4\.sh$' "$manifest" | shasum -a 256 | awk '{ print $1 }')"
  [ "$(grep -vc '  r4\.sh$' "$manifest")" = "$((EXPECTED_COUNT - 1))" ] || fail "r4.sh is not listed exactly once"
  [ "$tree" = "$EXPECTED_TREE_SHA" ] || fail "tree digest $tree differs from the pinned one"

  local abs=() name
  while IFS= read -r name; do abs+=("$ROOT/$name"); done <<< "$names"
  sums="$(shasum -a 256 "${abs[@]}" | awk -v n="${#ROOT}" '{ print substr($0, 1, 66) substr($0, n + 68) }')"
  [ "$sums" = "$(cat "$manifest")" ] || fail "a file differs from SHA256SUMS"
  [ "$(shasum -a 256 "$ROOT/data/i2_verdict.json" | awk '{ print $1 }')" = "$EXPECTED_VERDICT_SHA" ] || fail "verdict digest"
  [ "$(shasum -a 256 "$ROOT/data/i2_lean_axioms_receipt.txt" | awk '{ print $1 }')" = "$EXPECTED_RECEIPT_SHA" ] || fail "receipt digest"
  R4_ORIG_SHA="$(shasum -a 256 "$ROOT/r4.sh" | awk '{ print $1 }')"

  TMPDIR_R4="$(mktemp -d "${TMPDIR:-/tmp}/i2_r4.XXXXXX")"
  cp "$manifest" "$TMPDIR_R4/SHA256SUMS.orig"
  printf '%s\n' "$sums" | cmp -s - "$TMPDIR_R4/SHA256SUMS.orig" || fail "SHA256SUMS changed during the first stage"
  cd "$ROOT"

  [ "$(cat lean/lean-toolchain)" = "leanprover/lean4:v4.36.0" ] || fail "unexpected Lean toolchain"
  [ "$(grep -c '^moreLeanArgs = \["-DwarningAsError=true"\]$' lean/lakefile.toml)" = "3" ] || fail "warnings are not errors"
  [ "$(grep -c '^autoImplicit = false$' lean/lakefile.toml)" = "1" ] || fail "autoImplicit not false"
  if grep -qE 'warningAsError\s*=\s*false' lean/lakefile.toml; then fail "warningAsError=false present"; fi
  grep -q '"packages": *\[\]' lean/lake-manifest.json || fail "external Lean package"
  echo "MANIFEST_OK files=$count tree=$tree"
  echo "VERDICT_SHA256=$EXPECTED_VERDICT_SHA"
}

LEAN_SCAN='
import pathlib, re, sys

def strip(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif depth and two == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif two == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise SystemExit("unterminated comment")
    return "".join(out)

banned = re.compile(
    r"(?<![\w.])(sorry|sorryAx|admit|axiom|Classical|choice|native_decide|ofReduceBool|unsafe|partial|opaque|"
    r"implemented_by|implementedBy|extern|Float|set_option|macro|macro_rules|elab|elab_rules|syntax|notation|run_cmd|"
    r"initialize|csimp|simproc|include_str|Lean|Mathlib|Std|Batteries)(?!\w)|#eval|#exit|\x22|\u00ab|\u00bb")
root = pathlib.Path("lean")
modules = sorted(root.joinpath("TopIdObstructions").glob("*.lean"))
names = {"TopIdObstructions." + p.stem for p in modules}
if len(modules) != 13:
    raise SystemExit("expected 13 library modules")
for path in modules + [root.joinpath("TopIdObstructions.lean"), root.joinpath("Check.lean")]:
    code = strip(path.read_text(encoding="utf-8"))
    hit = banned.search(code)
    if hit:
        raise SystemExit("banned Lean token " + repr(hit.group(0)) + " in " + path.name)
    lines = [line.strip() for line in code.splitlines() if line.strip()]
    imports = {line.split()[1] for line in lines if line.startswith("import ")}
    rest = [line for line in lines if not line.startswith("import ")]
    if path.name == "Check.lean":
        if imports != {"TopIdObstructions"} or len(rest) != 436:
            raise SystemExit("unexpected Check.lean")
        for line in rest:
            if not re.fullmatch(r"#print axioms I2\.[A-Za-z0-9_.\x27]+", line):
                raise SystemExit("unexpected line in Check.lean")
        if len(set(rest)) != len(rest):
            raise SystemExit("repeated line in Check.lean")
    elif path.name == "TopIdObstructions.lean":
        if imports != names or rest:
            raise SystemExit("umbrella module must import exactly the library")
    elif not imports <= names:
        raise SystemExit("external import in " + path.name)
print("LEAN_SOURCE_SCAN_OK modules=13 theorems=436")
'

REPORT_CHECK='
import json, sys

def no_float(token):
    raise SystemExit("binary number in JSON")

def pairs(items):
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit("duplicate JSON key")
        out[key] = value
    return out

def load(path):
    with open(path, encoding="utf-8") as handle:
        return json.loads(handle.read(), parse_float=no_float, parse_constant=no_float, object_pairs_hook=pairs)

def same(a, b):
    if type(a) is not type(b):
        return False
    if type(a) is dict:
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if type(a) is list:
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b

def need(cond, text):
    if not cond:
        raise SystemExit("report check failed: " + text)

report, grade, selftest = (load(p) for p in sys.argv[1:4])
need(report["status"] == "PASS", "status")
live = report["harness"]
need(same(live["grade"], {"all_gates_passed": grade["all_gates_passed"], "final_score": grade["final_score"],
     "gates_passed": sum(1 for g in grade["gates"].values() if g["passed"] is True),
     "score_is_exact": grade["score_is_exact"]}), "CLI grade differs from the API grade")
need(same(live["grade"], {"all_gates_passed": True, "final_score": "1.000000000000", "gates_passed": 4,
     "score_is_exact": True}), "grade")
need(grade["verdict_sha256"] == live["verdict_sha256"] == sys.argv[4], "verdict digest")
need(sorted(grade["gates"]) == ["decoy_collapse", "equivariance", "frame_parity", "positive_control"], "gates")
need(selftest["all_passed"] is True and len(selftest["checks"]) == 13, "self-test")
for check in selftest["checks"].values():
    need(check["clean_case_accepted"] is True and check["fault_rejected"] is True, "self-test case")
print("HARNESS_CLI_OK score=" + grade["final_score"] + " gates=4/4 selftest=13/13")
'

FAULT_CHECK='
import json, sys

def no_float(token):
    raise SystemExit("binary number in JSON")

def pairs(items):
    out = {}
    for key, value in items:
        if key in out:
            raise SystemExit("duplicate JSON key")
        out[key] = value
    return out

with open(sys.argv[1], encoding="utf-8") as handle:
    doc = json.loads(handle.read(), parse_float=no_float, parse_constant=no_float, object_pairs_hook=pairs)
if type(doc) is not dict:
    raise SystemExit("unexpected fault report")
got = [doc[k] for k in ("faults_passed", "faults_total", "clean_twins_passed", "distinct_kinds")]
if doc["status"] != "PASS" or got != [168, 168, 168, 130] or any(type(v) is not int for v in got):
    raise SystemExit("unexpected fault report")
rows = doc["results"]
if type(rows) is not list or len(rows) != 168:
    raise SystemExit("unexpected fault row count")
if any(type(row) is not dict or set(row) != {"kind", "name"} or type(row["name"]) is not str or type(row["kind"]) is not str or not row["name"] or not row["kind"] for row in rows):
    raise SystemExit("unexpected fault row shape")
if len({row["name"] for row in rows}) != 168 or len({row["kind"] for row in rows}) != 130:
    raise SystemExit("fault rows are not distinct")
print("FAULT_SUITE_OK faults=168/168 clean_twins=168/168 kinds=130")
'

stage2() {
  echo "=== [2/5] Exact verifier in three modes and harness parity ==="
  local v=src/verify_i2_topid.py
  python3 -I -B -c "$LEAN_SCAN"
  run_clean mode1 python3 -I -B "$v" & local p1=$!
  run_clean mode2 python3 -I -O -B "$v" & local p2=$!
  run_clean mode3 python3 -I -B -W error "$v" --out-verdict "$TMPDIR_R4/verdict.json" & local p3=$!
  run_clean grade harness grade data/i2_verdict.json & local p4=$!
  wait_all "$p1" "$p2" "$p3" "$p4"
  cmp "$TMPDIR_R4/mode1.out" "$TMPDIR_R4/mode2.out"
  cmp "$TMPDIR_R4/mode1.out" "$TMPDIR_R4/mode3.out"
  cmp data/i2_verdict.json "$TMPDIR_R4/verdict.json"
  echo "VERIFIER_3MODE_OK sha256=$(shasum -a 256 "$TMPDIR_R4/mode1.out" | awk '{ print $1 }')"
  # The self-test may report that the host has no network sandbox. Nothing else is accepted on stderr.
  harness self-test > "$TMPDIR_R4/selftest.out" 2> "$TMPDIR_R4/selftest.err" || fail "harness self-test"
  if grep -vqE '^network isolation: [a-z]+$' "$TMPDIR_R4/selftest.err"; then fail "harness self-test stderr"; fi
  python3 -I -B -c "$REPORT_CHECK" "$TMPDIR_R4/mode1.out" "$TMPDIR_R4/grade.out" "$TMPDIR_R4/selftest.out" "$EXPECTED_VERDICT_SHA"
}

stage3() {
  echo "=== [3/5] Planted faults ==="
  local v=src/verify_i2_topid.py
  run_clean fault1 python3 -I -B "$v" --fault-test & local p1=$!
  run_clean fault2 python3 -I -O -B "$v" --fault-test & local p2=$!
  run_clean fault3 python3 -I -B -W error "$v" --fault-test & local p3=$!
  wait_all "$p1" "$p2" "$p3"
  cmp "$TMPDIR_R4/fault1.out" "$TMPDIR_R4/fault2.out"
  cmp "$TMPDIR_R4/fault1.out" "$TMPDIR_R4/fault3.out"
  python3 -I -B -c "$FAULT_CHECK" "$TMPDIR_R4/fault1.out"
}

stage4() {
  echo "=== [4/5] Cold Lean build, axioms, structural audit and kernel replay ==="
  export LEAN_NUM_THREADS=1
  [ ! -e lean/.lake ] && [ ! -L lean/.lake ] || fail "lean/.lake appeared before the build"
  MADE_LAKE=1
  cd "$ROOT/lean"
  run_clean build lake build
  # KernelAudit.lean imports Check, so Check is built before the parallel steps start.
  run_clean build_check lake build Check
  echo "LAKE_BUILD_OK"
  run_clean axioms lake env lean -DwarningAsError=true Check.lean & local p1=$!
  run_clean audit lake env lean -DwarningAsError=true KernelAudit.lean & local p2=$!
  run_clean build2 lake build Check KernelAudit & local p3=$!
  wait_all "$p1" "$p2" "$p3"
  if grep -qE 'Classical\.choice|sorryAx|ofReduceBool|trustCompiler' "$TMPDIR_R4/axioms.out"; then fail "forbidden axiom"; fi
  grep -qx 'I2_KERNEL_AUDIT_ALL_OK=1' "$TMPDIR_R4/audit.out" || fail "kernel audit marker missing"
  grep -qx 'modules=14 constants=2240 theorems=436 locked=286 headlines=75 instances=1' "$TMPDIR_R4/audit.out" || fail "kernel audit counts"
  cat "$TMPDIR_R4/audit.out"
  run_clean fresh1 lake env leanchecker --fresh TopIdObstructions & p1=$!
  run_clean fresh2 lake env leanchecker --fresh Check & p2=$!
  run_clean fresh3 lake env leanchecker --fresh KernelAudit & p3=$!
  wait_all "$p1" "$p2" "$p3"
  echo "LEANCHECKER_FRESH_OK=3/3"
  { cat "$TMPDIR_R4/axioms.out"; echo "leanchecker_fresh_exit=0"; } > "$TMPDIR_R4/receipt.txt"
  cd "$ROOT"
  cmp data/i2_lean_axioms_receipt.txt "$TMPDIR_R4/receipt.txt"
  echo "AXIOM_RECEIPT_OK theorems=436 choice=0 sorry=0"
}

stage5() {
  echo "=== [5/5] Bundle unchanged ==="
  local names
  rm -rf "$ROOT/lean/.lake"
  if [ -e "$ROOT/lean/.lake" ] || [ -L "$ROOT/lean/.lake" ]; then fail "lean/.lake is still present"; fi
  MADE_LAKE=0
  [ -z "$(find "$ROOT" -type l -print)" ] || fail "symlink appeared during the run"
  diff -u "$TMPDIR_R4/SHA256SUMS.orig" "$ROOT/SHA256SUMS" >&2 || fail "SHA256SUMS changed during the run"
  [ "$(shasum -a 256 "$ROOT/r4.sh" | awk '{ print $1 }')" = "$R4_ORIG_SHA" ] || fail "r4.sh changed during the run"
  shasum -a 256 --strict -c "$TMPDIR_R4/SHA256SUMS.orig" > "$TMPDIR_R4/final.out" 2>&1 || fail "a file changed during the run"
  awk '{ print $2 }' "$TMPDIR_R4/SHA256SUMS.orig" > "$TMPDIR_R4/names.txt"
  # Both lists are files because the macOS diff copies a piped list to /tmp and ignores TMPDIR.
  list_files > "$TMPDIR_R4/names_now.txt"
  diff -u "$TMPDIR_R4/names.txt" "$TMPDIR_R4/names_now.txt" >&2 || fail "file set changed during the run"
  [ "$(parent_dirs < "$TMPDIR_R4/names.txt")" = "$(list_dirs)" ] || fail "directory appeared during the run"
  echo "BUNDLE_UNCHANGED_OK files=$EXPECTED_COUNT"
}

main() {
  stage1
  stage2
  stage3
  stage4
  stage5
  echo "R4_ALL_CHECKS_PASSED"
}

main "$@"
exit 0
