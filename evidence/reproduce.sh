#!/bin/sh
# Common local and CI entry point. Each invocation owns a fresh work directory.
set -eu
umask 077
fail() { printf '%s\n' "$*" >&2; exit 2; }
test "$#" -eq 2 || fail "Usage: sh evidence/reproduce.sh reader|lean|finite NEW_WORK_DIRECTORY"
mode=$1
case "$mode" in reader|lean|finite) ;; *) fail "Unknown check: $mode" ;; esac
src=$(CDPATH='' cd -P -- "$(dirname "$0")" && pwd -P)
root=$(dirname "$src")
case "$2" in ''|-*) fail "Choose a work directory outside the release tree." ;; esac
parent=$(CDPATH='' cd -P -- "$(dirname "$2")" && pwd -P)
work="$parent/$(basename "$2")"
case "$work" in "$root"|"$root"/*) fail "Keep work outside the release tree." ;; esac
: "${PY:?Set PY to the absolute CPython executable path}"
case "$PY" in /*) test -x "$PY" ;; *) fail "PY must be an absolute path." ;; esac
case "$mode" in
  lean)
    case "${LEAN_BIN:-}" in /*) ;; *) fail "Set LEAN_BIN to the absolute Lean 4.36.0 bin directory." ;; esac
    test -x "$LEAN_BIN/lean" && test -x "$LEAN_BIN/leanchecker" || fail "Missing Lean executables."
    ;;
  finite)
    case "${CXX:-}" in /*) test -x "$CXX" ;; *) fail "Set CXX to the absolute C++20 compiler executable path." ;; esac
    export CXX
    ;;
esac
mkdir "$work"
printf 'Mode %s\nWork directory %s\n' "$mode" "$work"
export PYTHON_JIT=0 PYTHONDONTWRITEBYTECODE=1
cd "$src"
python_check() { "$PY" -B -IS "$@"; }
proof_check() { python_check proof55/replay.py "$@"; }
python_check -VV
python_check quick.py
case "$mode" in
  reader)
    proof_check pairs "$work/verify-pairs"
    python_check rectangle/check.py proof55
    python_check rectangle/controls.py proof55
    python_check entry/face_examples.py proof55
    python_check entry/verify.py "$work/verify-wire-finite"
    printf '%s\n' 'PASS reader checks, both matchers and finite wire and rectangle controls.'
    ;;
  lean)
    "$LEAN_BIN/lean" --version
    python_check entry/verify.py "$work/verify-wire" --lean-bin "$LEAN_BIN"
    proof_check formal "$work/verify-lean" --lean-bin "$LEAN_BIN"
    printf '%s\n' 'PASS both kernel replays. The minimum theorem takes the cited bounds and two inclusions as inputs.'
    ;;
  finite)
    "$CXX" --version
    proof_check roots "$work/verify-roots"
    primary="$work/verify-main"
    proof_check finite "$primary"
    proof_check coverage "$work/verify-cover" --finite "$primary"
    proof_check opposite "$work/verify-other" --finite "$primary"
    proof_check bits "$work/verify-bits" --finite "$primary"
    proof_check recheck "$primary"
    python_check recount.py "$primary/out"
    cmp expected-single.sha256 "$work/verify-bits/single.sha256"
    python_check - "$work/verify-bits/every-single" <<'PY'
from hashlib import file_digest
from pathlib import Path
import sys
folder = Path(sys.argv[1])
rows = Path("expected-single.sha256").read_text().splitlines()
names = set()
for line in rows:
    digest, name = line.split("  ", 1)
    assert name not in names and Path(name).name == name and not (folder/name).is_symlink()
    names.add(name)
    with (folder/name).open("rb") as source:
        assert file_digest(source, "sha256").hexdigest() == digest, name
assert len(names) == 22 and names == {p.name for p in folder.iterdir()}
print("All 22 unscreened output streams match.")
PY
    printf '%s\n' 'PASS finite enumeration and comparisons. See the paper for the reduction to these domains.'
    ;;
esac
