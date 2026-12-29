"""Offline reader checks for the paper and its finite matching calculation."""
from __future__ import annotations

import sys

if sys.version_info < (3, 11) or sys.implementation.name != "cpython":
    raise SystemExit("Use CPython 3.11 or later. The reference version is 3.15.1.")
if not __debug__:
    raise SystemExit("Assertions are required. Remove -O, -OO or PYTHONOPTIMIZE.")
if not (sys.flags.isolated and sys.flags.dont_write_bytecode and sys.flags.no_site):
    import os
    os.execv(sys.executable, [sys.executable, "-B", "-IS", __file__, *sys.argv[1:]])

from hashlib import file_digest
from pathlib import Path
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def check_manifest() -> None:
    """Check recorded paths and contents before executing the supplied checks."""
    seen = set()
    manifest = ROOT / "SHA256SUMS"
    if manifest.is_symlink() or not manifest.is_file():
        raise SystemExit("Expected the repository SHA256SUMS.")
    for line in manifest.read_text(encoding="utf-8").splitlines():
        h, sep, name = line.partition("  ")
        path = ROOT / name
        if (not sep or ".." in Path(name).parts or not re.fullmatch("[a-f0-9]{64}", h) or name in seen
                or not name or path.resolve() != path or not path.is_relative_to(ROOT)
                or Path(name).as_posix() != name or Path(name).is_absolute()
                or not path.is_file()):
            raise SystemExit(f"Invalid inventory entry: {name!r}")
        seen.add(name)
        with path.open("rb") as source:
            if file_digest(source, "sha256").hexdigest() != h:
                raise SystemExit(f"Checksum mismatch: {name}")
    essential = {"reading/manuscript.tex", "reading/manuscript.pdf", "evidence/quick.py",
                 "evidence/upper.py", "evidence/printed.py", "evidence/restricted.py",
                 "evidence/proof55/replay.py", "evidence/proof55/CHECKS.sha256",
                 "evidence/evidence.json", "evidence/index_check.py", "evidence/source-locators.tsv"}
    if not essential <= seen:
        raise SystemExit(f"Missing inventory entries: {sorted(essential - seen)}")
    print(f"Checked {len(seen)} file digests.", flush=True)


def main() -> None:
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 evidence/quick.py")
    print(f"CPython {sys.version.split()[0]} · offline reader checks", flush=True)
    check_manifest()
    tasks = [
        ("Signed programs and printed gates", "upper.py", "../reading"),
        ("Printed rows, placements and numerical tables", "printed.py", "../reading"),
        ("Numerical reductions from the cited statements", "restricted.py"),
        ("Claim index and cited source addresses", "index_check.py"),
        ("Row witnesses, price floors and all pair placements", "proof55/replay.py", "quick"),
    ]
    for index, (label, *args) in enumerate(tasks, 1):
        print(f"\n[{index}/{len(tasks)}] {label}", flush=True)
        result = subprocess.run([sys.executable, "-B", "-IS", *args], cwd=HERE,
                                env={**os.environ, "PYTHON_JIT": "0", "PYTHONDONTWRITEBYTECODE": "1"})
        if result.returncode:
            raise SystemExit(f"Check failed: {label} (exit {result.returncode})")
    print("\nPASS  Signed witness, printed data and matching from the 32 supplied rows.")
    print("This run does not regenerate the one-leg census or run Lean.")
    print("See evidence/REPRODUCE.md for those checks and the cited premises.")


if __name__ == "__main__":
    main()
