"""Specialize the pinned RR definitions to the binary ring. Reads data only.
No change to how lists become programs. The verification driver compares the result to the supplied source."""

import hashlib
import re
import sys
from pathlib import Path
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("assertions required")
authority = "1ddce8accb9c6fe7d9d8246c48dcb9d955a2e22de4317c231352a42314e37fb0"


def extract(path):
    with path.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == authority
    with ZipFile(path) as z:
        raw = z.read("lb22_zenodo/FullTable_01_Defs.lean")
    txt = raw.decode().splitlines()

    def take(a, b):
        return "\n".join(txt[a - 1 : b]) + "\n"

    front = """/- Specialized from Rudich and Rousseau, lb22_zenodo,
   FullTable_01_Defs.lean. Apache 2.0, see LICENSE.
   The step datatype and the list-to-program emitter are unchanged.
   Matrix entries now use the two booleans instead of ZMod 2.
   See extract.py for the explicit, line-by-line specialization. -/
namespace Cited
local notation "ℕ" => Nat
local notation "ℤ" => Int
abbrev Matrix (α β R : Type) : Type := α → β → R
def Matrix.of {α β R : Type} (f : α → β → R) : Matrix α β R := f
abbrev Bit3x3Matrix := Matrix (Fin 3) (Fin 3) Bool
def reduceInt (w : Int) : Bool := (w % 2) == 1

"""
    s = take(46, 72)
    assert s.count(" {R : Type} [Ring R]") == 4
    s = re.sub(r"\bR\b", "Bool", s.replace(" {R : Type} [Ring R]", ""))
    assert s.count("getD 0") == 9
    s = (
        s.replace("getD 0", "getD false")
        .replace(" + value_at", " ^^ value_at")
        .replace(" - value_at", " ^^ value_at")
    )
    s = s.replace("(w : Bool) * value_at", "reduceInt w && value_at").replace(
        " * value_at", " && value_at"
    )
    assert s.count(" ^^ ") == 2 and s.count(" && value_at") == 2
    return (
        front + take(27, 42) + s + "\n" + take(93, 99) + take(123, 195) + "\nend Cited\n"
    ).encode()


if __name__ == "__main__":
    data = extract(Path(sys.argv[1]))
    print("specialized", hashlib.sha256(data).hexdigest())
    with Path(sys.argv[2]).open("xb") as f:
        f.write(data)
