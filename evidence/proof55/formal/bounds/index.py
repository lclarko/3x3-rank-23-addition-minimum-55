"""Transcribe twelve archived theorem *types*, without importing their proofs.
The ring version is given explicitly, the table is identified with wang_table.
Complete projected conjuncts are checked by Lean, not by this generator."""

import ast
import hashlib
import re
import sys
from pathlib import Path
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("assertions required")


def render(zipname, root):
    with zipname.open("rb") as f:
        assert (
            hashlib.file_digest(f, "sha256").hexdigest()
            == "1ddce8accb9c6fe7d9d8246c48dcb9d955a2e22de4317c231352a42314e37fb0"
        )
    with ZipFile(zipname) as z:

        def txt(f):
            return z.read("lb22_zenodo/" + f + ".lean").decode()

        definitions = txt("FullTable_02_Defs").splitlines()
        table = "\n".join(txt("FullTable_02_Wang").splitlines()[12:520])
        source = txt("FullTable_03_Theorems")
        assert "theorem table_is_the_campaign_table : table = wang_table :=" in txt(
            "FullTable_02_Theorems"
        )
        assert "(table[i]!).map mask_matrix" in txt("FullTable_03_Defs")
    nums = ast.literal_eval(
        (root / "Mission53/CoverTable.lean")
        .read_text()
        .split("def cited : List Nat := ")[1]
        .splitlines()[0]
    )
    nums.remove(321)
    assert len(nums) == 167 and nums == sorted(set(nums)) and {303, 321, 492, 495}.isdisjoint(nums)
    header = """import Equivalence
/- Literal table and theorem statement bodies from Rudich and Rousseau,
   lb22_zenodo, FullTable_02_Wang and FullTable_03_Theorems. Apache 2.0.
   These are TYPES, not local proofs of the published bounds. In this
   transcription the bit field is Boolean, and table is replaced using
   FullTable_02_Theorems.table_is_the_campaign_table. No source axioms. -/
namespace Cited
local notation "ℕ" => Nat
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
"""
    body = (
        header
        + table
        + "\n\n"
        + """def conditions_of_element (i : Nat) := (wang_table[i]!).map mask_matrix

"""
        + "\n".join(definitions[33:43])
        + "\n\n"
    )
    assert re.match("def wang_table : List ", table)
    table_list = ast.literal_eval(
        "\n".join(x.split("--")[0] for x in table.splitlines()).split(":=")[1]
    )
    assert len(table_list) == 496
    loc = {}
    items = []
    tagged = []
    for name, block in re.findall(
        r"(?ms)^theorem (row_[0-9]_(?:exact|bounds)) :\n(.*?) :=\n  aux_\1\b", source
    ):
        witnesses = re.findall(
            r"(TableAtLeast|TableExactly) \(conditions_of_element (\d+)\) (\d+)", block
        )
        if not set(int(i) for _, i, _ in witnesses) & set(nums):
            continue
        n = len(witnesses)
        assert n == len(block.splitlines()) and n > 1
        for j, (kind, i, bound) in enumerate(witnesses):
            k = int(i)
            v = int(bound)
            assert k not in loc
            proj = (
                f"b.{name}"
                + ".2" * j
                + (".1" if j < n - 1 else "")
                + (".2" if kind == "TableExactly" else ".1")
            )
            loc[k] = v, proj
            if k in nums:
                tagged.append((k, v, kind, name, j, n))
        items.append(name)
        body += f"def {name} : Prop :=\n{block}\n\n"
    assert len(items) == 12 and len(loc) == 493 and len(tagged) == 167
    body += "structure Twelve : Prop where\n"
    for name in items:
        body += f"  {name} : Cited.{name}\n"
    body += "\n/-- The narrower parameter. Only these lower conjuncts are needed. -/\n"
    body += (
        "def selected : List (Nat × Nat) := [\n  "
        + ",\n  ".join(f"({k},{loc[k][0]})" for k in nums)
        + "]\n\n"
    )
    body += """def Projected : Prop :=
  ∀ p ∈ selected, SourceBound (conditions_of_element p.1) p.2

inductive AllBounds : List (Nat × Nat) → Prop
  | nil : AllBounds []
  | cons {i n : Nat} {ps : List (Nat × Nat)} :
      TableAtLeast (conditions_of_element i) n → AllBounds ps → AllBounds ((i,n)::ps)

theorem extract_all {ps} (p : AllBounds ps) :
    ∀ k ∈ ps, SourceBound (conditions_of_element k.1) k.2 := by
  induction p with
  | nil => simp
  | cons present _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl|ht
    · exact present
    · exact ih _ ht

theorem take_bounds (b : Twelve) : Projected := by
  apply extract_all
  unfold selected
"""
    for k in nums:
        body += f"  refine .cons {loc[k][1]} ?_\n"
    body += "  exact .nil\nend Cited\n#print axioms Cited.take_bounds\n"
    return body.encode()


if __name__ == "__main__":
    b = render(Path(sys.argv[1]), Path(sys.argv[2]))
    print("bytes", len(b), "sha", hashlib.sha256(b).hexdigest())
    with Path(sys.argv[3]).open("xb") as f:
        f.write(b)
