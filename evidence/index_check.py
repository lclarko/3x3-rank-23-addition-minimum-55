"""Cross-check the claim index and Appendix H addresses against bundled sources."""
from pathlib import Path
from hashlib import sha256
import csv
import json
import re
import sys

if not (__debug__ and sys.flags.isolated and sys.flags.no_site and sys.flags.dont_write_bytecode):
    raise SystemExit("Run with -B -IS and assertions enabled.")
HERE = Path(__file__).resolve().parent
FORMAL = HERE / "proof55" / "formal"


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("repeated JSON key")
    return obj


def check_index():
    doc = json.loads((HERE / "evidence.json").read_bytes(), object_pairs_hook=unique)
    claims, checks = doc["claims"], doc["checks"]
    assert len(claims) == 25
    assert doc["proof_inventory_sha256"] == sha256((HERE / "proof55/CHECKS.sha256").read_bytes()).hexdigest()
    for task in checks.values():
        assert set(task["requires"]) <= checks.keys()
    article = "\n".join(p.read_text() for p in sorted((HERE.parent / "reading").glob("*.tex")))
    pins = {}
    for key, claim in claims.items():
        assert article.count(r"\label{" + key + "}") == 1, key
        assert 1 <= claim["page_start"] <= 52
        assert set(claim["checks"]) <= checks.keys()
        assert set(claim["depends_on"]) <= claims.keys()
        assert claim["evidence_sha256"]
        for name, expected in claim["evidence_sha256"].items():
            path = HERE / name
            assert path.resolve() == path and path.is_relative_to(HERE)
            assert pins.setdefault(name, expected) == expected
    for name, expected in pins.items():
        assert sha256((HERE / name).read_bytes()).hexdigest() == expected, name
    print(f"Checked {len(claims)} article labels and {len(pins)} distinct evidence files.")


def read_tsv(path):
    with path.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    keyed = {int(row["index"]): row for row in rows}
    assert len(rows) == len(keyed) == 167
    return keyed


def check_locators():
    loc = read_tsv(HERE / "source-locators.tsv")
    ref = read_tsv(FORMAL / "bounds/cited167.tsv")
    assert loc.keys() == ref.keys()
    a = FORMAL / "authority"
    theorem = (a / "FullTable_03_Theorems.lean").read_text().splitlines()
    wang = (a / "FullTable_02_Wang.lean").read_text().splitlines()
    headers = (HERE.parent / "reading/bounds-layout.tex").read_text()
    pages = re.findall(r"^\\boundpage\{(\d+)\}\{\d+\}\{\d+\}\{(\d+)\}", headers, re.M)
    assert pages == [("0", "164"), ("165", "329"), ("330", "495")]
    half = {"TableExactly": "right (lower half of TableExactly)", "TableAtLeast": "left (TableAtLeast)"}
    for i, r in loc.items():
        original = ref[i]
        assert r["theorem"] == original["result"]
        assert r["take"] == half[original["component"]]
        assert r["lower"] == original["lower_bound"]
        assert r["dimension"] == original["dimension"]
        assert r["basis_masks"] == original["condition_basis_masks"]
        assert int(r["pdf_page"]) == next(p for p, (lo, hi) in enumerate(pages, 49) if int(lo) <= i <= int(hi))
        t, w = "FullTable_03_Theorems_line", "FullTable_02_Wang_line"
        assert (r[t], r[w]) == (original[t], original[w])
        start, position, masks = map(int, (r["theorem_start_line"], r[t], r[w]))
        assert 0 < start < position <= len(theorem) and 0 < masks <= len(wang)
        assert theorem[start-1] == "theorem " + r["theorem"].removeprefix("FullTable.") + " :"
        assert position - start == int(r["conjunct_1_based"])
        body = original["component"] + f" (conditions_of_element {i}) " + r["lower"]
        assert re.search(re.escape(body) + r"\b", theorem[position-1]), i
        line = wang[masks-1]
        assert line.rstrip().endswith("-- " + str(i))
        basis = [int(v, 16) for v in re.findall(r"0x[0-9a-fA-F]+", line)]
        assert basis == list(map(int, r["basis_masks"].split(","))) and len(basis) == int(r["dimension"])
    print("All 167 locators match the supplied statements, bases and selected lower components.")


if __name__ == "__main__":
    check_index()
    check_locators()
