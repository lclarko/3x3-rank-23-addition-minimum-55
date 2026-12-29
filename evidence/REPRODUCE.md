# Reproducing the computations

[Reading guide](README.md) · [Verification and scope in the paper](../reading/manuscript.pdf#page=20) · [Source identities](SOURCES.md)

## Choose a check

Start at the **repository root** with a POSIX shell. The reference interpreter is standard CPython 3.15.1, GIL enabled, JIT off. The Python code uses only the standard library. Set `PY` to the absolute path of the interpreter. Use unoptimized Python throughout. The mathematical checks rely on assertions.

~~~sh
export PY="$(command -v python3.15)"
export PYTHON_JIT=0
"$PY" -B -IS -VV
"$PY" -B -IS evidence/quick.py
~~~

The short run checks the listed file digests, circuits, printed data, numerical reductions, source addresses, 32 short witnesses and all matching placements. A separate trusted copy of the archive digest is needed to authenticate a download. The inventory detects changes relative to the supplied manifest.

The following three commands use the same [shell script](reproduce.sh) as GitHub Actions. Each starts with the short check. The script requires a new work directory outside the release tree, with an existing writable parent. Keep the completed directory and its logs. The paths below are examples.

| Mode | Additional requirement | Additional checks |
|---|---|---|
| [Reader](#reader) | None | Alternate matcher, rectangle and finite wire controls |
| [Lean](#lean) | Lean 4.36.0 | Two builds and kernel replays, axiom reports and negative controls |
| [Finite enumeration](#finite-enumeration) | C++20 compiler | Primary traversal, three comparisons, recount and receipts |

These routes run offline with the prerequisites installed. No external multiplication catalogue, solver, Mathlib checkout or prior computation is needed. The optional comparison with the original published ZIP is separate.

## Reader

~~~sh
sh evidence/reproduce.sh reader ../minimum55-reader
~~~

Expect **14 + 13 + 28** for the printed program and **13 + 14 + 28** for the comparison. Both give the 729 integer coefficients. The numerical check uses 167 cited lower statements, checks 327 reductions from earlier rows and treats 321 and 495 separately. For 321 there are 89 cuts, 99 lists, 83 block exclusions and 16 scalar exclusions.

Starting with the supplied short rows, the two rounds reduce 24,576 placements to fourteen responses. The counts of possible triples after rounds one and two are 1,843 and 322. The alternative matcher reaches 64 complete pairings, rejects 50 on the output equations and finds the same fourteen. It compares all placement counts, the triples, the signed witness and the literal Lean rows. Rectangle and wire controls test the arguments in §3 and Appendix A on finite inputs.

To run individual checks, start again at the root and use the commands below **in `evidence/`**. The proof driver checks its entire source inventory even in the short modes. Keep other files, caches and symbolic links out of `proof55/` and `entry/`.

**Work paths for individual commands.** The individual drivers allow work directories inside the release root. When run from `evidence/`, the `../verify-*` paths in §8.2, this guide and `evidence.json` create directories alongside `reading/` and `evidence/`. To keep outputs outside the release, use `../../verify-*` throughout, including in `--finite` arguments, the recount and checksum commands. Leave `../reading` unchanged.

~~~sh
cd evidence
"$PY" -B -IS upper.py ../reading
"$PY" -B -IS printed.py ../reading
"$PY" -B -IS restricted.py
"$PY" -B -IS index_check.py
"$PY" -B -IS proof55/replay.py force
"$PY" -B -IS proof55/replay.py quick
"$PY" -B -IS proof55/replay.py pairs ../verify-pairs
"$PY" -B -IS rectangle/check.py proof55
"$PY" -B -IS rectangle/controls.py proof55
"$PY" -B -IS entry/face_examples.py proof55
"$PY" -B -IS entry/verify.py ../verify-wire-finite
~~~

## Lean

Start again at the repository root. Use the [Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Set `LEAN_BIN` to the directory containing `lean` and `leanchecker`.

~~~sh
export LEAN_BIN=/absolute/path/to/lean-4.36.0/bin
sh evidence/reproduce.sh lean ../minimum55-lean
~~~

The wire development builds nine modules and checks twelve declarations. The main development builds 106 imported modules, nine citation modules and four local modules. It checks twelve axiom reports and requires the incorrect address and output controls to fail for the specified reason. Both builds use `leanchecker --fresh`. For the individual commands in `evidence/` use the following.

~~~sh
"$PY" -B -IS entry/verify.py ../verify-wire --lean-bin "$LEAN_BIN"
"$PY" -B -IS proof55/replay.py formal ../verify-lean --lean-bin "$LEAN_BIN"
~~~

The upper program is unconditional. `Price55.by_citation` takes `Cited.Projected`, `SingleCoverage` and `MatchingCoverage`. `Price55.via_twelve` starts from the twelve transcribed theorem statements and the same two inclusions. The kernel checks the transfer. The geometric reductions and finite computations establish the inclusions outside Lean. A successful build does not reprove the external restricted-product theorems.

## Finite enumeration

From the repository root, set `CXX` to the absolute compiler executable, without extra flags. Use a C++20 compiler with assertions enabled. The reference environment used Apple Clang 21 on Apple silicon with the matching SDK.

~~~sh
export CXX="$(command -v c++)"
sh evidence/reproduce.sh finite ../minimum55-finite
~~~

The individual commands below run in `evidence/`. Execute them in order. The primary path named after `--finite` must be the completed directory of this same release. Never combine incomplete runs.

~~~sh
"$PY" -B -IS proof55/replay.py roots ../verify-roots
"$PY" -B -IS proof55/replay.py finite ../verify-main
"$PY" -B -IS proof55/replay.py coverage ../verify-cover --finite ../verify-main
"$PY" -B -IS proof55/replay.py opposite ../verify-other --finite ../verify-main
"$PY" -B -IS proof55/replay.py bits ../verify-bits --finite ../verify-main
"$PY" -B -IS proof55/replay.py recheck ../verify-main
"$PY" -B -IS recount.py ../verify-main/out
cmp expected-single.sha256 ../verify-bits/single.sha256
(cd ../verify-bits/every-single && shasum -a 256 -c ../single.sha256)
~~~

| Stage | Expected record | What is compared |
|---|---|---|
| R · roots | 14 files | Square census, 58 charts, 1,865,292 bases, 87,222 seeds and the deletion check |
| F · finite | 108 successful jobs, 171 files, `finite.complete.json` | Generates questions before comparison, restores marked lists, prices them, reconstructs the short rows and runs the matching checks |
| D · coverage | 39 files | Alternative domains, all ordered splits, helper searches and an omission control. The raw axis stream retains the 21,112 joins with an additional repetition in Appendix E. |
| O · opposite | 33 files | Grouped solution sets and selector masks for each of 280,552 questions, including empty answers |
| B · bits | 34 files plus 22 unscreened streams | Reconstructs bits from the other side and exhausts 16,208,622 additional one-double second problems |
| recheck | 171 data files and the primary receipt | Job order, statuses, logs, outputs and source identity |
| recount | Eight split totals | Direct counts using the raw primary grouped answers |

The primary run derives the short roster from the numerical table. The printed long rows are supplied for the final inclusion test and Lean literals. O and B use earlier outputs. A shared omission upstream can escape these two comparisons. Appendix F explains the separate domain checks.

### Resources and incomplete runs

On the reference Mac, a prior traversal with the same enumeration sources took roughly 19 minutes for the primary run and 30 more for the three comparisons. The main Lean build and replay used roughly 6 GiB peak child memory. These are planning figures from earlier runs. Allow several GiB of working space, plus installed toolchains. Performance varies by machine.

The driver runs one child at a time. It allows at most 600 CPU seconds per child, ten extra seconds of wall time and 100 MiB per output file. See [jobs.py](proof55/src/jobs.py) and the per-step budgets in [plan.py](proof55/src/plan.py). A timeout, missing record, digest mismatch or unexpected exit leaves that check unresolved. Keep the failed run for diagnosis. Restart in a new directory.

## Original source comparison

Optionally obtain the original [Rudich–Rousseau release](https://doi.org/10.5281/zenodo.23047901). The expected file is `lb22_zenodo.zip`, SHA-256 `1ddce8accb9c6fe7d9d8246c48dcb9d955a2e22de4317c231352a42314e37fb0`. From `evidence/` use its absolute path.

~~~sh
export RR_ARCHIVE=/absolute/path/to/lb22_zenodo.zip
"$PY" -B -IS proof55/replay.py authority ../verify-bounds --archive "$RR_ARCHIVE"
~~~

This compares source excerpts and regenerates the emitter and theorem types. It checks correspondence with the citation. The cited proofs remain external.

## GitHub Actions

[Reader checks](../.github/workflows/verify.yml) run on pull requests, pushes to `main`, version tags and manual dispatch. [Lean](../.github/workflows/lean.yml) and [finite enumeration](../.github/workflows/exhaustive.yml) run on manual dispatch or tags matching `v*`. The hosted setup fetches the pinned tools. For an offline run install the tools beforehand. The revision and scope are printed separately for each workflow. Check all three results on the same revision when comparing them.
