# The minimum is 55 additions

*Rank-23 multiplication of 3 × 3 integer matrices in the ordinary basis*

[Lane Clark](https://orcid.org/0009-0007-3752-2848) · [research@clustroid.ca](mailto:research@clustroid.ca)

Preprint · v1 · 29 December 2026 · [DOI 10.5281/zenodo.25727730](https://doi.org/10.5281/zenodo.25727730)

[Read the paper](reading/manuscript.pdf) · [LaTeX source](reading/manuscript.tex) · [Verification guide](evidence/README.md) · [Reproduce the calculations](evidence/REPRODUCE.md) · [BibTeX](reading/CITATION.bib)

**Can a 23-product algorithm save one more addition?** For arbitrary 3 × 3 integer matrices, the minimum is **55 additions or subtractions** in the model of [Theorem 2.1](reading/manuscript.pdf#page=3). The two inputs are prepared separately. The decoder starts from the products alone. The count includes intermediate sums, doubling and basis conversions. Signs, copies and reuse are free.

## Try the short check

From the extracted folder or repository root, run the following with standard CPython 3.15.1 on a POSIX host. It uses the standard library and runs offline.

~~~sh
python3.15 -B -IS evidence/quick.py
~~~

The check evaluates the known **14 + 13 + 28** program on all 729 integer coefficients, reads the tables used to typeset the paper, checks the cited numerical reduction and tests all **24,576** relative placements of the supplied short rows. It prints what passed and what remains to be checked.

## Where 54 fails

Reading a live 23-product decoder backwards saves 14 gates. That leaves only **40** for the three binary lists if the signed program costs at most 54. Each list needs at least 13, so two must cost exactly 13 and the third can cost at most 14.

Two lists costing 13 really can occur together. [The example on page 17](reading/manuscript.pdf#page=17) shows what goes wrong. Each of the 14 compatible placements requires **16 distinct forms** beyond the nine inputs on the third list. A gate can produce only one. A separate duplication argument handles products that disappear modulo two.

| Question | Start here | What to check |
|---|---|---|
| How does 55 work? | [Appendix G, p. 43](reading/manuscript.pdf#page=43) | [Integer program](evidence/proof55/certificates/integer.json) and [direct evaluation](evidence/upper.py) |
| Where do all possible short lists come from? | [§4.2, p. 11](reading/manuscript.pdf#page=11) | [Enumeration and cross-checks](evidence/REPRODUCE.md#finite-enumeration) for inclusion (S) |
| Can two short lists be paired? | [§7, pp. 17–19](reading/manuscript.pdf#page=17) | [Two rounds](evidence/proof55/src/force.py) and a [second matching algorithm](evidence/proof55/src/match.py) for (M) |
| What does Lean prove? | [§8, pp. 20–21](reading/manuscript.pdf#page=20) | [Theorem statements](evidence/proof55/formal/Cited55.lean) and [kernel replay](evidence/REPRODUCE.md#lean) |
| Which published inequalities enter? | [Appendix H, p. 46](reading/manuscript.pdf#page=46) | [167 source addresses](evidence/source-locators.tsv) and [source notes](evidence/SOURCES.md) |

The short check starts with 32 rows. Establishing that **every** short list reaches those rows is the main computational task. Lean verifies the upper program and the deduction of the minimum from the cited inequalities and the two coverage statements. The paper supplies the geometric arguments and finite calculations for those statements. The cited source proofs remain external.

## Reproduction and citation

[Reader checks](https://github.com/lclarko/3x3-rank-23-addition-minimum-55/actions/workflows/verify.yml) · [Lean kernel replay](https://github.com/lclarko/3x3-rank-23-addition-minimum-55/actions/workflows/lean.yml) · [Finite enumeration](https://github.com/lclarko/3x3-rank-23-addition-minimum-55/actions/workflows/exhaustive.yml)

These workflows have separate scopes. Open a run to see its revision, logs and result. The [same commands](evidence/REPRODUCE.md) work locally without GitHub. The [claim index](evidence/evidence.json) connects each step to its source files and checks.

The paper and companion share [one citation](CITATION.cff). The paper discusses [Shetty’s preprint on the same minimum](https://doi.org/10.5281/zenodo.25702057) and the known upper programs by [Karunaratne and Idamekorala](https://arxiv.org/abs/2607.28676v1) and [Sidebottom](https://arxiv.org/abs/2610.27451v1). The author’s [earlier lower bound](https://doi.org/10.5281/zenodo.25701317) is a separate work.

[Checksums](SHA256SUMS) · [Rights and attribution](RIGHTS.md) · [MIT licence for the author’s verification software](evidence/LICENSE)
