# Rights and attribution

## Original material

Lane Clark, 2026. No public reuse licence is granted here for the article PDF, its LaTeX source, or the author's original contributions to the companion software, explanations, tables, certificates and proof files. This reservation applies only to rights the author holds. It does not restrict the use of mathematical facts, rights available under applicable law or permissions already granted by others.

## Third-party sources

The Apache License, Version 2.0, applies to the upstream materials identified below. The included licence texts and the terms of the original releases remain in force. The reservation above does not supersede them.

* **Tejasvi Singh Tomar**, [Optimal weight of 3×3 matrix multiplication with 23 products](https://doi.org/10.5281/zenodo.24858171), v1.0. The six files in [evidence/proof/AddLB](evidence/proof/AddLB/) are unmodified Lean source. The release assigns Apache 2.0 to code. See the included [licence](evidence/proof/AddLB/LICENSE). In `evidence/proof/Mission53`, `Model.lean`, `Partial.lean`, `Dead.lean` and `ListResult.lean` use or adapt the integer, transposition and summation arguments for the present signed model, deletion of inactive terms and new list bounds. The original source portions retain their terms. The release's separate documentation and data archives are not included.
* **Isaac Rudich and Louis-Martin Rousseau**, [Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers (Lean Proof)](https://doi.org/10.5281/zenodo.23047901). See their [licence](evidence/bounds/LICENSE). The condition bases, statement types and bounds come from that release. The files `evidence/bounds/lean/Emitter.lean`, `Cells.lean` and `Conjuncts.lean` specialize or transcribe source material for Boolean matrices. The changes are documented in the files. The extraction scripts in `evidence/bounds/` implement that transcription. The table in `evidence/proof/Mission53/Original.lean` reorganizes the mathematical data and adds active capacities. The citation index and the paper's restricted-product tables identify the same source. The archive containing their proofs must be obtained separately.

Neither the external authors nor the maintainers of the tools used to check the results are represented as endorsing this work. The [source notes](evidence/SOURCES.md) identify the inputs and transformations.

## Author identification

The title block uses the [ORCID iD icon](https://github.com/ORCID/orcid-angular/blob/main/src/assets/vectors/orcid.logo.icon.svg), Git blob `8aec5959e5a713db6aef4c4ed7a74783cc7a56a0`. Its vector paths and colours are embedded in the standalone TeX source.
