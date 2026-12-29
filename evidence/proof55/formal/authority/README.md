# Lower Bound of 22 for 3x3 Matrix Multiplication over the Integers

A Lean 4 / Mathlib proof.
The claim is `FullTable.recursive_algorithm_multiplications_at_least_22 : RecursiveAlgorithmMultiplicationsAtLeast 22` in `FullTable_04_Theorems.lean`, whose docstring reads: "No program that works on blocks multiplies 3x3 matrices with fewer than 22 multiplications."

## Layout

- The files at the top level are the audit surface: the definitions (`FullTable_0*_Defs.lean`, `FullTable_02_Wang.lean`) and the claims (`FullTable_0*_Theorems.lean`, `FullTable_Glue_*_Theorems.lean`).
- `FullTable_03_Theorems.lean` states the table of bounds; `FullTable_04_Theorems.lean` states the claim above.
- Every claim is proven by a bare reference into `aux/`, which holds the proofs.
- Every claim is followed by a `#print axioms` line.

## Building

- Requirements: `elan` (the toolchain in `lean-toolchain`, Lean v4.30.0, is installed automatically) and Mathlib v4.30.0, which Lake fetches.
- `lake exe cache get` downloads Mathlib's prebuilt files; then `lake build`.
- The project has about 3,500 modules and about 11 hours of single-core compile in total; on a 12-core, 32 GB machine, building at most three modules at a time, it took about 3.7 hours.
- The largest modules need about 10 GB of memory each.

## Checking the axioms

After the build, `lake env lean FullTable_04_Theorems.lean` prints the axioms the claim depends on.
The expected output is `[propext, Classical.choice, Quot.sound]`.
The same holds for the `#print axioms` lines of the other Theorems files.

## License

Copyright 2026 Isaac Rudich.
Licensed under the Apache License, Version 2.0; the full text is in `LICENSE`.
