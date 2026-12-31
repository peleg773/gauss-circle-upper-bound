# Source of the closed-disk reduction

The Lean files in this directory are adapted from [Marcin Bartosiak's
gauss-circle-23-74, revision 362d18f](https://github.com/mrbartosiak/gauss-circle-23-74/tree/362d18f154d5cbb533e23449d2deda9ad4700e80/Proof).
The relative paths here correspond to the paths under `Proof/` there.
Files under `CommonPrime/` originate in the same author's
[common-prime-lean, revision a54ac71](https://github.com/mrbartosiak/common-prime-lean/tree/a54ac714426bd1a42fc77acc849879686b3df725/CommonPrime).
These files are distributed under the [Apache License, Version 2.0](LICENSE).

## Changes for this project

- Changed module paths and local elaboration budgets for this Lean 4.35 project.
- Kept the arithmetic of representations by two squares, Abel summation, geometric sums and Fejér estimates. Removed unrelated analytic and probabilistic material and adjusted the imports.
- Retained the phases, blocks and prefix norms from `DiskModel` and `DiskReturn`. Removed the separate 23/74 application and its hypotheses.
- Strengthened `FourierRecovery` and its proof in `FourierContract` to cover every real squared radius at least one. The original proof already chose threshold one and did not use its nonintegrality hypothesis. Made the helpers in `FejerRecovery` public to match their use in exposed definitions.

The argument used here ends at `ShortShift.Revision04.FejerRecovery.fourier_recovery`, which takes only the nonnegativity of the exponent. [Prefix.lean](../Prefix.lean) and [Reciprocal.lean](../Reciprocal.lean) connect this result to equation (1) of the draft. No estimate for the reciprocal sums themselves is inferred from the upstream 23/74 theorem.
