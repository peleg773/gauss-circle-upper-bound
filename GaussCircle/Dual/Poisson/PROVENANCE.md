# Sources for sharp Poisson summation

Copyright 2026 AnalyticNumberTheory-Lean contributors.
The files below adapt [AnalyticNumberTheory-Lean at revision
1214d41ac4ee3e0ced56fb954b05676671274d24](https://github.com/lixiang90/AnalyticNumberTheory-Lean/tree/1214d41ac4ee3e0ced56fb954b05676671274d24/AnalyticNumberTheory)
under the [Apache License, Version 2.0](../../Recovery/LICENSE).
The upstream [license and copyright notice](https://github.com/lixiang90/AnalyticNumberTheory-Lean/blob/1214d41ac4ee3e0ced56fb954b05676671274d24/LICENSE)
apply to these extracts.

The Poisson modules use the local `GaussCircle.Dual.Poisson` namespace and targeted
imports for Lean and Mathlib 4.35.0. The upstream project uses 4.36.0.
Source paths in the table are relative to the upstream `AnalyticNumberTheory/` directory.

| Local file | Upstream sources | Changes |
| --- | --- | --- |
| [Compact.lean](Compact.lean) | `AnalyticTools/Summation/EndpointFourier.lean`, `AnalyticTools/Summation/Poisson.lean` | Kept absolute summability for matching endpoints and compactly supported C¹ summation. Used `Set.uIcc` for the Fourier derivative lemma in Mathlib 4.35 and specialized the lattice shift to zero. |
| [Smoothed.lean](Smoothed.lean) | `ExponentialSums/VanDerCorput.lean`, lines 2104–3605 | Extracted the quintic cutoff, the bounds on omitted frequencies and the smoothed B-process estimate. Reworked the derivative and continuity proofs to use the factor order in `GaussCircle.e`. |
| [Sharp.lean](Sharp.lean) | `ExponentialSums/DirichletKernelIntegrals.lean`, `ExponentialSums/SharpPoissonSummation.lean` | Proved the kernel estimate by telescoping and applying `GaussCircle.VanDerCorput.e_chord`. This removes the dependency on `LinearAndWeyl`. Kept the kernel lemmas private and preserved the sharp bound and both summation intervals. |

[Reciprocal.lean](Reciprocal.lean) adapts the stationary phase proof in
`ExponentialSums/ReciprocalStationaryPhase.lean` and the main term and
normalization from `ExponentialSums/ReciprocalTransform.lean`.
[Outside.lean](Outside.lean) and [ReciprocalMode.lean](ReciprocalMode.lean)
adapt the latter file to intervals with endpoint ratio up to three and
separate the near and far endpoint costs. [Translated.lean](Translated.lean)
adapts `ExponentialSums/ReciprocalBProcess.lean` to translated coordinates
and reindexes the sum. [Shifted.lean](Shifted.lean) combines these local
results for the shifted reciprocal phase.

[IntegralTests.lean](IntegralTests.lean) adapts the first and second derivative
tests for oscillatory integrals from `ExponentialSums/VanDerCorput.lean`,
lines 1047–1450. [Fresnel.lean](Fresnel.lean) adapts
`AnalyticTools/FresnelIntegrals.lean` and
`AnalyticTools/Summation/WeightedIntegrals.lean`. It specializes partial
summation to a constant bound and proves the negative-phase estimate
using the local character and the phase factor at −1/8. The uniform
negative-phase estimate includes saddles at either endpoint.

[HighCorrection.lean](../HighCorrection.lean) in the namespace
`GaussCircle.Dual.Pair.High` adapts the integration by parts argument from
`ExponentialSums/ReciprocalStationaryPhase.lean` to a negative quadratic
phase and a general correction with bounded derivative. It now accepts
any continuous weight satisfying the correction identity. The original
specialization for the ninth-root phase is retained.

## Using the result

```lean
import GaussCircle.Dual.Poisson.Sharp

#check GaussCircle.Dual.Poisson.vanDerCorput_poisson_sharp
```

The sum runs over integers in `(a, b]` and the dual integrals run from
`a` to `b`. The hypotheses require continuity on `[a, b + 3/4]` and control
of both derivatives on `[a + 1/4, b + 3/4]`. The frequency range is
`[⌊α⌋ - 1, ⌈β⌉ + 1]`, with error at most `64 * (1 + Real.log (2 + (β - α)))`.
