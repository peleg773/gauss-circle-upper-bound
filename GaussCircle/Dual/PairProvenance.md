# Pair count in §7.2

The files marked with attribution headers adapt material from
[Marcin Bartosiak’s gauss-circle-23-74, revision 362d18f](https://github.com/mrbartosiak/gauss-circle-23-74/tree/362d18f154d5cbb533e23449d2deda9ad4700e80/Proof)
under the [Apache License, Version 2.0](../Recovery/LICENSE). All
adaptations use local namespaces, imports and definitions.

| New module | Upstream modules under `Proof/` | Changes |
| --- | --- | --- |
| PairDivisor | CommonPrime/FactorBound, RowContinuationDivisor | Combined the factor and divisor bounds independently of the other upstream counting modules. |
| PairShift | R04CGZZSeventhPower, R04CGZZShiftRemainder | Kept the real-variable estimates for signed shifts separate from the site and scale estimates. |
| PairGeometry | R04CGZZFrequencyDisplacement, R04CGZZNonlinearShift, R04CGZZFourthSquare | Used positive normalized ordinates for every degree, the rectangle identity and explicit constants. |
| PairCounting | R04CGZZDivisorFiber, R04CGZZIntegerBoxes, R04CGZZZeroPopulation, R04CGZZZeroCount | Converted the local subtype count into a filtered product. Counted arbitrary fibers and bounded each product by twice the rectangle area. |
| PairZero | R04CGZZZeroLocalization, R04CGZZZeroMargins, R04CGZZOriginalZeroCount | Used the local scale inequalities, proved a uniform bound including bounded T and handled both axes. |
| PairDyads | R04CGZZDisplacementDyads, R04CGZZOriginalDyadCover | Covered absolute displacements, including both orientations. Derived the positive lower cutoff from the literal fourth and fifth coefficients. |
| PairEliminate | DiskModel, R04CGZZPairDifferences, R04CGZZNineHalves, R04CGZZFifthRootRatio, R04CGZZEliminatedPhase | Related the fractional powers to the local Taylor coefficients and retained the quadratic error term. |
| PairInversion | R04CGZZNinthRoot, R04CGZZEliminationPrice, R04CGZZPredictedShift, R04CGZZInverseWindow | Used the first denominator and the inverse harmonic windows at the local scales. |
| PairCurvature | R04CGZZHarmonicDerivatives | Separated the positive curvature magnitude from the signed derivative and used the local phase. |
| PairFourier | R04CGZZWindowMajorant, R04CGZZFejerColumns, R04CGZZFejerPrice, R04CGZZFourierDyads | Used the existing integer interval count and Fejér kernel modules, with frequencies indexed from zero. Added a separate term for the direct short-band estimate. |

PairBound follows the dyadic organization of R04CGZZOriginalPairSteps.
PairOccupied proves the large-cutoff condition using a uniform lower bound on U b.
PairWinding, PairWindow, PairRectangle, PairCover, PairColumns and PairBands
follow [C, §4] and the approach of the corresponding R04CGZZOriginal modules.
The proofs use the local shifted band, a direct bound for the root error
from the fifth coefficient ratio, explicit constants and a cover by images
of finite sets including both orientations. HighTransfer applies the
[proved transformation](HighTransform.lean) and assumes the
reciprocal eighth-root estimate of Robert–Sargos. For the analytic proofs
used in the transformation see [Poisson sources](Poisson/PROVENANCE.md). The first spacing count,
the reduction of the second count, the double large sieve and the interval
separation are proved locally. No upstream analytical
hypotheses are imported.
