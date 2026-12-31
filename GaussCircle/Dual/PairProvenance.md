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

The final reduction in PairBound follows the dyadic organization of
R04CGZZOriginalPairSteps. The proof of the large-cutoff condition uses
the uniform lower bound on U b in PairOccupied. The only residual
hypothesis is the estimate on occupied nonzero dyads in NonzeroDyads.
No upstream analytical hypotheses are imported.
