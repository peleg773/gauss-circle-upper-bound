# Sources for the dual sums

The files in this directory with attribution headers adapt material from
[Marcin Bartosiak's gauss-circle-23-74, revision 362d18f](https://github.com/mrbartosiak/gauss-circle-23-74/tree/362d18f154d5cbb533e23449d2deda9ad4700e80/Proof)
under the [Apache License, Version 2.0](../Recovery/LICENSE).

| File | Source modules under `Proof/` | Changes |
| --- | --- | --- |
| Averaging | R04CGZZMeanShift, R04CGZZMeanAbel, R04CGZZMeanPolynomial | Isolated shift errors, summation by parts and positive shift indexing |
| Root | R04CGZZTaylorRoot, R04CGZZMeanIncrements | Isolated the sixth-order square-root expansion and the chord bound |
| Taylor | R04CGZZMeanTaylor, R04CGZZMeanIncrements | Treated degrees three and six together with a variable upper bound on the scaled remainder |
| Rows | R04CGZZMeanPolynomial, R04CGZZMeanPrefixReturn | Changed the polynomial representation and proved the estimate for either degree on arbitrary clipped rows of a rectangle |

All four files use local module paths and namespaces. The estimates apply after the dual transformation. They do not assume that the upstream project's analytic hypotheses hold.
