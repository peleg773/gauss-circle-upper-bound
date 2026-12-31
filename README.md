# An upper bound for the Gauss circle error

[Read the 32-page proof draft](gauss-circle-upper-bound.pdf) · 31 December 2026

**Authorship.** The proposed proof was developed solely by GPT-6.3 Astra with minimal human input.

**Status — proposed bound, open for review.** The manuscript uses recent preprints as analytic inputs. The full argument has not been independently verified or proved in Lean.

For real squared radius $T$, let

```math
E(T) = \left\lvert \lbrace (a,b) \in \mathbb{Z}^2 \mid a^2+b^2 \le T \rbrace \right\rvert - \pi T.
```

The proposed Theorem 1 asserts that for every $\varepsilon>0$ there exists $C_\varepsilon>0$ such that

```math
|E(r^2)| \le C_\varepsilon r^{13/21+\varepsilon} \qquad (r \ge 2).
```

The equivalent exponent in $T$ is $13/42+\varepsilon$. The boundary is included. The exponent comes from the meeting of the two-interval sieve and the twelfth-moment estimate at $p=9/14$ and $m=1/2$. The higher range also uses a local tenth moment.

## Lean 4 verification

[Reciprocal.lean](GaussCircle/Reciprocal.lean) proves the §1 reduction unconditionally. The proposed radius bound **remains conditional**. [Sources.lean](GaussCircle/Sources.lean) lists the inputs in the order used in §7.

```lean
theorem reciprocal_reduction : ReciprocalReduction
theorem radius_of_sources
    (hb : Dual.ExponentPair (1/100) (14/15))
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.ProjectedLevels)
    (rs : Dual.Pair.RobertSargos)
    (ty : Dual.ExponentPair (18/199) (593/796))
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) : RadiusBound
```

All eleven arguments are open proof obligations. [Branches.lean](GaussCircle/Branches.lean) combines their consequences on the actual harmonic prefixes in the disk reduction. The [table of inputs](#what-is-open) gives their mathematical meaning. The shortest current route, [`radius_of_adjusted`](GaussCircle/Adjusted.lean), has **eight open inputs**. It proves the same implication with three changes to the argument, described below. The projection estimate in this version is needed at a different shift length.

```lean
theorem radius_of_adjusted
    (wa : Dual.Wang.Proposition21)
    (levels : Dual.Longer.ProjectedLevels)
    (gm : Cubic.Moment)
    (std : Standard.Estimate)
    (arcs : Sampling.PointArcs)
    (d12 : Sampling.MomentEstimate .twelve)
    (d8 : Sampling.MomentEstimate .eight)
    (d10 : Sampling.MomentEstimate .ten) : RadiusBound
```

The intermediate results show which changes remove which hypotheses.

* `radius_of_extended_cubic` uses ten inputs. It extends Lemma 8 to cover the blocks where the draft uses Trudgian–Yang.
* `radius_of_sieves` uses **nine** inputs. It also applies Wang's estimate at a different length to cover the blocks where the draft uses Heath-Brown. The remaining hypotheses are `wa`, `levels`, `rs`, `gm`, `std`, `arcs`, `d12`, `d8` and `d10`.
* `radius_of_adjusted` increases the shift length in the two middle sieves. The [arithmetic pair count](GaussCircle/Dual/LongCount.lean) at that length is unconditional, so this variant also avoids Robert–Sargos.

[Unweighted.lean](GaussCircle/Unweighted.lean) gives an equivalent version of the last three inputs at the physical scale $W$. In `radius_of_unweighted` each requires only the sum with all coefficients equal to one. [Fixed.lean](GaussCircle/Fixed.lean) then replaces the family of cubic moments by [one unweighted estimate](#a-single-cubic-moment-in-73) using the slack in Lemma 8. The resulting theorem `radius_of_fixed` has eight open inputs.

**The third transformation in Lemma 7 is proved.** [Charts.lean](GaussCircle/Charts.lean) establishes the following two results.

```lean
theorem Sampling.third_transform : Sampling.ThirdTransform

theorem Sampling.lemma7_of_plane_and_envelope
    (direction : ∃ C : ℝ, 0 < C ∧ Arc.Horizontal.Plane.Estimate C)
    (patches : Sampling.EnvelopeInputs) : Sampling.MomentEstimate .ten
```

The first theorem bounds the original maximal norm by the transformation error and one regular patch. It includes every interval cut and all sixteen derivative masks. The second uses two [open analytic estimates](#what-is-open) to finish Lemma 7. The original [patch formulation](GaussCircle/Patches.lean) took the third transformation as an additional argument. The proof now supplies it.

* `radius_of_source_charts` keeps the first ten inputs of `radius_of_sources` and replaces `d10` by `direction` and `patches`. It uses the draft's shift lengths and exponent pairs.
* `radius_of_charts` takes **nine open inputs**. It starts with the fixed cubic version, uses the [localized estimates](GaussCircle/Localized.lean) behind Wang's bound and replaces `d10` by the same two arguments.

[Transformed.lean](GaussCircle/Transformed.lean) reduces the original prefixes to the dual sums at large $K$. [Static.lean](GaussCircle/Static.lean) removes their stationary weights by [a variation on the draft's expansion](#removing-the-stationary-weights-in-lemma-7). [Charts.lean](GaussCircle/Charts.lean) proves the resulting comparison with a regular patch. The [unweighted equivalence](GaussCircle/UnweightedPatch.lean) restores the masks.

The reduction starts with the Cartesian lattice count, derives the divisor formula for each circle and splits the resulting hyperbola into the four sawtooth sums. Dyadic Fejér majorants and partial summation give a uniform estimate for all real squared radii $T \ge 4$, including integers. [Prefix.lean](GaussCircle/Prefix.lean) proves that these sums use exactly the phases, integer sites and prefix normalization of (1). The [recovery code](GaussCircle/Recovery/PROVENANCE.md) is adapted from Marcin Bartosiak's Apache-2.0 Lean development.

[Disk.lean](GaussCircle/Disk.lean) defines the closed disk, proves its finiteness, proves the equivalence of the two radius normalizations and encodes the four reciprocal phases and all interval cuts in (1). [Parameters.lean](GaussCircle/Parameters.lean), [Bounds.lean](GaussCircle/Bounds.lean) and [Coverage.lean](GaussCircle/Coverage.lean) check the exponents and the case split in §7 over the reals, including the endpoints. For the rational term in Lemma 8 the code uses a direct uniform upper bound of 1/1000.

[Classical.lean](GaussCircle/Classical.lean) gives an unconditional check of the full chain at a weaker exponent. For every $\varepsilon>0$, Lean proves

```math
|E(r^2)| \le C_\varepsilon r^{2/3+\varepsilon} \qquad (r\ge 2).
```

This uses a cutoff of $1/3$ in squared radius and the second derivative estimate. The improvement to $13/21$ in radius requires more cancellation.

### What else is checked

| Draft | What Lean verifies |
| --- | --- |
| §2.1 and Lemma 7 | [Freezing identity, inverse change of coordinates and exact saddle remainder](GaussCircle/Phases.lean) |
| §§2–5 | [Terminal moment inequalities](GaussCircle/Envelope.lean), [exceptional sets and iteration](GaussCircle/DescentIteration.lean), [restoring discarded rays](GaussCircle/DescentRays.lean) and [Proposition 2 conditional on the localized, terminal and ray estimates](GaussCircle/EnvelopeAssembly.lean) |
| §5.5 | [Both sets of grid cutoffs and the exceptional-slope inequalities](GaussCircle/Moment.lean) |
| §6, dyadic intervals | [Half-open cells](GaussCircle/WhitneyCells.lean), [first separation](GaussCircle/WhitneyTag.lean), [ordered-pair count](GaussCircle/WhitneyCount.lean), [geometry at each scale](GaussCircle/WhitneyGeometry.lean), [cap construction](GaussCircle/WhitneyGrid.lean) and [transfer of the three analytic estimates](GaussCircle/WhitneyFamily.lean) |
| §6, (38)–(40) | [Product expansion](GaussCircle/WhitneyRectangles.lean), [number of rectangles](GaussCircle/WhitneyPacking.lean), [cone coefficients](GaussCircle/WhitneyCone.lean), [index translation](GaussCircle/Dual/WangTranslate.lean), [preservation of volume](GaussCircle/Dual/WangShear.lean), [single factors](GaussCircle/Dual/WangFactor.lean) and [the individual product bound from Wang's proposition](GaussCircle/Dual/WangProduct.lean) |
| §6, (39) and (41) | [Localization over translates](GaussCircle/WhitneyLocalization.lean), [long scales](GaussCircle/WhitneyLong.lean), [short scales](GaussCircle/WhitneyShort.lean) and [the two cases combined](GaussCircle/WhitneyProjection.lean) given the outer, projection and moment inputs |
| §6, (37)–(41) | [Truncated moments](GaussCircle/SeparationMoment.lean), [products](GaussCircle/SeparationProducts.lean), [Whitney expansion](GaussCircle/SeparationWhitney.lean) and [the level estimate (36) conditional on the outer and separation bounds](GaussCircle/Separation.lean) |
| §6 | [Box smoothing](GaussCircle/ConvolutionBox.lean), [ordered-pair overlaps and Cauchy–Schwarz](GaussCircle/Convolution.lean), [layer integration](GaussCircle/LayerCake.lean) and [the uniform implication (36) ⇒ (35)](GaussCircle/DiscreteSieve.lean) |
| §7.2, small harmonics | [Unconditional exponent pair bound](GaussCircle/SmallHBound.lean) from [central windows](GaussCircle/SmallHCore.lean) and [the nonstationary complement](GaussCircle/Outside.lean), valid for the original sums and every prefix |
| §§7.2–7.3, van der Corput transformation | [Shifted Poisson formula](GaussCircle/Dual/Poisson/Shifted.lean), [stationary amplitude](GaussCircle/Dual/SharpWeight.lean), [arbitrary clips](GaussCircle/Dual/SharpClip.lean), [Abel summation](GaussCircle/Dual/Amplitude.lean) and [the sharp error on clipped square-root sums](GaussCircle/Dual/SharpRows.lean) |
| §7.2, arithmetic | [Zero-winding count](GaussCircle/Dual/PairZero.lean), [occupied displacement intervals](GaussCircle/Dual/PairOccupied.lean), [the Fourier cutoff](GaussCircle/Dual/PairCutoff.lean) and [aggregation over displacements](GaussCircle/Dual/PairBound.lean) |
| §7.2, nonzero winding | [Cancellation in (4.7)](GaussCircle/Dual/PairEliminate.lean), [winding range](GaussCircle/Dual/PairWinding.lean), [both integer windows](GaussCircle/Dual/PairWindow.lean), [counting both orientations](GaussCircle/Dual/PairCover.lean), [Fejér majorant](GaussCircle/Dual/PairColumns.lean) and [summation of the bands](GaussCircle/Dual/PairBands.lean) |
| §7.2, Fourier bands | [Curvature on the winding rectangle](GaussCircle/Dual/PairRatio.lean), [harmonic sums](GaussCircle/Dual/PairHarmonic.lean), [second derivative estimate](GaussCircle/Dual/PairBandSecond.lean), [short bands](GaussCircle/Dual/PairShort.lean), [stationary point and Legendre identities](GaussCircle/Dual/PairLegendre.lean) and [monomial spacing count](GaussCircle/Dual/MonomialSpacing.lean) |
| §7.2, ninth-root transformation | [Sharp Poisson summation on the row](GaussCircle/Dual/HighPoisson.lean), [outer and endpoint modes](GaussCircle/Dual/HighOuter.lean), [quadratic coordinate](GaussCircle/Dual/HighCoordinate.lean), [uniformity in the ratio](GaussCircle/Dual/HighCompact.lean), [Fresnel estimate](GaussCircle/Dual/HighFresnel.lean), [substitution](GaussCircle/Dual/HighSubstitution.lean), [endpoint errors](GaussCircle/Dual/HighTail.lean) and [the unconditional row theorem](GaussCircle/Dual/HighTransform.lean) |
| §7.2, transformed sums | [Grid orthogonality](GaussCircle/Dual/GridSieve.lean), [phase corrections](GaussCircle/Dual/SievePerturbation.lean), [clipped sieve](GaussCircle/Dual/ClippedSieve.lean), [second spacing count given Robert–Sargos](GaussCircle/Dual/OrdinateSpacing.lean), [stationary sum](GaussCircle/Dual/HighSieve.lean) and [transfer of the row error](GaussCircle/Dual/HighReturn.lean) |
| §7.2, Wang’s sieve | [Slicing the sixth coordinate](GaussCircle/Dual/WangSlice.lean), [integrating both tails](GaussCircle/Dual/WangLayer.lean) and [deriving Lemma 2.2 from Proposition 2.1](GaussCircle/Dual/WangDiscrete.lean) for degree five |
| §7.2, sieve applications | [Integer lengths](GaussCircle/Dual/Lengths.lean), [site counts and widths](GaussCircle/Dual/Population.lean), [Wang’s width conditions including bounded T](GaussCircle/Dual/Wang.lean), [Wang application](GaussCircle/Dual/WangTransfer.lean) and [two-interval application](GaussCircle/Dual/Transfer.lean) given their source estimates |
| §§7.2–7.3 | [All derivative orders](GaussCircle/Dual/Monomial.lean), [the dyadic intervals](GaussCircle/Dual/DyadSplit.lean), [both exponent-pair transfers](GaussCircle/Dual/RootPair.lean), [cubic and degree-six Taylor remainders](GaussCircle/Dual/Taylor.lean), [shift averaging and common prefixes](GaussCircle/Dual/Rows.lean), [centering and projecting the pair tests](GaussCircle/Dual/Coefficients.lean) |
| §7.3, Lemma 8 | [Cubic ordered-pair count](GaussCircle/CubicDual.lean), [uniformity in the interval exponent](GaussCircle/CubicSieveMoment.lean), [sieve and row form of (46)](GaussCircle/CubicSieve.lean) and the target estimate on the original blocks given the critical cubic moment |
| §7.3, standard lengths | [Choice of length and all six spacing margins](GaussCircle/Standard.lean), [conversion of (5.4) to the target estimate](GaussCircle/StandardBound.lean) |
| §7.1, Lemma 7 | [Existence and uniqueness of the positive saddle near 1](GaussCircle/ArcSaddle.lean), its exact phase, its displacement and [the number of dual frequencies affected by moving the endpoints](GaussCircle/ArcEndpoints.lean) |
| §7.1, third transformation | [Quadratic coordinate](GaussCircle/ArcQuadratic.lean), [Fresnel integral](GaussCircle/ArcQuadraticIntegral.lean), [exact response](GaussCircle/ArcRowMain.lean), [row theorem](GaussCircle/ArcRowTransform.lean), [simultaneous cuts](GaussCircle/ArcRowClip.lean), [normalized prefix error](GaussCircle/ArcRowPrefix.lean) and [tenth-power integration](GaussCircle/ArcRowAverage.lean) |
| §7.1, endpoint replacement | [Real cuts](GaussCircle/ArcClipReal.lean), [integer counts including empty rows](GaussCircle/ArcClipComparison.lean), [uniform slopes](GaussCircle/ArcClipSlope.lean), [weights on both windows](GaussCircle/ArcClipWeight.lean), [normalized cost](GaussCircle/ArcClipTransfer.lean), [unique bin labels](GaussCircle/ArcClipSites.lean) and [the exact cut polynomial](GaussCircle/ArcClipPolynomial.lean) |
| §7.1, prefix cuts | [Rational ordering](GaussCircle/ArcOrder.lean), [integer labels](GaussCircle/ArcLabels.lean), [Fourier completion](GaussCircle/ArcCompletion.lean), [common weights for all cuts](GaussCircle/ArcMajorant.lean), [the shear of the two periods](GaussCircle/ArcTorus.lean), [the maximal tenth moment](GaussCircle/ArcCutMoment.lean) and [angular intervals as differences of half-planes](GaussCircle/ArcDirections.lean) |
| §7.1, patch comparison | [Constant-symbol patches](GaussCircle/ArcChartBuild.lean), [angular cuts](GaussCircle/ArcChartSites.lean), [coverage](GaussCircle/ArcChartCover.lean), [Jacobian](GaussCircle/ArcChartIntegral.lean), [horizontal periods](GaussCircle/ArcChartMean.lean), [volume bound](GaussCircle/ArcChartVolume.lean) and [summation before taking the root](GaussCircle/ArcChartAggregate.lean) |
| §7.1, application of (5) | [The actual polynomial and probability measure](GaussCircle/ArcPatchMoment.lean), [measurability of moving cuts](GaussCircle/ArcMeasurable.lean), [integrability of both patch moments](GaussCircle/ArcPatchIntegral.lean), [bounded scales](GaussCircle/ArcPatchSmall.lean), [uncut moment given the envelope estimates](GaussCircle/TenthEnvelope.lean), [the three logarithmic losses](GaussCircle/ArcLogCost.lean) and [transfer to the maximal prefix norm](GaussCircle/TenthTransfer.lean) |
| §7.1, sampling | [Maximal prefix norms](GaussCircle/Arc.lean), [coordinate derivatives](GaussCircle/ArcFTC.lean), [local bound for rectangular cells](GaussCircle/ArcRectangle.lean), [Hölder and cell multiplicities](GaussCircle/ArcSampling.lean) |
| §§7.1 and 7.4, cells | [Partition of each coordinate](GaussCircle/ArcPartition.lean), [grid construction](GaussCircle/ArcGrid.lean), [same-cell spacing](GaussCircle/ArcPopulation.lean), [population at the adjusted lengths](GaussCircle/SampleGrid.lean) and [assignment of the sampled points](GaussCircle/SamplePoints.lean) |
| §§7.4–7.6 | [Logarithmic length adjustment](GaussCircle/SampleScales.lean), [the five factors in (42)](GaussCircle/SamplePowers.lean), [choice of moment order](GaussCircle/SampleOrder.lean), [actual moment factors](GaussCircle/SampleMoment.lean), [rounded parameters](GaussCircle/SampleLogs.lean) and [summation over denominator blocks](GaussCircle/SampleTotal.lean) given the arc and norm estimates |

[DyadPair.lean](GaussCircle/Dual/DyadPair.lean) checks the application of the two exponent pairs to the shifted square-root phases. The first derivative contains the constant shift, and the higher derivatives agree exactly with the model. Allowing a small loss on both powers costs at most $T^\varepsilon$ since $MU=T^p$ and $p\le 1$.

For nonzero winding, Lean uses the fifth coefficient to restrict the first denominator and the fourth coefficient to identify a positive winding number. After the linear terms cancel, the remaining quadratic error gives the short interval for the harmonic shift in [C, (4.8)]. For the displacement scale $r$ of [C, §4] and Fourier band $V$, the second derivative test gives a normalized bound proportional to $V\sqrt{Vr/H}+\sqrt{V/(Hr)}$. When $Vr\le 1$, the first term is bounded by the second. Over all bands with $V^3r\le H$, the first terms sum to at most 2 before the common constant. This direct argument replaces the transformation on those bands.

For the remaining bands, Lean has checked the stationary-point identities (4.14)–(4.15), including the half-open endpoint and the factor $16384/25$. It proves the first count $B_x$ in (4.16) by grouping pairs by their greatest common divisors. For the second count $B_y$, the proof splits at $11V/8$ and reduces both groups to Robert–Sargos for the exponent $-1/8$.

Lean proves an [equivalent integer formulation](GaussCircle/Dual/EighthDistinct.lean) for this instance of Robert–Sargos. For $N\ge 8$, define $a_n$ as the largest nonnegative integer satisfying $n a_n^8\le N^{17}$. The remaining estimate asks for at most $C_\varepsilon N^{2+\varepsilon}$ quadruples satisfying

```math
N/2 < i < j < k < l \le N,\qquad a_i+a_l=a_j+a_k.
```

[Rounding](GaussCircle/Dual/EighthLabels.lean) and [counting nearby integer labels](GaussCircle/Dual/IntegerSpacing.lean) give [both directions of the equivalence](GaussCircle/Dual/EighthEnergy.lean) for the full range of real tolerances. [Ordering the pairs](GaussCircle/Dual/EighthOrder.lean) costs at most a factor of eight. The repeated indices contribute at most $2N^2$ before this factor. The strictly ordered count is still open in Lean.

The [double large sieve](GaussCircle/Dual/ScalarSieve.lean) is proved by rounding the two coordinates to a common Fourier grid. Two absolutely convergent exponential series restore the real phases. [Interval separation](GaussCircle/Dual/IntervalSieve.lean) uses binary ranks and averaging over signs. Together these estimates handle the half-open stationary window with its exact weights. [HighTransfer.lean](GaussCircle/Dual/HighTransfer.lean) now requires only the Robert–Sargos spacing estimate for these bands.

The theorem [`row_transform`](GaussCircle/Dual/HighTransform.lean) proves the van der Corput transformation for the ninth-root phase with error $O(H/\sqrt{HrV}+\log(2+rV))$. Sharp Poisson summation gives a finite set of integer modes. The first and second derivative tests control modes outside the slope interval or within one unit of an endpoint slope. At an interior saddle $X$, the substitution $h=Xz^9$ turns the phase difference into $-vXs(z-1)^2P(s,z)$, where $s$ is the ratio of ninth roots at the saddle. The [polynomial identities](GaussCircle/Dual/HighShape.lean) remove the apparent singularity at $z=1$. A change of variable and integration by parts give a uniform error, and [the sum over modes](GaussCircle/Dual/HighRow.lean) retains both endpoint contributions.

### Longer shifts in §7.2

For the eight-input variant, [LongLength.lean](GaussCircle/Dual/LongLength.lean) takes

```math
\xi_L=\frac{11p+1}{15}+\frac{9}{5000},\qquad J=\lceil T^{\xi_L-m}\rceil,\qquad 0.6255\le p\le 9/14.
```

The new length decreases the tolerances in the pair count. For a fixed shift, [monotonicity](GaussCircle/Dual/PlainOrdinate.lean) bounds the number of admissible frequencies in the second pair. This gives $B_y\ll r^2 V^3$. The [two new comparisons](GaussCircle/Dual/LongSavings.lean) are $r^2 V^3\ll ZK$ and $r^2 V^2\ll Hr$. Substitution into the [high-band estimate](GaussCircle/Dual/PlainBand.lean) gives a uniform bound, and [summing the bands](GaussCircle/Dual/LongSum.lean) costs a logarithm. If the Fourier cutoff is less than two, a [direct count of integers](GaussCircle/Dual/TinyCutoff.lean) replaces the Fourier expansion. Lean combines both cases on [each displacement scale](GaussCircle/Dual/LongDyad.lean).

The longer length increases the sixth-coordinate width factor. [LongPrices.lean](GaussCircle/Dual/LongPrices.lean) verifies the resulting powers. The leading term in the two-interval bound stays unchanged. [LongProjection.lean](GaussCircle/Dual/LongProjection.lean) states the projection input at the new lengths and [LongTransfer.lean](GaussCircle/Dual/LongTransfer.lean) applies the two sieves there. This argument leaves the original Robert–Sargos theorem open in Lean.

### A single cubic moment in §7.3

The alternative [cubic input](GaussCircle/CubicPlain.lean) asks for one constant $K\ge 1$ such that, for every positive integer $J$ and every translate $B$ of the box $[0,1]^2\times[0,J^{-27/20}]$,

```math
\int_B \left|\sum_{j=1}^{J} e(jx_1+j^2 x_2+j^3 x_3)\right|^{93/10}\,dx
\le K J^{10/3},\qquad e(u)=\exp(2\pi i u).
```

This estimate remains open in Lean. The theorem `Cubic.Fixed.of_moment` derives it from the draft's Guth–Maldague input at $\sigma=27/20$ with loss $1/30$. The change in the [inverse smoothing multiplier](GaussCircle/CubicMultiplier.lean) is at most $4/J$ per step. [Abel summation and Jensen's inequality](GaussCircle/CubicAbel.lean) reduce its contribution to an average of ordinary prefix moments. For a prefix of length $j\le J$, the corresponding box at length $j$ contains the original one. This proves the [transfer to every rescaled prefix](GaussCircle/CubicFixedWindow.lean).

With $x=3p/4-m$ and $\lambda=2p-3m$, the [cost in the exponent](GaussCircle/CubicFixedScale.lean) before taking the moment root is $\max(27x/20-\lambda,0)+x/30$. Lean checks

```math
\max(27x/20-\lambda,0)+x/30-47p/28+2m+1/6000
\le (13/42-p/2)\,93/10.
```

This holds throughout $9/14\le p\le29/42$ and $m\le m_0(p)$. The [pair bound](GaussCircle/CubicFixedBound.lean) uses $1/6000$ to absorb its logarithm. Together with the lower bound $m\ge 1/2-9p/56$ needed for the count, this gives the [row estimate](GaussCircle/CubicFixedRows.lean) at $T^{13/42}$ assuming just the displayed integral estimate.

### Other analytic steps

The [Poisson, derivative and Fresnel proofs](GaussCircle/Dual/Poisson/PROVENANCE.md) include Apache-2.0 adaptations from [AnalyticNumberTheory-Lean](https://github.com/lixiang90/AnalyticNumberTheory-Lean). The local proof verifies the ninth-root phase and its exact half-open cut.

For §6, Lean assigns each pair of distinct indices to the first dyadic scale $r$ where their cells are no longer neighbors. Their parent cells are adjacent, so the distance between the indices lies in $(Jr,4Jr]$. Within a block of width $s$ there are at most $32J^2rs$ such ordered pairs. The construction omits the last grid point temporarily as on page 20. The level estimate restores it. The expansion has at most $4s/r$ occupied ordered rectangles.

For $Jr \ge D^{-1/4}$, the proof shifts the indices in each factor and pads to $\lceil Jr+1 \rceil$. The first four coordinates undergo a triangular change of variables preserving the volume of periodic level sets. Applying Wang's Proposition 2.1 at the padded length gives (40) on every translated box. Summing the two tails against a decaying cutoff, splitting at $z/\sqrt{s/r}$ and using the projected moment bounds at orders 16 and 9 gives (39). For shorter separations, Lean derives (41) from the order-20 interval moments and the square-sum estimate at order 11. [ProjectionTransfer.lean](GaussCircle/Dual/ProjectionTransfer.lean) accounts for all three losses. The second derivative bound handles $4D>1$ separately.

In degree five, [WangEnvelope.lean](GaussCircle/Dual/WangEnvelope.lean) proves the deduction of [Wang, Proposition 2.1](https://arxiv.org/abs/2611.41762v2) from the localized estimates in [Jeong and Oh, Lemmas 12.3–12.4](https://arxiv.org/abs/2611.26581v1). The localized estimates and the construction of the common cutoff are still hypotheses. [WangCaps.lean](GaussCircle/Dual/WangCaps.lean) uses the sum $g$ of squared cap amplitudes, including the cutoff, in a dyadic interval of length $s$. For the fifth interval of length $4D$, the required full and restricted integrals of $g^{10}$ have sizes $4D J^{10}s^{10}$ and $J^5s^5$ up to losses. The restriction is to large values of $g$.

[WangThreshold.lean](GaussCircle/Dual/WangThreshold.lean) bounds the truncated integral of $g^8$ by comparing its lower cutoff with that restriction. Summing the two bounds over all caps and scales gives the two terms of Wang’s estimate. [WangEndpoint.lean](GaussCircle/Dual/WangEndpoint.lean) restores the last coefficient and handles low levels by the volume of the box. [WangMesh.lean](GaussCircle/Dual/WangMesh.lean) makes the estimate uniform over interval lengths using a finite mesh of exponents.

For Wang’s sieve, the sixth coordinate contributes a phase of modulus one in each coefficient. Integrating the five-dimensional estimate over this coordinate and using the smoothing boxes from §6 gives the two terms of the discrete sieve. The fifth interval has length $4D$, and the proof checks $J^{-4} \le 4D \le 1$ before applying the estimate.

The alternative route through §7.3 uses [the same pair count](GaussCircle/CubicLengths.lean) down to $m=1/2-9p/56$, where the diagonal contribution reaches the allowed bound. [The spacing argument](GaussCircle/CubicSpacing.lean) bounds the rounding error directly even when $T^{4p/7-m}>1$. In that case the nonzero frequencies in the discrepancy estimate disappear. Since $h>1/12$ implies $m>13/12-p$ and $p\le 29/42$, [the cubic estimate covers the small-$m$ range](GaussCircle/Branches.lean) assuming the same critical cubic moment. The original route through the Trudgian–Yang exponent pair is retained in `radius_of_sources`.

The alternative for $13/21<p\le 0.6255$ uses the [length](GaussCircle/Dual/LowScales.lean) $J=\lceil T^{5p/6-m}\rceil+1$. The sixth coordinate then costs a constant. [Folding the fifth coordinate](GaussCircle/Dual/LowFold.lean) into $[-1/4,1/4]$ uses two common twists, one for each parity of its half-period label. For a fixed row and label, the [frequency gap](GaussCircle/Dual/LowGap.lean) between two neighbors of a site is $O(J)$. The [resulting count](GaussCircle/Dual/LowCount.lean) gives a fraction of close pairs bounded by a constant times $T^{\max(0,5m-4p)-p/6}$. Lean checks [both powers in Wang's inequality](GaussCircle/Dual/LowCost.lean) and [the transfer to the original blocks](GaussCircle/Dual/LowTransfer.lean). Wang's Proposition 2.1 remains an assumption.

For §7.1 the sixteen derivative masks can be removed before integration. Write $m_i\in\{0,1\}$ for their bits. [ArcMasks.lean](GaussCircle/ArcMasks.lean) factors the coefficient at $(k,\ell)$ as

```math
\left(\frac{k}{K}\right)^{m_0}
\left(\frac{\sqrt{k}}{\sqrt K}\right)^{m_2}
\left(\frac{\ell}{L}\right)^{m_0+m_1+m_2}
\left(\frac{\ell/\sqrt{k}}{L/\sqrt{K}}\right)^{m_3}.
```

Each factor is increasing in one of the three cut coordinates. [Finite Abel summation](GaussCircle/ArcAbel.lean) removes the factors one at a time by intersecting the intervals with strict upper rays. Equal coordinates leave the sum together. For a rectangle with comparison constant $c\ge 1$, the resulting bound is $c^7$ times the unweighted maximum at the same point. [ArcUnweighted.lean](GaussCircle/ArcUnweighted.lean) transfers it to every positive moment order with the original band, cuts and normalization.

For Lemma 7, fix a row $\ell$ and write $d=h/\ell-v_{\rm ph}$, $X=k_*$ and $z=1-\omega/(2X)$. With $s=2(1-z)/z$, the substitution $k=Xx^2$ makes the phase difference exactly

```math
-\ell d X (x-1)^2(1-s/x).
```

[The smooth correction](GaussCircle/ArcQuadraticSmooth.lean) for the variable $(x-1)\sqrt{1-s/x}$ extends across $x=1$. The row theorem includes saddles at either endpoint. Its response depends only on the frequency and the phase parameters. After partitioning into fixed bins in $k$, every nonempty row left by the three simultaneous cuts is consecutive. For $C\ge 2$ fixed, $K\ge256C^3$, $t\ge 1$ and $t^2\ll L$, [`prefix_transform`](GaussCircle/ArcRowPrefix.lean) gives a pointwise bound uniform over those cuts,

```math
\frac{|S_{\rm prefix}-S_{\rm dual}|}{\sqrt{KL}} \ll t+\sqrt{L/K}\log(2+L).
```

[The scale comparisons](GaussCircle/ArcRowLengths.lean) absorb this error into $O_\eta(T^\eta t)$. For bounded $K$, [counting sites](GaussCircle/ArcRowMajorant.lean) suffices.

### Removing the stationary weights in Lemma 7

For $L\le R K$ and fixed $C,R$, [`Scales.endpoints`](GaussCircle/ArcClipTransfer.lean) proves that changing the cuts to the reference point $k_0=u/d^2$ costs $O(t)$ after normalization. It compares the rounded slope interval with the real image of each cut. Even a real interval with no integer sites can contain a reference point. [The cut identity](GaussCircle/ArcClipCuts.lean) converts the $k_0$ test into an angular interval and the $\ell/\sqrt{k_0}$ test into an interval in $h-v_{\rm ph}\ell$. The phase and amplitude at each retained frequency still use the exact saddle.

The draft expands a smooth symbol in two variables. The following alternative uses the interval maxima already present in Lemma 7. [Abel summation](GaussCircle/ArcMonotone.lean) removes a nonnegative monotone factor in the row number or angle at the cost of its supremum. For fixed $\omega$, [the sign of $\omega$ determines the order of the roots](GaussCircle/ArcSymbolOrder.lean). The amplitude and residual phase split into products of monotone factors,

```math
\begin{aligned}
A &= \sqrt{2 k_0/d}\;\ell^{-1/2}\;z\;(1-s)^{-1/2},\\
E &= (\ell\omega^2)\,(d/k_0)\,(2z-1)\,(4z^4)^{-1}.
\end{aligned}
```

[The amplitude](GaussCircle/ArcSymbolAmplitude.lean) costs at most $8C^3t\sqrt{K/L}$. [The real multiplier $E$](GaussCircle/ArcSymbolRemainder.lean) costs at most $8C^8R$. Applying this bound to each power in [the exponential series](GaussCircle/ArcMultipliers.lean) gives a cost at most $\exp(16\pi C^8R)$ for $e(E)$. All these bounds are pointwise and uniform over the cuts.

Let $P_0$ be the three-cut maximum on the reference sites, with phase $\ell(\alpha-\omega v_{\rm ph})+h\omega+\ell u/d$ and coefficient one. [`Scales.reduce`](GaussCircle/ArcSymbol.lean) gives

```math
\frac{|S_{\rm dual}|}{\sqrt{KL}} \ll_{C,R} t + \frac{t}{L}P_0.
```

Since $L\asymp Wt$, [the integrated comparison](GaussCircle/ArcStaticMajorant.lean) uses $P_0/W$. The reference sites still move with $u,v_{\rm ph}$.

### From moving sites to fixed patches

[The subdivision](GaussCircle/ArcChartMesh.lean) uses $n=\lceil 4C^2 t^2\rceil$ intervals in the first period. Write $\delta=t^{-2}$, $b=t^2/n$ and $a=j/n$ for $0\le j<n$. On each interval the [change of variables](GaussCircle/ArcChartIntegral.lean) is

```math
v_{\rm ph}=a+\delta V,\qquad u=U\delta/L,\qquad
x=(v_{\rm ph},\alpha,2\sqrt{u},\omega\sqrt{u}),\qquad 0\le V\le b .
```

The absolute Jacobian is $\delta^2/L$. The [fixed patch](GaussCircle/ArcChartBuild.lean) uses radial interval $[1/C,C]$, slope interval $[1/(2C^2),2C^2]$ and constant symbol one. [The site identity](GaussCircle/ArcChartSites.lean) expresses the moving reference set as a single angular cut of this patch, preserving ties. The other two cuts and every original angular restriction remain available.

[Integration in $\alpha$](GaussCircle/ArcChartMean.lean) removes the shear, after which the integrand is periodic in $\omega$. The interval $[-2C^2,2C^2]$ costs at most $4C^2+2$ periods. The identity $nb=t^2$ gives a [uniform total volume bound](GaussCircle/ArcChartVolume.lean) including rounding. [The proof](GaussCircle/ArcChartAggregate.lean) adds the nonnegative tenth powers before taking a root. A patch with largest maximal norm controls the average. This proves the regular patch comparison unconditionally.

### Horizontal cuts and sampling

A rational slope preserves all weak comparisons of $h-v_{\rm ph}\ell$, including ties. Both integer interval cuts can then be completed on fixed Fourier grids. Only the horizontal arguments change. Their translations and the shear preserve the two-period integral. The angular interval is the difference of two half-planes whose boundaries avoid every site. The maximal operator estimate on the plane is still an input.

[ArcTransference.lean](GaussCircle/ArcTransference.lean) proves the transfer on page 24 with the same constant. The proof varies the draft’s limiting argument. It puts a [small square](GaussCircle/ArcPacket.lean) around each frequency $(\ell,h)$ so that no square crosses a dividing line. The inverse transform then [factors](GaussCircle/ArcPacketSynth.lean) into the translated polynomial and a common kernel, both before and after projection. The [one-dimensional decay estimate](GaussCircle/ArcPacketLine.lean) gives a finite, strictly positive tenth moment for the kernel. [Averaging over translations](GaussCircle/ArcPacketMean.lean) in both periods puts this same factor on each side of the inequality, where it cancels exactly.

The moment estimates use $W=H/R$ and $Y=HN/R^2$ at the chosen lengths. The two formulas for $H(v)$ in Proposition 2 have different limits at $v=1/2$. To cover rounding across this boundary, Lean tests all three affine expressions against the target exponent, regardless of which expression applies at the ideal lengths. The logarithmic retreat and rounding errors are absorbed in the allowed loss. The second derivative bound covers the bounded range of $T$.

### Reciprocal transformation

For the reciprocal sums on pages 24 and 27, [`transform_rows_sharp`](GaussCircle/Dual/SharpRows.lean) proves, for every disk block with integral $H$,

```math
S \le 81600\left(\frac{M}{\sqrt{\rho}}+\log(2+U)\right)
 +32\frac{M}{H\sqrt{\rho}}\left|\sum_{H\le j<2H} c_j\sum_{q\in I_j\cap\mathbb{Z}}e(F_j(q))\right|.
```

The intervals $I_j$ lie in $[U/100,2U]$, $|c_j|\le1$, and one shift $|\omega|\le1/4$ works for every row. Here $\rho=HT/M$, $U=\rho/M$ and $F_j(q)=\sqrt{Tjq}-\omega q$. The [mode estimate](GaussCircle/Dual/Poisson/ReciprocalMode.lean) separates the curvature cost near endpoint slopes from the inverse-distance costs farther away. [Transform.lean](GaussCircle/Dual/Transform.lean) proves $M/\sqrt{\rho}\le T^{1/4}$ and absorbs the error in the disk argument.

### What is open

[Remaining.lean](GaussCircle/Remaining.lean) restricts the required estimates to the integer blocks retained in the disk reduction. The derivative estimates and the small-harmonic argument prove the target estimate outside the simultaneous inequalities

```math
p > 13/21, \qquad p+3m > 13/7, \qquad h > 1/12.
```

Within this range `radius_of_sources` uses the following hypotheses. The adjusted route omits `hb`, `ty` and `rs` and takes `levels` at the longer length. An entry for a cited result means its required specialization still needs a Lean proof. Several hypotheses also include work specific to this manuscript.

| Open input | Mathematical content |
| --- | --- |
| [`hb` and `ty`](GaussCircle/Dual/Monomial.lean) | Heath-Brown’s and Trudgian–Yang’s exponent pairs for smooth phases whose derivatives satisfy the monomial comparison with $\sigma=1/2$ |
| [`wa`](GaussCircle/Dual/WangSlice.lean) | Wang’s Proposition 2.1 on the volume of level sets of a degree-five Weyl sum over four periods and a short fifth interval |
| [`levels`](GaussCircle/WhitneyProjection.lean) | The outer inequality (37), the [localized projection and decoupling bounds at 16 and 9](GaussCircle/WhitneyLong.lean), and the [interval moments at 20 and decoupling at 11](GaussCircle/WhitneyShort.lean) for the short scales |
| [`rs`](GaussCircle/Dual/OrdinateSpacingSargos.lean) | Robert–Sargos [C, ref. 48, Theorem 2] on the number of close sums of two reciprocal eighth roots |
| [`gm`](GaussCircle/CubicSieveMoment.lean) | The critical cubic moment [GM, Theorem 2] for each fixed short-interval exponent |
| [`std`](GaussCircle/StandardBound.lean) | The estimate [C, (5.4)] in the required range of the three standard lengths |
| [`arcs`](GaussCircle/SamplePoints.lean) | Reduction to Farey-arc sampling points, including estimates for their number and the number of ordered pairs passing the four spacing tests |
| [`d12`, `d8` and `d10`](GaussCircle/SampleTransfer.lean) | [H, (II.9.1)–(II.9.2)] and Lemma 7 for the actual normalized maximal prefix norms. The tenth moment includes the application of Proposition 2 and the third transformation in Lemma 7 |

The grid is constructed from the four scaled side lengths. Its cells have equal volume and disjoint interiors, with shared boundaries assigned to exactly one cell. The count is bounded by a constant times $H^4 N^2 Q^2 / R^8$, including the rounding of each subdivision. The Lean proof of the sampling inequality uses a maximum over all three interval cuts inside the integral. The maximum over the sixteen masks is taken after integration. The divisor is $\sqrt{KL}$, as on page 23. For the transformed sums, the outermost surviving labels give a countable description of the moving cuts that preserves ties. This proves measurability of the maximum. Both patch moments are integrable for any finite patch. [Charts.lean](GaussCircle/Charts.lean) proves the transformation and derives `d10` from two outstanding inputs.

* [Plane.Estimate](GaussCircle/ArcPacket.lean) is the half-plane case of [Demeter and Di Plinio, (1.7)](https://arxiv.org/abs/1203.6624v1) for inverse transforms of bounded integrable spectra on the plane. Lean proves the [periodic consequence](GaussCircle/ArcDirectional.lean) from this input.
* [EnvelopeInputs](GaussCircle/TenthEnvelope.lean) requires the localized tile, terminal cap and discarded-ray estimates on the actual patches of (4). The [envelope argument](GaussCircle/EnvelopeAssembly.lean) combines those inputs to give (5).

The shorter implication `radius_of_remaining` uses the corresponding sum bounds directly. The [original formulation](GaussCircle/Reduction.lean) asks for all eleven [branch estimates](GaussCircle/Coverage.lean). Neither implication proves the proposed exponent unconditionally.

The [dual sums](GaussCircle/Dual/PROVENANCE.md) and [arithmetic pair count](GaussCircle/Dual/PairProvenance.md) include adapted Apache-2.0 material from Bartosiak. In §6 the smoothing proof uses smaller fixed boxes so that a lower bound on the real part of each Fourier multiplier suffices. In Lemma 8 the spacing argument uses a Fejér kernel and retains a factor $1+\log T$ that is absorbed in the allowed loss.

### Reproduce

Use Lean and Mathlib v4.35.0. The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker GaussCircle
```

[Audit.lean](Audit.lean) prints the inputs, target, theorem type and axiom dependencies. It checks the unconditional classical bound and the conditional radius theorems with the lattice count written out. It loads private imports, checks that the root reaches every Lean file under `GaussCircle/`, and checks every loaded project declaration for unsafe code and dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The declaration totals include compiler-generated auxiliary results. A theorem argument such as `RemainingEstimates` will not appear as an axiom. The last command is an additional kernel replay. Limit concurrency on memory-constrained hosts. In PowerShell set `$env:LEAN_NUM_THREADS=1` before running `lake env leanchecker GaussCircle`.

## Related work

In squared-radius notation, [Cen, Gao, Zhang and Zhang](https://arxiv.org/abs/2610.21730v1) give $209/670$, [Hu](https://arxiv.org/abs/2612.02554v1) gives $295/949$, and [Bartosiak](https://www.alphaxiv.org/abs/2612.shifted-lattice-rows-gauss-circle) gives $23/74$, each with an arbitrarily small positive loss. The draft uses Hu's v1 equation numbers. Bartosiak's [separate Lean development](https://github.com/mrbartosiak/gauss-circle-23-74) states its analytic hypotheses explicitly.
