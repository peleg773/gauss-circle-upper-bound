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

[Reciprocal.lean](GaussCircle/Reciprocal.lean) proves the §1 reduction unconditionally. The radius bound **remains conditional** on estimates for the exponential sums in (1).

```lean
theorem reciprocal_reduction : ReciprocalReduction
theorem radius_of_remaining (est : RemainingEstimates) : RadiusBound
```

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
| §5.5 | [Both sets of grid cutoffs and the exceptional-slope inequalities](GaussCircle/Moment.lean) |
| §6 | [Box smoothing](GaussCircle/ConvolutionBox.lean), [ordered-pair overlaps and Cauchy–Schwarz](GaussCircle/Convolution.lean), [layer integration](GaussCircle/LayerCake.lean) and [the uniform implication (36) ⇒ (35)](GaussCircle/DiscreteSieve.lean) |
| §7.2 | [Second and third derivative estimates for the actual reciprocal sums](GaussCircle/SmallH.lean) and [application of (36) to clipped dual rows given the arithmetic pair count](GaussCircle/Dual/Sieve.lean) |
| §§7.2–7.3 | [Cubic and degree-six Taylor remainders](GaussCircle/Dual/Taylor.lean), [shift averaging and common prefixes](GaussCircle/Dual/Rows.lean), [centering the periodic coordinates and projecting the pair tests](GaussCircle/Dual/Coefficients.lean) |
| §§7.4–7.6 | [Dependence on the denominator scale and simplification of the three moment powers](GaussCircle/Sampling.lean) |

### What is open

[Remaining.lean](GaussCircle/Remaining.lean) restricts the required estimates to the integer blocks retained in the disk reduction. The second and third derivative tests already prove the target estimate outside the simultaneous inequalities

```math
p > 13/21, \qquad p+3m > 13/7, \qquad h > 2/63.
```

Inside this region, `RemainingEstimates` asks for uniform estimates on the actual sums in the eligible [branches](GaussCircle/Coverage.lean) at powers at most $13/42$. The stronger [original formulation](GaussCircle/Reduction.lean) asks for all eleven estimates. Neither hypothesis has been proved.

In particular, the local tenth moment, the level estimate (36), the full pair counts and the applications of the external analytic results still require proof. The [dual sum code](GaussCircle/Dual/PROVENANCE.md) includes adapted Apache-2.0 material from Bartosiak. It starts after the van der Corput transformation. The smoothing step uses smaller fixed boxes so that a direct lower bound on the real part of each Fourier multiplier suffices.

### Reproduce

Use Lean and Mathlib v4.35.0. The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker GaussCircle
```

[Audit.lean](Audit.lean) prints the inputs, target, theorem type, and axiom dependencies. The checked declarations use only standard Lean axioms. A theorem argument such as `RemainingEstimates` will not appear as an axiom. The last command is an additional kernel replay. Limit concurrency on memory-constrained hosts. In PowerShell set `$env:LEAN_NUM_THREADS=1` before running `lake env leanchecker GaussCircle`.

## Related work

In squared-radius notation, [Cen, Gao, Zhang and Zhang](https://arxiv.org/abs/2610.21730v1) give $209/670$, [Hu](https://arxiv.org/abs/2612.02554v1) gives $295/949$, and [Bartosiak](https://www.alphaxiv.org/abs/2612.shifted-lattice-rows-gauss-circle) gives $23/74$, each with an arbitrarily small positive loss. The draft uses Hu's v1 equation numbers. Bartosiak's [separate Lean development](https://github.com/mrbartosiak/gauss-circle-23-74) states its analytic hypotheses explicitly.
