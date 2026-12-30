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

The main checked result is a **conditional implication** in [Reduction.lean](GaussCircle/Reduction.lean).

```lean
theorem radius_of_inputs (red : ReciprocalReduction) (est : AnalyticEstimates) :
    RadiusBound
```

[Disk.lean](GaussCircle/Disk.lean) defines the closed disk, proves its finiteness, proves the equivalence of the two radius normalizations and encodes the four reciprocal phases and all interval cuts in (1). [Parameters.lean](GaussCircle/Parameters.lean), [Bounds.lean](GaussCircle/Bounds.lean) and [Coverage.lean](GaussCircle/Coverage.lean) check the exponents and the case split in §7 over the reals, including the endpoints. For the rational term in Lemma 8 the code uses a direct uniform upper bound of 1/1000.

Two analytic obligations remain open.

- `ReciprocalReduction` asks for the passage from the disk discrepancy to a common bound for the reciprocal sums in §1.
- `AnalyticEstimates` asks for the uniform bounds on those sums for the ten cases in [`Branch`](GaussCircle/Coverage.lean). This includes the work of justifying the new tenth moment, the two-interval sieve, the cubic estimate, and the applications of the cited results.

The Lean kernel checks the implication with these hypotheses. An axiom check cannot establish the hypotheses themselves.

### Reproduce

Use Lean and Mathlib v4.35.0. The toolchain and dependency revisions are pinned.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the inputs, target, theorem type, and axiom dependencies. The checked declarations use only standard Lean axioms.

## Related work

In squared-radius notation, [Cen, Gao, Zhang and Zhang](https://arxiv.org/abs/2610.21730v1) give $209/670$, [Hu](https://arxiv.org/abs/2612.02554v1) gives $295/949$, and [Bartosiak](https://www.alphaxiv.org/abs/2612.shifted-lattice-rows-gauss-circle) gives $23/74$, each with an arbitrarily small positive loss. The draft uses Hu's v1 equation numbers. Bartosiak's [separate Lean development](https://github.com/mrbartosiak/gauss-circle-23-74) states its analytic hypotheses explicitly.
