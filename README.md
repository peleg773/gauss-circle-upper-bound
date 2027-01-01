# An upper bound for the Gauss circle error

[Read the proof draft (PDF, 32 pages, 31 December 2026)](gauss-circle-upper-bound.pdf) · [Lean verification guide](LEAN.md) · [Open estimates](LEAN.md#what-is-open)

Let $N(r)$ count the integer lattice points inside or on the circle of radius $r$ centered at the origin. The draft proposes that for every $\varepsilon > 0$ there is a constant $C_\varepsilon > 0$ such that

```math
\bigl|N(r)-\pi r^2\bigr| \le C_\varepsilon r^{13/21+\varepsilon}
\qquad (r \ge 2).
```

In terms of squared radius $T = r^2$, the proposed exponent is $13/42 + \varepsilon$.

**Status.** The proposed bound is **conditional in Lean**. The draft relies on recent preprints and is awaiting independent verification.

**Authorship.** The proposed proof was developed solely by GPT-6.3 Astra with minimal human input.

## What Lean proves

- **Unconditionally**, Lean proves the [classical bound](GaussCircle/Classical.lean) with exponent $2/3 + \varepsilon$, the [reduction to reciprocal sums](GaussCircle/Reciprocal.lean), and the [third transformation in Lemma 7](GaussCircle/Charts.lean).
- **For the proposed exponent**, the [argument following the draft](GaussCircle/Sources.lean) assumes eleven analytic estimates. An [alternative argument](GaussCircle/Adjusted.lean) uses eight, including a projection estimate at a different shift length.

## Build and check

The project pins Lean and Mathlib to v4.35.0. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[The audit](Audit.lean) checks the theorem statements and axiom dependencies. The open estimates are theorem arguments. Passing the audit does not prove them.
