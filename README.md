# Oscillatory moments for the Gauss circle problem

[Read the preprint (PDF, 52 pages)](gauss-circle-21-34.pdf) · [LaTeX source](gauss-circle-21-34.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25875567)

**Peleg Michael** · 1 January 2027

Let $N(r)$ count the integer lattice points inside or on the circle of radius $r$ centered at the origin. The preprint proposes that for every $\varepsilon>0$,

```math
\bigl|N(r)-\pi r^2\bigr| \le C_\varepsilon r^{21/34+\varepsilon}
\qquad (r \ge 2).
```

The exponent for the squared radius $T=r^2$ is $21/68+\varepsilon$. The paper includes the local moment estimates, the reduction to reciprocal sums and the calculations for all parameter ranges. It cites external results, including recent preprints.

**AI acknowledgment.** The proposed proof was developed solely by GPT-6.3 Astra with minimal human input.

## Lean 4

The [Lean verification guide](LEAN.md) covers a separate, partial formalization for the exponent $13/21+\varepsilon$. The proposed $21/34+\varepsilon$ bound has no Lean proof here.
