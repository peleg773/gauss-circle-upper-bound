# An upper bound for the Gauss circle error

[Read the 32-page proof draft](gauss-circle-upper-bound.pdf) · 31 December 2026

**Authorship.** GPT-6.3 Astra developed the proposed proof entirely on its own, with minimal human input from [@peleg773](https://github.com/peleg773).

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

## Related work

In squared-radius notation, [Cen, Gao, Zhang and Zhang](https://arxiv.org/abs/2610.21730v1) give $209/670$, [Hu](https://arxiv.org/abs/2612.02554v1) gives $295/949$, and [Bartosiak](https://www.alphaxiv.org/abs/2612.shifted-lattice-rows-gauss-circle) gives $23/74$, each with an arbitrarily small positive loss. The draft uses Hu's v1 equation numbers. Bartosiak's [separate Lean development](https://github.com/mrbartosiak/gauss-circle-23-74) states its analytic hypotheses explicitly.

Publication here makes the argument available for scrutiny. No priority or record claim is made.
