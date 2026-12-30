# Optimal Submodular Secretary and Beyond — Lean 4 Formalization

Standalone Lean 4 formalization of all main results in:

> ***Optimal Submodular Secretary and Beyond***  
> Hamed Abdi, Kiarash Banihashem, MohammadTaghi Hajiaghayi, Shiva Kintali, and Danny Mittal  
> [arXiv:2611.17292v2](https://arxiv.org/abs/2611.17292v2) (December 2026)

All eight main results from Section 1 (Theorems 1.1–1.7 and Corollary 1.8) are formally stated in [`MainTheorems.lean`](MainTheorems.lean) over the models in [`Model.lean`](Model.lean), [`Secretary/MatroidModel.lean`](Secretary/MatroidModel.lean), [`SubmodularSecretary/Model.lean`](SubmodularSecretary/Model.lean), and [`SubmodularSecretary/Cardinality.lean`](SubmodularSecretary/Cardinality.lean), and proved with zero `sorry` and zero custom axioms. Every algorithmic theorem proves feasibility, irrevocable online arrival semantics, expected competitive ratio, and worst-case pathwise query bounds for a **single** online algorithm object.

## Main Results

| Paper Result | Summary | Lean Declaration | `native_decide` Checks |
|---|---|---|---:|
| **Theorem 1.1** | **Monotone submodular secretary on general matroids:** There is a randomized online algorithm achieving expected competitive ratio at least $1/e$ on every finite matroid and every nonnegative monotone submodular objective, using at most $1 + n(n+1)/2$ value queries and $6n^3$ independence queries on every execution. | [`Secretary.matroid`](MainTheorems.lean#L149) | 0 |
| **Theorem 1.2** | **Cardinality submodular secretary (unified algorithm):** There is a randomized online algorithm making at most $4n+1$ value queries on every execution that achieves competitive ratio (a) $1/e - O(\log^2(k+1)/k)$ for general nonnegative submodular objectives, (b) $1 - 1/e - O(\log(k+1)/\sqrt{k})$ for monotone objectives, and (c) $1/e + \mu(1-2/e) - O(\log(k+1)/\sqrt{k})$ for $\mu$-monotone objectives (without knowing $\mu$), uniformly over $n \ge k$. | [`Secretary.main`](MainTheorems.lean#L235) | 0 |
| **Theorem 1.3** | **Monotone cardinality hardness (unlimited computation):** For every online algorithm, (a) for every $k \ge 2$ and $\varepsilon > 0$ there is a monotone coverage instance with ratio at most $1 - (1-1/k)^k + \varepsilon$; (b) for every $k \ge 64$ there is a monotone coverage instance on at most $k^2$ elements with ratio at most $1 - 1/e + 36\log\log k / \log k$. | [`Secretary.hardnessIntro`](MainTheorems.lean#L192) | 0 |
| **Theorem 1.4** | **General non-monotone objectives on matroids:** (a) There is a randomized online algorithm achieving competitive ratio at least $0.28121$ on every finite matroid using at most $(n+1)(n+2)/2$ value queries and $7n^3$ independence queries; (b) for every $\varepsilon > 0$ there is a unit-capacity partition matroid (with modular-plus-directed-cut objectives) on which no online algorithm exceeds $1/e - 1/(2e^2) + \varepsilon \approx 0.30021 + \varepsilon$, even when observing arrival times. | [`Secretary.matroidGeneralIntro`](MainTheorems.lean#L186) ([`generalMatroid`](MainTheorems.lean#L165), [`partitionUpper`](MainTheorems.lean#L182)) | 1 |
| **Theorem 1.5** | **General cardinality submodular secretary for every $k \ge 1$:** There is a randomized online algorithm achieving competitive ratio at least $0.32337$ for every $1 \le k \le n$ and every nonnegative submodular objective, using at most $(k+1)n+1$ value queries for $k < 100$ and at most $5n+1$ for $k \ge 100$. | [`Secretary.everyK`](MainTheorems.lean#L265) | 13 |
| **Theorem 1.6** | **Beating $1/e$ for large $k$:** There is a randomized online algorithm making at most $1 + n(n^2+n+10)$ value queries whose competitive ratio on nonnegative submodular objectives is at least $1/e + 3.5 \cdot 10^{-6}$ for all sufficiently large $k$, uniformly in $n$. | [`Secretary.beyondIntro`](MainTheorems.lean#L298) | 0 |
| **Theorem 1.7** | **Upper bounds below $1/2$ (unlimited computation):** For every online algorithm, (a) on normalized $\mu$-monotone objectives its ratio is at most $(1+\mu)/2 + \varepsilon$ (hence at most $1/2 + \varepsilon$ for general objectives); (b) for all sufficiently large $k$, even with no binding cardinality constraint ($n = k$), singletons bounded by $10^{-6}\mathrm{OPT}$, and observed arrival times, no algorithm achieves ratio above $0.497053$. | [`Secretary.halfIntro`](MainTheorems.lean#L317) (untimed: [`halfIntroUntimed`](MainTheorems.lean#L365)) | 3 |
| **Corollary 1.8** | **Summary of optimal competitive ratios:** (a) For monotone cardinality objectives, $\lim_{k\to\infty}\rho_k^{\mathrm{mon}} = 1 - 1/e$ and $\inf_{k\ge 1}\rho_k^{\mathrm{mon}} = \rho_1^{\mathrm{mon}} = 1/e$; (b) strict separation between cardinality constraints ($\ge 0.32337$ for all $k \ge 1$) and unit-capacity partition matroids ($\le 1/e - 1/(2e^2) \approx 0.30021$); (c) for general cardinality objectives, $1/e < 1/e + 3.5\cdot 10^{-6} \le \liminf_{k\to\infty}\rho_k \le \limsup_{k\to\infty}\rho_k \le 0.497053 < 1/2$. | [`Secretary.summary`](MainTheorems.lean#L433) ([`summaryMonotone`](MainTheorems.lean#L384), [`summaryB`](MainTheorems.lean#L403), [`summaryC`](MainTheorems.lean#L411)) | 16 *(0 in (a), 13 in (b), 3 in (c))* |

## Model & Verification Notes

- **Online model fidelity:** Algorithms receive only $n$ (and $k$ for cardinality constraints) in advance; value and independence oracles are restricted to subsets of arrived elements so future arrivals cannot be inspected; accept/reject decisions are irrevocable and maintain feasibility on every sample path; expectations are taken over uniformly random arrival orderings independent of the algorithm's private randomness. Hardness results quantify over arbitrary (possibly randomized, adaptive, computationally unbounded) online algorithms.
- **Axioms:** Every theorem depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), plus **17** distinct finite exact-arithmetic `native_decide` certificates (0 in Theorems 1.1, 1.2, 1.3, 1.6, and Corollary 1.8(a); 1 in Theorem 1.4(a); 13 in Theorem 1.5; 3 in Theorem 1.7(b); Corollary 1.8 inherits 16 from Theorems 1.5 and 1.7(b)). All 17 certificates are listed in [`Audit.lean`](Audit.lean).

## Building & Checking Axioms

Requires Lean `v4.34.1` (installed automatically via [`elan`](https://github.com/leanprover/elan) from `lean-toolchain`):

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

## Citation

```bibtex
@misc{abdi2026optimalsubmodularsecretary,
  title={Optimal Submodular Secretary and Beyond},
  author={Hamed Abdi and Kiarash Banihashem and MohammadTaghi Hajiaghayi and Shiva Kintali and Danny Mittal},
  year={2026},
  eprint={2611.17292},
  archivePrefix={arXiv},
  primaryClass={cs.DS}
}
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
