# Disproof of Lazzaro–Wakefield–Weiss Conjecture 4.7 on Log-Concavity of $\chi_M^2(t, t)$ at Rank 4

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization settling log-concavity of the diagonal second chain characteristic polynomial $\chi_M^2(t, t)$ of finite matroids and disproving Conjecture 4.7 of Gary Lazzaro, Max Wakefield, and Jason Weiss ([arXiv:2508.04789](https://arxiv.org/abs/2508.04789)).

The five compared theorems in `Challenge.lean` establish:
1. Universal sign-alternation and log-concavity of $\chi_M^2(t, t)$ for every finite matroid of rank $\le 3$, and strict log-concavity for ranks $2$ and $3$.
2. Existence of a finite, simple, Tutte $3$-connected rank-$4$ matroid violating log-concavity at degree $2$.
3. For every $C, N \in \mathbb{N}$, existence of a finite, simple, Tutte $3$-connected rank-$4$ matroid on at least $N$ elements with $C \cdot c_2^2 < c_1 c_3$.
4. For every $r \ge 4$ and $C \in \mathbb{N}$, existence of a finite simple rank-$r$ matroid with $C \cdot c_2^2 < c_1 c_3$.

*Internal `Solution` constructions vs. compared statements:* Inside `Solution` modules, the rank-$4$ and rank-$r$ existentials are witnessed using MRD-coalescence matroids $G_{4,6,q}$ (such as $q = 27$ and large primes $p$) and coloop lifts $G_{4,6,p} \oplus U_{r-4,r-4}$; those named witness constructions are internal to `Solution` rather than part of the compared `Challenge.lean` statements.

*Priority and ancillary checks:* Novelty is stated relative to Conjecture 4.7 in Lazzaro–Wakefield–Weiss ([arXiv:2508.04789](https://arxiv.org/abs/2508.04789)) and the cited references; broader priority across the wider literature is left open. An elementary $U_{2,3}$ calibration check (`LwwConj47.chi2DiagPoly_u23_calibration`) is retained as an ancillary check in `Solution` modules rather than a selected theorem in `comparator.json`.

## Exported Theorems (`Challenge.lean`)

- `LwwConj47.chi2DiagPoly_logConcave_of_rank_le_three`
- `LwwConj47.chi2DiagPoly_strictly_logConcave_of_rank_two_three`
- `LwwConj47.exists_simple_threeConnected_rank4_chi2_not_logConcave`
- `LwwConj47.rank4_chi2_logConcavity_ratio_arbitrarily_small`
- `LwwConj47.exists_simple_rank_ge_four_chi2_not_logConcave`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Local pre-submission checks:** Built locally with `lake build` and checked locally with `lake comparator --config comparator.json --paranoid` prior to submission. Authoritative server-side build, warning, and kernel verification outputs for this commit are recorded in Palomar's mechanical verification report.
- **Axiom Hygiene:** No `sorry`, `native_decide`, or custom axioms in `Solution` modules; `comparator.json` restricts all compared theorems strictly to the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- G. Lazzaro, M. Wakefield, and J. Weiss, *Chain characteristic polynomials of matroids*, [arXiv:2508.04789](https://arxiv.org/abs/2508.04789) (2025), Definition 1.1 and Conjecture 4.7.
- M. Wakefield, *Chain Tutte polynomials*, Electron. J. Combin. **33**(2) (2026), Paper No. P2.21, [arXiv:2305.02874](https://arxiv.org/abs/2305.02874).
- G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
