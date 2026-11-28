# Disproof of Li–Wang–Wu Conjecture 4.7 on Log-Concavity of $\chi_M^2(t, t)$ at Rank 4

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization disproving Conjecture 4.7 of Li, Wang, and Wu ([arXiv:2508.04789](https://arxiv.org/abs/2508.04789)), which conjectured that the coefficients of the diagonal specialization $\chi_M^2(t, t)$ are log-concave for every matroid $M$. We prove log-concavity holds for all matroids of rank $\le 3$, and construct an explicit simple, Tutte $3$-connected rank-$4$ matroid family $G_{4,6,q}$ whose log-concavity sign flips between $q = 25$ and $q = 27$ (explicitly disproved at $q = 27$).

## Exported Theorems (`Challenge.lean`)

- `LwwConj47.chi2DiagPoly_u23_calibration`
- `LwwConj47.chi2DiagPoly_logConcave_of_rank_le_three`
- `LwwConj47.chi2DiagPoly_strictly_logConcave_of_rank_two_three`
- `LwwConj47.exists_simple_threeConnected_rank4_chi2_not_logConcave`
- `LwwConj47.rank4_chi2_logConcavity_ratio_arbitrarily_small`
- `LwwConj47.exists_simple_rank_ge_four_chi2_not_logConcave`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Build:** `lake build` succeeds cleanly (2,107 jobs, `0` errors, `0` warnings outside `Challenge.lean`).
- **Multi-Kernel Verification:** Verified by `lake comparator --config comparator.json --paranoid` across all 6 independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) (`lean4lean` / `con-leche` / `con-ron`: `28,476 / 28,479` declarations).
- **Axiom Hygiene:** `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `set_option`, and all exported theorems depend strictly on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- S. Li, C. Wang, and L. Wu, *Higher-order characteristic polynomials of matroids*, [arXiv:2508.04789](https://arxiv.org/abs/2508.04789) (2025), Conjecture 4.7.
- G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
