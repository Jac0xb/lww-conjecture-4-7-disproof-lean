# Disproof of Lazzaro–Wakefield–Weiss Conjecture 4.7 on Log-Concavity of $\chi_M^2(t, t)$ at Rank 4

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization settling log-concavity of the diagonal second chain characteristic polynomial $\chi_M^2(t, t)$ of finite matroids and disproving Conjecture 4.7 of Gary Lazzaro, Max Wakefield, and Jason Weiss ([arXiv:2508.04789](https://arxiv.org/abs/2508.04789)). Proves that $\chi_M^2(t, t)$ is strictly sign-alternating and log-concave for every finite matroid of rank $\le 3$ (strictly log-concave for ranks $2$ and $3$), constructs an explicit simple, Tutte $3$-connected rank-$4$ MRD-coalescence family $G_{4,6,q}$ violating log-concavity at $q = 27$ (and with arbitrarily small log-concavity ratio as $q \to \infty$), and extends the counterexamples to every rank $r \ge 4$.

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
