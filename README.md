# Compact 11-Integer Round-3 Sherali–Adams Witness (`50/131 > 8/21`) and Choice-Free `3×3` Cramer Specialization Bridge

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · **Email:** `0_0@0thernes.art` · **GitHub:** [`https://github.com/0thernes`](https://github.com/0thernes)
- **Persistent Identifiers:** Zenodo DOI [`10.5281/zenodo.25246104`](https://doi.org/10.5281/zenodo.25246104) (Concept `10.5281/zenodo.25246103`) · SWHID `swh:1:snp:8cfef199d8b62a9b489aa723df02272426dd8aaa`
- **Epistemic Status:** Unrefereed research preprint and formalization; AI-assisted formalization and typesetting disclosed. Erdős Problem #142 remains **open**.

## Repository Structure & Formal Scope

- `SA3Refutes8Over21.lean` — Core zero-Mathlib Lean `v4.35.0` formalization of the 11-integer face-multiset witness (`D = 262`, `a = 100`, density `50/131 > 8/21`) using only three triple gap ratios (`1:1`, `1:2`, `1:3`) and zero four-point gap-shape tables: exact affine invariance (`triTag_affine_inv`), unconditional all-integer degree-4 atom nonnegativity across all 256 face combinations, exact `3×3` Cramer adjugate identity (`cramer_3x3_identity`) and cubic polynomial specialization non-vanishing (`poly3_specialization_nonzero`), sharp all-$\mathbb{Z}$ 1-pair 3-AP obstruction ceiling `Phi <= 30`, direct literal-interval lifted edge feasibility on $H_3([N])$ ($3 \le N \le 8$), and the strict rational hierarchy ladder (`8/21 < 50/131 < 53/138 < 5/13 < 952/2475 < 7776/20165 < 6/13`).
- `Challenge.lean` — Self-contained zero-import Palomar Comparator statement file containing **5 `sorry` placeholders** defining the exact target signatures compared by `comparator.json`.
- `Solution.lean` — Proves all 5 targets from `Challenge.lean` with **zero `sorry`**, zero `admit`, zero `native_decide`, zero `bv_decide`, and zero custom axioms.
- `VerifyAxioms.lean` & `AXIOMS.txt` — Exact `#print axioms` audit of all 5 compared targets plus 4 auxiliary declarations:
  - `SA3Lower50_131.Palomar.target_all_atoms_nonneg`: `[propext, Classical.choice, Quot.sound]`
  - `SA3Lower50_131.Palomar.target_pair_3ap_obstruction`: `[propext, Classical.choice, Quot.sound]`
  - `SA3Lower50_131.Palomar.target_cramer_specialization`: `[propext, Quot.sound]` (choice-free)
  - `SA3Lower50_131.Palomar.target_literal_refutes_8_over_21`: `[propext, Classical.choice, Quot.sound]`
  - `SA3Lower50_131.Palomar.target_strict_rational_ladder`: `[]` (zero axioms)
- `paper/paper.tex`, `paper/paper.pdf`, `paper/arxiv_submission.tar.gz` — Companion 3-page AMS-LaTeX preprint.
- `verify_sa3_50_131.py` & `oracle_receipt.json` — Separate exact-integer Python verifier (`python verify_sa3_50_131.py --controls`: checks all `397,231` non-degenerate 3-plane intersections of the complete 162-plane $\mathbb{Q}^3$ arrangement, `min_atom = 0, min_lift = 0`, 3/3 adversarial perturbations rejected).

## Verification Boundary (Palomar vs. Separate Local Checks & External Computation)

- **Recorded Palomar check:** Palomar Registry runs its own Comparator verification (`comparator.json` comparing `Challenge` against `Solution`) independently upon submission.
- **Separate author-reported local checks:** Outside Palomar, this repository was built in GitHub Actions (`verify.yml`: `lake build`, `VerifyAxioms.lean` with `-DwarningAsError=true`, `lake env leanchecker --fresh SA3Refutes8Over21`, `lake env leanchecker --fresh Solution`) and locally exported via `leanexport` to external checkers `con-leche`, `con-ron`, and `nanoda_bin` (alongside reference-toolchain checkers `leanchecker` and `leanchecker-paranoid`; see `audit_artifacts/six_kernel_report.json`; `lean4lean` was not run due to a Lean 4.35.0 `.olean` header mismatch).
- **Mathematical boundary:** Lean formally proves all degree-4 atoms unconditionally over $\mathbb{Z}$, the 1-pair 3-AP ceiling over $\mathbb{Z}$, the `3×3` Cramer specialization lemma, literal-interval `SA_3` feasibility for $N \le 8$, and the strict rational ladder (`50/131 > 8/21`, compared against prior Round-3 benchmarks archived in `10.5281/zenodo.24851291` and `10.5281/zenodo.25225189`). Exhaustion of the `397,231` vertices of the 162-plane $\mathbb{Q}^3$ arrangement certifying all-$N$ lifted edge nonnegativity for $N > 8$ is verified externally in exact integer arithmetic by `verify_sa3_50_131.py`, not inside Lean.
