# Cover–Hellman Finite-Memory Bandit Theory II: Interior-Square Ceilings, Modular Checkpoints, Diagonal Gateways, and $K$-Armed Bounds

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** sequel to `cover-hellman-deterministic-bandit`, formalizing the straddling interior-square ($0 < q \le 1/2 \le p < 1$) regret ceiling, modular checkpoint multiplication, the symmetric-diagonal gateway exponent $a - a^2/(2b) > a/2$, and $K$-armed finite-memory minimax bounds.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CoverHellmanBanditSquareKArmed.poisson_implies_unique_cesaro_limit`** — Poisson-equation sufficiency and uniqueness for finite-horizon Cesàro limits.
2. **`CoverHellmanBanditSquareKArmed.interior_square_regret_and_ht_cutoff`** — interior-square regret ceiling and `1/min(q,1-p) < γ(p,q)` cutoff.
3. **`CoverHellmanBanditSquareKArmed.modular_checkpoint_period_formula`** — closed-form multi-span checkpoint multiplier `(1-x)^|bs| / x^(∑ bs)`.
4. **`CoverHellmanBanditSquareKArmed.symmetric_diagonal_gateway_rate_breakthrough`** — `a/2 < a - a²/(2b) ≤ b/2` on `p + q = 1`.
5. **`CoverHellmanBanditSquareKArmed.k_armed_calibrated_bound_and_S_eq_K_tightness`** — `K`-armed minimax lower bound and exact `S = K` cyclic WSLS match.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `CoverHellmanBanditSquareKArmed/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `CoverHellmanBanditSquareKArmed/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `CoverHellmanBanditSquareKArmed.lean` — top-level bridge connecting `CoverHellmanBanditSquareKArmed/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
