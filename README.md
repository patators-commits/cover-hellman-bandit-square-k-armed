# Cover–Hellman Finite-Memory Bandit Automaton Dynamics: Poisson–Cesàro Bridge, `K`-Armed Cyclic WSLS Exact Regret, Stationary Converse Obstruction, and Checkpoint Green Occupancy

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634347.svg)](https://doi.org/10.5281/zenodo.25634347)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of deterministic `S`-state, `K`-armed time-invariant bandit automata (`Automaton S K`).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CoverHellmanBanditSquareKArmed.poisson_cesaro_and_stationary_ergodic_bridge`** — Exact finite-horizon Cesàro invariance under stationary distributions `IsStationary A θ π` and discrete Poisson-equation sufficiency for universal Cesàro convergence (`Tendsto ... atTop (𝓝 c)`), limit uniqueness, and stationary reward identity across all initial states `i : Fin S`.
2. **`CoverHellmanBanditSquareKArmed.k_armed_cyclic_wsls_automaton_exact_stationary_regret`** — Explicit `K`-state, `K`-armed cyclic Win-Stay Lose-Shift automaton `cyclicWSLS K` on `bestPlusOneEnv K p q a`: proves stationary balance for `π_wsls K p q a`, exact stationary regret `cyclicLoss K p q`, explicit cyclic Poisson potential, and universal Cesàro convergence from every initial state `i : Fin K`.
3. **`CoverHellmanBanditSquareKArmed.universal_kernel_comparison`** — Universal single-step transition-kernel likelihood-ratio sandwich `min(q/p, (1-p)/(1-q)) · transProb A θ i j ≤ transProb A θ' i j ≤ γ(p, q) · transProb A θ' i j` across all `θ, θ' ∈ [q, p]^K`.
4. **`CoverHellmanBanditSquareKArmed.two_state_and_chain_automaton_unconditional_minimax_converse_refuted`** — Operational multichain obstruction (`frozen : Automaton 2 2`) showing that without structural ergodicity/unichain constraints, unrestricted stationary minimax floors (`UniversalStationaryFloor p q z`) fail for every `z > 0` (including `cyclicLoss 2 p q`, `(p - q)/(1 + γ)`, and `(p - q)/(1 + √γ)`).
5. **`CoverHellmanBanditSquareKArmed.checkpoint_occupancy_theorem`** — Exact `L`-rung checkpoint sub-Markov Green occupancy characterization (`IsCheckpointOccupancy p Y L ν`): uniqueness of `ckOcc p Y j = p^j / Y^(j+1)`, closed-form total occupancy `my p Y L`, sharp two-regime exponential sandwich `max(1, p/Y)^(L-1) / Y ≤ ∑_{j < L} ν j ≤ max(1, p/Y)^L / |p - Y|`, and explicit rung attainment.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
