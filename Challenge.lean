module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Cover–Hellman Finite-Memory Bandit Automaton Dynamics: Poisson–Cesàro Bridge, `K`-Armed Cyclic WSLS Exact Regret, Stationary Converse Obstruction, and Checkpoint Green Occupancy

Standalone operational formalization of deterministic `S`-state, `K`-armed time-invariant bandit
automata (`Automaton S K`):
1. Exact finite-horizon Cesàro invariance under stationary distributions and Poisson-equation
   sufficiency for universal Cesàro convergence, limit uniqueness, and stationary reward equality;
2. Explicit `K`-state, `K`-armed cyclic Win-Stay Lose-Shift automaton (`cyclicWSLS K`) achieving
   exact stationary distribution `π_wsls`, exact stationary regret `cyclicLoss K p q`, explicit
   Poisson potential, and universal Cesàro convergence from every initial state;
3. Universal single-step transition-kernel likelihood-ratio sandwich with factor `γ(p, q)`;
4. Exact stationary-converse obstruction (`frozen : Automaton 2 2`) proving that without structural
   ergodicity/unichain constraints, `UniversalStationaryFloor p q z` collapses to `z ≤ 0` and
   refutes unconditional stationary minimax floors (`cyclicLoss 2`, `(p-q)/(1+γ)`, `(p-q)/(1+√γ)`);
5. Exact `L`-rung checkpoint sub-Markov Green occupancy balance (`IsCheckpointOccupancy p Y L ν`),
   uniqueness of `ckOcc p Y j = p^j / Y^(j+1)`, closed-form sum `my p Y L`, and sharp two-regime
   exponential sandwich `max(1, p/Y)^(L-1)/Y ≤ ∑_{j < L} ν j ≤ max(1, p/Y)^L / |p - Y|`.
-/

noncomputable section

open Finset Filter Topology
open scoped BigOperators

namespace CoverHellmanBanditSquareKArmed

variable {S K : ℕ}

/-- Deterministic `S`-state, `K`-armed time-invariant bandit automaton (`f` maps `(state, reward_bit)`
to next state; `arm` selects the pulled arm in each state). -/
structure Automaton (S K : ℕ) where
  f : Fin S → Bool → Fin S
  arm : Fin S → Fin K

/-- Single-step Markov transition probability from state `i` to state `j` under arm-mean vector `θ`. -/
def transProb (A : Automaton S K) (θ : Fin K → ℝ)
    (i j : Fin S) : ℝ :=
  (if A.f i true = j then θ (A.arm i) else 0) +
  (if A.f i false = j then 1 - θ (A.arm i) else 0)

/-- Stationary probability distribution `π` of `A` under Bernoulli arm-mean vector `θ`. -/
def IsStationary (A : Automaton S K) (θ : Fin K → ℝ)
    (π : Fin S → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧
  ∀ j, (∑ i, π i * transProb A θ i j) = π j

/-- Stationary selection mass placed on arm `a` under state distribution `π`. -/
def armMass (A : Automaton S K) (π : Fin S → ℝ)
    (a : Fin K) : ℝ :=
  ∑ i, if A.arm i = a then π i else 0

/-- Stationary expected per-step reward of `A` under `θ` and `π`. -/
def statReward (A : Automaton S K) (θ : Fin K → ℝ)
    (π : Fin S → ℝ) : ℝ :=
  ∑ a, θ a * armMass A π a

/-- Homogeneous `(p, q)` `K`-armed bandit environment with unique optimal arm `a` (`θ a = p`,
`θ b = q` for `b ≠ a`). -/
def bestPlusOneEnv (K : ℕ) (p q : ℝ) (a : Fin K) :
    Fin K → ℝ :=
  fun b => if b = a then p else q

/-- Stationary expected per-step regret `p - statReward` when arm `a` is optimal. -/
def statRegret (A : Automaton S K) (p q : ℝ) (a : Fin K)
    (π : Fin S → ℝ) : ℝ :=
  p - statReward A (bestPlusOneEnv K p q a) π

/-- One-step Markov expectation operator on state value functions `h : Fin S → ℝ`. -/
def step (f : Fin S → Bool → Fin S) (arm : Fin S → Fin K)
    (θ : Fin K → ℝ) (h : Fin S → ℝ) (i : Fin S) : ℝ :=
  θ (arm i) * h (f i true) +
    (1 - θ (arm i)) * h (f i false)

/-- `n`-step expected cumulative state reward starting from state `i`. -/
def total (f : Fin S → Bool → Fin S) (arm : Fin S → Fin K)
    (θ : Fin K → ℝ) (r : Fin S → ℝ) : ℕ → Fin S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i =>
      r i + step f arm θ (total f arm θ r n) i

/-- Filter-limit Cesàro time-average convergence of `n`-step expected cumulative rewards from state `i`. -/
def IsCesaroLimit (A : Automaton S K) (θ : Fin K → ℝ)
    (r : Fin S → ℝ) (i : Fin S) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => total A.f A.arm θ r n i / (n : ℝ))
    atTop (𝓝 c)

/-- Cyclic successor `i ↦ (i + 1) mod K` on `Fin K`. -/
def rot (i : Fin K) : Fin K :=
  ⟨(i.val + 1) % K,
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

/-- Operational `K`-state, `K`-armed cyclic Win-Stay Lose-Shift automaton (`f i true = i`, `f i false = rot i`). -/
def cyclicWSLS (K : ℕ) : Automaton K K where
  f i b := if b then i else rot i
  arm i := i

/-- Stationary normalization denominator `(1 - q) + (K - 1)(1 - p)` for `cyclicWSLS K`. -/
def wsDen (K : ℕ) (p q : ℝ) : ℝ :=
  (1 - q) + ((K : ℝ) - 1) * (1 - p)

/-- Exact stationary regret `(p - q) * (K - 1)(1 - p) / ((1 - q) + (K - 1)(1 - p))` of `cyclicWSLS K`. -/
def cyclicLoss (K : ℕ) (p q : ℝ) : ℝ :=
  (p - q) * (((K : ℝ) - 1) * (1 - p) / wsDen K p q)

/-- Exact stationary state distribution of `cyclicWSLS K` when arm `a` has mean `p` and others have mean `q`. -/
def π_wsls (K : ℕ) (p q : ℝ) (a i : Fin K) : ℝ :=
  (if i = a then 1 - q else 1 - p) / wsDen K p q

/-- Cyclic Poisson height potential centered at optimal arm `a`. -/
def height (a i : Fin K) : ℝ :=
  (i.val : ℝ) - if a.val < i.val then (K : ℝ) else 0

/-- Cover–Hellman single-step likelihood-ratio factor `γ(p, q) = p(1 - q) / (q(1 - p))`. -/
def gamma (p q : ℝ) : ℝ := p * (1 - q) / (q * (1 - p))

/-- Absorbing 2-state, 2-armed deterministic automaton (`f i _ = i`, `arm i = i`). -/
def frozen : Automaton 2 2 where
  f i _ := i
  arm i := i

/-- Point-mass state distribution concentrated on state `a : Fin 2`. -/
def point (a i : Fin 2) : ℝ := if i = a then 1 else 0

/-- Unconditional worst-arm stationary regret floor `z` across all `2`-state, `2`-armed automata
and all pairs of stationary distributions `(π₀, π₁)` without ergodicity/unichain restrictions. -/
def UniversalStationaryFloor (p q z : ℝ) : Prop :=
  ∀ (A : Automaton 2 2) (π₀ π₁ : Fin 2 → ℝ),
    IsStationary A (bestPlusOneEnv 2 p q 0) π₀ →
    IsStationary A (bestPlusOneEnv 2 p q 1) π₁ →
    z ≤ max (statRegret A p q 0 π₀) (statRegret A p q 1 π₁)

/-- Weighted `L`-stage checkpoint series `∑_{k < L} a_k p^k / Y^(k + 1)`. -/
def myA (a : ℕ → ℝ) (p Y : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, a k * (p ^ k / Y ^ (k + 1))

/-- Unweighted `L`-stage checkpoint total occupancy `∑_{k < L} p^k / Y^(k + 1)`. -/
def my (p Y : ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range L, p ^ k / Y ^ (k + 1)

/-- Sub-Markov transition kernel of an `L`-rung checkpoint block with self-retention `1 - Y`
and forward promotion probability `p`. -/
def ckKernel (p Y : ℝ) (i j : ℕ) : ℝ :=
  (if j = i then 1 - Y else 0) + (if j = i + 1 then p else 0)

/-- Green occupancy balance equation `ν = δ₀ + ν · ckKernel` across rungs `j < L` under unit entry
flux at rung `0`. -/
def IsCheckpointOccupancy (p Y : ℝ) (L : ℕ) (ν : ℕ → ℝ) : Prop :=
  ∀ j < L, ν j = (if j = 0 then 1 else 0) +
    ∑ i ∈ Finset.range L, ν i * ckKernel p Y i j

/-- Closed-form rung occupancy `p^k / Y^(k + 1)` of the checkpoint block. -/
def ckOcc (p Y : ℝ) (k : ℕ) : ℝ := p ^ k / Y ^ (k + 1)


/-- **Poisson–Cesàro Ergodic Bridge for `S`-State, `K`-Armed Deterministic Bandit Automata**:
(1) under any stationary distribution `IsStationary A θ π`, the `π`-weighted `n`-step Cesàro reward
equals `statReward A θ π` identically at every finite horizon `n ≥ 1`; and
(2) any solution `(c, h)` to the discrete Poisson equation `c + h(i) = r(i) + (P_θ h)(i)` forces
universal Cesàro convergence `IsCesaroLimit A θ r i c` and limit uniqueness from every initial
state `i : Fin S`, as well as stationary expectation identity `∑_i π_i r_i = c`. -/
theorem poisson_cesaro_and_stationary_ergodic_bridge
    (A : Automaton S K) (θ : Fin K → ℝ)
    (hθ : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1) :
    (∀ π, IsStationary A θ π → ∀ n : ℕ, 1 ≤ n →
      (∑ i, π i * (total A.f A.arm θ
        (fun s => θ (A.arm s)) n i / (n : ℝ))) =
        statReward A θ π) ∧
    (∀ (r h : Fin S → ℝ) (c : ℝ),
      (∀ i, c + h i = r i + step A.f A.arm θ h i) →
      (∀ i, IsCesaroLimit A θ r i c ∧
        ∀ d, IsCesaroLimit A θ r i d → d = c) ∧
      ∀ π, IsStationary A θ π → (∑ i, π i * r i) = c) := by
  sorry

/-- **Exact `K`-Armed Cyclic Win-Stay Lose-Shift Stationary Regret & Universal Cesàro Convergence**:
for every `K ≥ 2`, optimal arm `a : Fin K`, and `0 < q < p < 1`, the explicit `K`-state automaton
`cyclicWSLS K` admits stationary distribution `π_wsls K p q a` under `bestPlusOneEnv K p q a`,
incurs exact stationary regret `cyclicLoss K p q`, satisfies the discrete Poisson equation with an
explicit cyclic potential `h`, and converges in Cesàro mean to `p - cyclicLoss K p q` from every
initial state `i : Fin K`. -/
theorem k_armed_cyclic_wsls_automaton_exact_stationary_regret
    (hk : 2 ≤ K) (p q : ℝ) (a : Fin K)
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let A := cyclicWSLS K
    let θ := bestPlusOneEnv K p q a
    let π := π_wsls K p q a
    let r := fun i => θ (A.arm i)
    let c := p - cyclicLoss K p q
    IsStationary A θ π ∧
    statRegret A p q a π = cyclicLoss K p q ∧
    (∃ h, ∀ i, c + h i = r i + step A.f A.arm θ h i) ∧
    (∀ i, IsCesaroLimit A θ r i c) ∧
    (∀ i, A.arm i = i ∧ A.f i true = i ∧ A.f i false = rot i) := by
  sorry

/-- **Universal Single-Step Transition-Kernel Likelihood-Ratio Sandwich**: across all arm-mean
profiles `θ, θ' ∈ [q, p]^K` (`0 < q ≤ p < 1`), every transition entry `transProb A θ i j` of any
deterministic `S`-state, `K`-armed automaton is sandwiched between `min(q/p, (1-p)/(1-q))` and
`gamma p q = p(1-q)/(q(1-p))` times `transProb A θ' i j`, with equality whenever `θ` and `θ'` agree
on the pulled arm `A.arm i`. -/
theorem universal_kernel_comparison
    (A : Automaton S K) (p q : ℝ)
    (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1)
    (θ θ' : Fin K → ℝ)
    (hθ : ∀ a, q ≤ θ a ∧ θ a ≤ p)
    (hθ' : ∀ a, q ≤ θ' a ∧ θ' a ≤ p)
    (i j : Fin S) :
    min (q / p) ((1 - p) / (1 - q)) * transProb A θ i j ≤
      transProb A θ' i j ∧
    transProb A θ i j ≤ gamma p q * transProb A θ' i j ∧
    (θ (A.arm i) = θ' (A.arm i) →
      transProb A θ i j = transProb A θ' i j) := by
  sorry

/-- **Multichain Stationary Converse Obstruction**: without an ergodicity/unichain restriction on
`Automaton 2 2`, there exists an explicit 2-state, 2-armed deterministic automaton admitting
stationary distributions under both 2-armed environments `a = 0` and `a = 1` with zero worst-arm
stationary regret, refuting `UniversalStationaryFloor p q z` for `cyclicLoss 2 p q`,
`(p - q) / (1 + gamma p q)`, and `(p - q) / (1 + √(gamma p q))` across all `0 < q < p < 1`. -/
theorem two_state_and_chain_automaton_unconditional_minimax_converse_refuted
    (p q : ℝ) (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    (∃ (A : Automaton 2 2) (π₀ π₁ : Fin 2 → ℝ),
      IsStationary A (bestPlusOneEnv 2 p q 0) π₀ ∧
      IsStationary A (bestPlusOneEnv 2 p q 1) π₁ ∧
      max (statRegret A p q 0 π₀)
        (statRegret A p q 1 π₁) = 0) ∧
    ¬ UniversalStationaryFloor p q (cyclicLoss 2 p q) ∧
    ¬ UniversalStationaryFloor p q ((p - q) / (1 + gamma p q)) ∧
    ¬ UniversalStationaryFloor p q
      ((p - q) / (1 + Real.sqrt (gamma p q))) := by
  sorry

/-- **Exact `L`-Rung Checkpoint Automaton Green Occupancy & Two-Regime Exponential Sandwich**:
for every `p > 0`, `Y > 0`, `p ≠ Y`, and `L ≥ 1`, `ckOcc p Y` uniquely solves the `L`-rung
checkpoint balance system `IsCheckpointOccupancy p Y L ν`, its total block occupancy equals
`my p Y L`, obeys the sharp two-regime exponential sandwich
`max(1, p/Y)^(L-1) / Y ≤ ∑_{j < L} ν j ≤ max(1, p/Y)^L / |p - Y|`, and attains the lower bound at
an explicit rung `j < L` (`j = 0` when `p < Y`, `j = L - 1` when `Y < p`). -/
theorem checkpoint_occupancy_theorem {p Y : ℝ}
    (hp : 0 < p) (hY : 0 < Y) (hpY : p ≠ Y)
    {L : ℕ} (hL : 1 ≤ L) :
    IsCheckpointOccupancy p Y L (ckOcc p Y) ∧
    (∀ ν, IsCheckpointOccupancy p Y L ν → ∀ j < L, ν j = ckOcc p Y j) ∧
    (∀ ν, IsCheckpointOccupancy p Y L ν →
      ∑ j ∈ Finset.range L, ν j = my p Y L ∧
      max 1 (p / Y) ^ (L - 1) / Y ≤ ∑ j ∈ Finset.range L, ν j ∧
      ∑ j ∈ Finset.range L, ν j ≤ max 1 (p / Y) ^ L / |p - Y| ∧
      ∃ j < L, ν j = max 1 (p / Y) ^ (L - 1) / Y) := by
  sorry

end CoverHellmanBanditSquareKArmed

end
