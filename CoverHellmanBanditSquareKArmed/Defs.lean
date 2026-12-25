module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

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

end CoverHellmanBanditSquareKArmed

end
