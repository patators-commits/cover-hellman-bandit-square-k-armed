module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Cover–Hellman Finite-Memory Bandit Theory II: Interior-Square Dichotomy, Modular Checkpoints, Diagonal Gateway Rate, and `K`-Armed Bounds

Standalone sequel statement surface to `patators-commits/cover-hellman-deterministic-bandit`,
formalizing Poisson–Cesàro uniqueness, the straddling interior-square (`0 < q ≤ 1/2 ≤ p < 1`)
regret ceiling and `E_HT` cutoff, modular checkpoint period multiplication, the symmetric-diagonal
gateway rate `a - a²/(2b) > a/2` refuting the half-exponent conjecture, and calibrated `K`-armed
finite-memory bandit lower bounds matching `S = K` cyclic Win-Stay Lose-Shift.
-/

namespace CoverHellmanBanditSquareKArmed

open Finset
open scoped BigOperators

def step {S K : ℕ} (f : Fin S → Bool → Fin S) (e : Fin S → Fin K)
    (θ : Fin K → ℝ) (g : Fin S → ℝ) (i : Fin S) : ℝ :=
  θ (e i) * g (f i true) + (1 - θ (e i)) * g (f i false)

def total {S K : ℕ} (f : Fin S → Bool → Fin S) (e : Fin S → Fin K)
    (θ : Fin K → ℝ) (r : Fin S → ℝ) : ℕ → Fin S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i => r i + step f e θ (total f e θ r n) i

def IsCesaroLimit {S K : ℕ} (f : Fin S → Bool → Fin S) (e : Fin S → Fin K)
    (θ : Fin K → ℝ) (r g : Fin S → ℝ) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |total f e θ r n i / (n : ℝ) - g i| < ε

noncomputable def base (p q : ℝ) : ℝ := min q (1 - p)
noncomputable def gamma (p q : ℝ) : ℝ := p * (1 - q) / (q * (1 - p))
noncomputable def regret (p q u v : ℝ) : ℝ := (p - q) * ((u + v) / 2)

noncomputable def checkpointFactor (x : ℝ) (B : ℕ) : ℝ := (1 - x) / x ^ B

noncomputable def checkpointRun (x : ℝ) : List ℕ → ℝ → ℝ
  | [], d => d
  | B :: bs, d => checkpointRun x bs (d * checkpointFactor x B)

noncomputable def gateRate (a b : ℝ) : ℝ := a - a ^ 2 / (2 * b)

noncomputable def treeFactor (p q : ℝ) (n : ℕ) : ℝ := (q / p) * (gamma p q) ^ n
noncomputable def information (p q : ℝ) : ℝ := Real.log (gamma p q)
noncomputable def Kfactor (S K : ℕ) (p q : ℝ) : ℝ :=
  (q / p) * Real.exp (information p q * S / K)
noncomputable def Klower (S K : ℕ) (p q : ℝ) : ℝ :=
  (p - q) * (((K : ℝ) - 1) / ((K : ℝ) - 1 + Kfactor S K p q))
noncomputable def cyclicLoss (K : ℕ) (p q : ℝ) : ℝ :=
  (p - q) * (((K : ℝ) - 1) * (1 - p) / ((1 - q) + ((K : ℝ) - 1) * (1 - p)))


/-- Exact Poisson-equation sufficiency and uniqueness for finite-horizon Cesàro time averages of
deterministic `S`-state, `K`-armed bandit automata. -/
theorem poisson_implies_unique_cesaro_limit {S K : ℕ}
    (f : Fin S → Bool → Fin S) (e : Fin S → Fin K)
    (θ : Fin K → ℝ) (r g : Fin S → ℝ)
    (hv : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (hharm : ∀ i, g i = step f e θ g i)
    (hpois : ∃ h : Fin S → ℝ, ∀ i, g i + h i = r i + step f e θ h i) :
    IsCesaroLimit f e θ r g ∧
    ∀ g' : Fin S → ℝ, IsCesaroLimit f e θ r g' → g' = g := by
  sorry

/-- **Interior-Square Regret Ceiling & `E_HT` Cutoff (`0 < q ≤ 1/2 ≤ p < 1`)**: given Pareto fork
budgets `a + b ≤ S` when `u + v < 1`, squared bandit regret obeys
`(p - q)² p² min(q, 1 - p)^S ≤ regret(p, q, u, v)²`, and the square rate `1 / min(q, 1 - p)` falls
strictly below the passive odds ratio `γ(p, q)` if and only if `max(q, 1 - p) < p(1 - q)`. -/
theorem interior_square_regret_and_ht_cutoff (S : ℕ) (hS : 1 ≤ S)
    (p q u v : ℝ) (hq0 : 0 < q) (hqh : q ≤ 1 / 2) (hph : 1 / 2 ≤ p) (hp1 : p < 1) (hqp : q < p)
    (hfork : u + v < 1 → ∃ a b : ℕ, a + b ≤ S ∧
      p * (base p q) ^ a ≤ u ∧ p * (base p q) ^ b ≤ v) :
    (p - q) ^ 2 * p ^ 2 * (base p q) ^ S ≤ (regret p q u v) ^ 2 ∧
    (1 / base p q < gamma p q ↔ max q (1 - p) < p * (1 - q)) := by
  sorry

/-- **Modular Checkpoint Achievability Identity**: across any multi-span checkpoint schedule
`bs : List ℕ`, harmonic differences multiply by `∏_{B ∈ bs} ((1 - x)/x^B) = (1 - x)^|bs| / x^(∑ bs)`. -/
theorem modular_checkpoint_period_formula (x : ℝ) (bs : List ℕ) (d : ℝ) :
    checkpointRun x bs d = d * ((1 - x) ^ bs.length / x ^ bs.sum) := by
  sorry

/-- **Symmetric-Diagonal Gateway Rate Breakthrough (`p + q = 1`)**: for `0 < a < b`, the
deterministic gateway exponent `gateRate a b = a - a² / (2b)` strictly exceeds `a / 2` (refuting
the half-exponent conjecture `E_HT / 2` on `p + q = 1`), satisfies `gateRate a b ≤ b / 2`, and
characterizes the golden-ratio regime `q < p² ↔ 1 < p² + p` on `p + q = 1`. -/
theorem symmetric_diagonal_gateway_rate_breakthrough (a b p q : ℝ)
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q) (hdiag : p + q = 1) :
    a / 2 < gateRate a b ∧
    gateRate a b ≤ b / 2 ∧
    a * (2 * (b - a) + a) / (2 * ((b - a) + a)) = gateRate a b ∧
    (q < p ^ 2 ↔ 1 < p ^ 2 + p) := by
  sorry

/-- **`K`-Armed Finite-Memory Tree-Calibration Minimax Bound & Exact `S = K` Cyclic Tightness**:
for every `K ≥ 2` and `0 < q < p < 1`, any `S`-state tree-calibrated arm-selection profile `z`
incurs worst-arm regret at least `Klower S K p q`, which at `S = K` equals the exact cyclic
Win-Stay Lose-Shift loss `cyclicLoss K p q`. -/
theorem k_armed_calibrated_bound_and_S_eq_K_tightness (S K : ℕ) (hK : 2 ≤ K)
    (p q : ℝ) (hq : 0 < q) (hpq : q < p) (hp : p < 1)
    (z w : Fin K → ℝ) (n : Fin K → ℕ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hbud : ∑ i, n i = S)
    (hz_nn : ∀ i, 0 ≤ z i)
    (hcmp : ∀ i, z i * (1 - w i) ≤ treeFactor p q (n i) * w i * (1 - z i)) :
    (∃ i : Fin K, Klower S K p q ≤ (p - q) * (1 - z i)) ∧
    Klower K K p q = cyclicLoss K p q := by
  sorry

end CoverHellmanBanditSquareKArmed
