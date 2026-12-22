module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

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

end CoverHellmanBanditSquareKArmed
