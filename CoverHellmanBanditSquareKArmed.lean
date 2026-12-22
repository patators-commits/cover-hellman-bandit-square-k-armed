module

public import CoverHellmanBanditSquareKArmed.Defs
public import CoverHellmanBanditSquareKArmed.CoreSquare
public import CoverHellmanBanditSquareKArmed.CoreGateway

@[expose] public section

namespace CoverHellmanBanditSquareKArmed

open Finset
open scoped BigOperators

private lemma total_eq_core {S K : ℕ} (f : Fin S → Bool → Fin S) (e : Fin S → Fin K)
    (s₀ : Fin S) (θ : Fin K → ℝ) (r : Fin S → ℝ) (n : ℕ) :
    total f e θ r n = CoreSquare.total ⟨f, e, s₀⟩ θ r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      funext i
      show r i + step f e θ (total f e θ r n) i =
        r i + CoreSquare.step ⟨f, e, s₀⟩ θ (CoreSquare.total ⟨f, e, s₀⟩ θ r n) i
      rw [ih]
      rfl

theorem poisson_implies_unique_cesaro_limit {S K : ℕ}
    (f : Fin S → Bool → Fin S) (e : Fin S → Fin K)
    (θ : Fin K → ℝ) (r g : Fin S → ℝ)
    (hv : ∀ a, 0 ≤ θ a ∧ θ a ≤ 1)
    (hharm : ∀ i, g i = step f e θ g i)
    (hpois : ∃ h : Fin S → ℝ, ∀ i, g i + h i = r i + step f e θ h i) :
    IsCesaroLimit f e θ r g ∧
    ∀ g' : Fin S → ℝ, IsCesaroLimit f e θ r g' → g' = g := by
  cases S with
  | zero =>
      refine ⟨fun i => Fin.elim0 i, fun g' _ => ?_⟩
      funext i; exact Fin.elim0 i
  | succ S' =>
      let s₀ : Fin (S' + 1) := ⟨0, Nat.zero_lt_succ S'⟩
      let A : CoreSquare.DetAutomaton (S' + 1) K := ⟨f, e, s₀⟩
      have hgain : CoreSquare.IsCesaroGain A θ r g := ⟨hharm, hpois⟩
      have hlim := CoreSquare.poisson_implies_cesaro A θ r g hv hgain
      have hconv : ∀ g₁ : Fin (S' + 1) → ℝ,
          IsCesaroLimit f e θ r g₁ ↔ CoreSquare.IsCesaroLimit A θ r g₁ := by
        intro g₁
        unfold IsCesaroLimit CoreSquare.IsCesaroLimit
        simp_rw [total_eq_core f e s₀ θ r]
        rfl
      refine ⟨(hconv g).mpr hlim, ?_⟩
      intro g' hg'
      exact CoreSquare.cesaro_unique A θ r g' g ((hconv g').mp hg') hlim

theorem interior_square_regret_and_ht_cutoff (S : ℕ) (hS : 1 ≤ S)
    (p q u v : ℝ) (hq0 : 0 < q) (hqh : q ≤ 1 / 2) (hph : 1 / 2 ≤ p) (hp1 : p < 1) (hqp : q < p)
    (hfork : u + v < 1 → ∃ a b : ℕ, a + b ≤ S ∧
      p * (base p q) ^ a ≤ u ∧ p * (base p q) ^ b ≤ v) :
    (p - q) ^ 2 * p ^ 2 * (base p q) ^ S ≤ (regret p q u v) ^ 2 ∧
    (1 / base p q < gamma p q ↔ max q (1 - p) < p * (1 - q)) := by
  have hsq : CoreSquare.Square p q := ⟨hq0, hqh, hph, hp1, hqp⟩
  have hf : u + v < 1 → Nonempty (CoreSquare.ForkCertificate S p (CoreSquare.base p q) u v) := by
    intro huv
    obtain ⟨a, b, hab, hl, hr⟩ := hfork huv
    exact ⟨⟨a, b, hab, hl, hr⟩⟩
  exact ⟨CoreSquare.regret_square hsq hS hf, CoreSquare.ht_cutoff_criterion hsq⟩

private lemma checkpointRun_eq_core (x : ℝ) (bs : List ℕ) (d : ℝ) :
    checkpointRun x bs d = CoreSquare.checkpointRun x bs d := by
  induction bs generalizing d with
  | nil => rfl
  | cons B bs ih =>
      show checkpointRun x bs (d * checkpointFactor x B) =
        CoreSquare.checkpointRun x bs (d * CoreSquare.checkpointFactor x B)
      exact ih (d * checkpointFactor x B)

theorem modular_checkpoint_period_formula (x : ℝ) (bs : List ℕ) (d : ℝ) :
    checkpointRun x bs d = d * ((1 - x) ^ bs.length / x ^ bs.sum) := by
  rw [checkpointRun_eq_core, CoreSquare.modular_checkpoint_achievability,
      CoreSquare.checkpoint_period]

theorem symmetric_diagonal_gateway_rate_breakthrough (a b p q : ℝ)
    (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hq : 0 < q) (hdiag : p + q = 1) :
    a / 2 < gateRate a b ∧
    gateRate a b ≤ b / 2 ∧
    a * (2 * (b - a) + a) / (2 * ((b - a) + a)) = gateRate a b ∧
    (q < p ^ 2 ↔ 1 < p ^ 2 + p) := by
  have hb : 0 < b := lt_trans ha hab
  exact ⟨CoreGateway.gate_rate_strict ha hab,
         CoreGateway.gate_rate_compatible hb,
         CoreGateway.gate_rate_balance ha hab,
         CoreGateway.golden_threshold hp hq hdiag⟩

theorem k_armed_calibrated_bound_and_S_eq_K_tightness (S K : ℕ) (hK : 2 ≤ K)
    (p q : ℝ) (hq : 0 < q) (hpq : q < p) (hp : p < 1)
    (z w : Fin K → ℝ) (n : Fin K → ℕ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hbud : ∑ i, n i = S)
    (hz_nn : ∀ i, 0 ≤ z i)
    (hcmp : ∀ i, z i * (1 - w i) ≤ treeFactor p q (n i) * w i * (1 - z i)) :
    (∃ i : Fin K, Klower S K p q ≤ (p - q) * (1 - z i)) ∧
    Klower K K p q = cyclicLoss K p q := by
  let C : CoreSquare.TreeCalibration S K p q z :=
    ⟨w, n, hw_pos, hw_sum, hbud, hz_nn, hcmp⟩
  exact ⟨CoreSquare.tree_bound_K hK hq hpq hp z C,
         CoreSquare.k_armed_tight_S_eq_K hK hq hpq hp⟩

end CoverHellmanBanditSquareKArmed
