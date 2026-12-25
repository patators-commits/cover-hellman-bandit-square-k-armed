module

public import CoverHellmanBanditSquareKArmed.Defs
public import CoverHellmanBanditSquareKArmed.CoreSquare
public import CoverHellmanBanditSquareKArmed.CoreGateway

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped BigOperators

namespace CoverHellmanBanditSquareKArmed

variable {S K : ℕ}






theorem reward_state (A : Automaton S K) (θ : Fin K → ℝ)
    (π : Fin S → ℝ) :
    statReward A θ π = ∑ i, π i * θ (A.arm i) := by
  unfold statReward armMass
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem step_dual (A : Automaton S K) (θ : Fin K → ℝ)
    (π h : Fin S → ℝ) :
    (∑ i, π i * step A.f A.arm θ h i) =
    ∑ j, (∑ i, π i * transProb A θ i j) * h j := by
  have e (i : Fin S) :
      step A.f A.arm θ h i =
        ∑ j, transProb A θ i j * h j := by
    simp [step, transProb, add_mul, Finset.sum_add_distrib, ite_mul]
  simp_rw [e, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem stationary_step {A : Automaton S K} {θ : Fin K → ℝ}
    {π : Fin S → ℝ} (hs : IsStationary A θ π)
    (h : Fin S → ℝ) :
    (∑ i, π i * step A.f A.arm θ h i) = ∑ i, π i * h i := by
  rw [step_dual]
  simp_rw [hs.2.2]

theorem balance_of_test {A : Automaton S K} {θ : Fin K → ℝ}
    {π : Fin S → ℝ}
    (ht : ∀ h : Fin S → ℝ,
      (∑ i, π i * step A.f A.arm θ h i) = ∑ i, π i * h i)
    (j : Fin S) :
    (∑ i, π i * transProb A θ i j) = π j := by
  have e := ht (fun k => if k = j then 1 else 0)
  rw [step_dual] at e
  simpa [mul_ite] using e

theorem sumDivR {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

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
  constructor
  · intro π hs n hn
    let r : Fin S → ℝ := fun s => θ (A.arm s)
    have e (m : ℕ) :
        (∑ i, π i * total A.f A.arm θ r m i) =
          (m : ℝ) * ∑ i, π i * r i := by
      induction m with
      | zero => simp [total]
      | succ m ih =>
        simp only [total, mul_add, Finset.sum_add_distrib]
        rw [stationary_step hs, ih]
        push_cast
        ring
    have hn' : (n : ℝ) ≠ 0 := by positivity
    change (∑ i, π i * (total A.f A.arm θ r n i / (n : ℝ))) = _
    simp_rw [← mul_div_assoc]
    rw [← sumDivR, div_eq_iff hn', e, reward_state]
    exact mul_comm _ _
  · intro r h c hp
    constructor
    · let B : ℝ := ∑ i, |h i|
      have hb (i : Fin S) : |h i| ≤ B :=
        Finset.single_le_sum (fun j _ => abs_nonneg (h j))
          (Finset.mem_univ i)
      have bd (n : ℕ) (i : Fin S) :
          |total A.f A.arm θ r n i - (n : ℝ) * c - h i| ≤ B := by
        induction n generalizing i with
        | zero => simpa [total] using hb i
        | succ n ih =>
          let t := θ (A.arm i)
          let x := total A.f A.arm θ r n (A.f i true) -
            (n : ℝ) * c - h (A.f i true)
          let y := total A.f A.arm θ r n (A.f i false) -
            (n : ℝ) * c - h (A.f i false)
          have ht : 0 ≤ t := (hθ (A.arm i)).1
          have hu : 0 ≤ 1 - t := sub_nonneg.mpr (hθ (A.arm i)).2
          have hx : -B ≤ x ∧ x ≤ B :=
            abs_le.mp (ih (A.f i true))
          have hy : -B ≤ y ∧ y ≤ B :=
            abs_le.mp (ih (A.f i false))
          have e :
              total A.f A.arm θ r (n + 1) i -
                ((n + 1 : ℕ) : ℝ) * c - h i =
                t * x + (1 - t) * y := by
            have hi := hp i
            unfold step at hi
            dsimp [t, x, y, total, step]
            push_cast
            linear_combination -hi
          rw [e, abs_le]
          constructor
          · nlinarith only [mul_le_mul_of_nonneg_left hx.1 ht,
              mul_le_mul_of_nonneg_left hy.1 hu]
          · nlinarith only [mul_le_mul_of_nonneg_left hx.2 ht,
              mul_le_mul_of_nonneg_left hy.2 hu]
      intro i
      have lim : IsCesaroLimit A θ r i c := by
        unfold IsCesaroLimit
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hz :
            Tendsto (fun n : ℕ => (B + B) / (n : ℝ))
              atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine squeeze_zero' (Eventually.of_forall
          (fun _ => norm_nonneg _)) ?_ hz
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
        have hn' : 0 < (n : ℝ) := by positivity
        have he :
            total A.f A.arm θ r n i / (n : ℝ) - c =
            (total A.f A.arm θ r n i - (n : ℝ) * c) / (n : ℝ) := by
          field_simp
          <;> ring
        rw [Real.norm_eq_abs, he, abs_div, abs_of_pos hn']
        apply div_le_div_of_nonneg_right _ hn'.le
        calc
          |total A.f A.arm θ r n i - (n : ℝ) * c| =
              |(total A.f A.arm θ r n i - (n : ℝ) * c - h i) + h i| := by
                rw [sub_add_cancel]
          _ ≤ |total A.f A.arm θ r n i - (n : ℝ) * c - h i| +
              |h i| := abs_add_le _ _
          _ ≤ B + B := add_le_add (bd n i) (hb i)
      exact ⟨lim, fun d hd => tendsto_nhds_unique hd lim⟩
    · intro π hs
      have e := stationary_step hs h
      have eh : step A.f A.arm θ h =
          fun i => c + h i - r i := by
        funext i
        linarith [hp i]
      rw [eh] at e
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hs.2.1, one_mul] at e
      linarith

/- Cyclic WSLS. -/

theorem rot_val (i : Fin K) :
    (rot i).val = if i.val + 1 < K then i.val + 1 else 0 := by
  change (i.val + 1) % K = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show i.val + 1 = K by omega, Nat.mod_self]

theorem rot_injective : Function.Injective (@rot K) := by
  intro i j h
  have e := congrArg Fin.val h
  rw [rot_val, rot_val] at e
  apply Fin.ext
  split_ifs at e <;> omega

theorem height_diff (a i : Fin K) :
    height a (rot i) - height a i =
      if i = a then 1 - (K : ℝ) else 1 := by
  unfold height
  rw [rot_val]
  by_cases hi : i.val + 1 < K
  · rw [if_pos hi]
    by_cases h : i = a
    · subst a
      simp
      <;> ring
    · have hne : i.val ≠ a.val := fun e => h (Fin.ext e)
      have he : a.val < i.val + 1 ↔ a.val < i.val := by omega
      rw [if_neg h]
      simp only [he, Nat.cast_add, Nat.cast_one]
      ring
  · rw [if_neg hi]
    have hk : K = i.val + 1 := by omega
    have hk' : (K : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hk
    by_cases h : i = a
    · subst a
      simp [hk']
      <;> ring
    · have hne : i.val ≠ a.val := fun e => h (Fin.ext e)
      have ha : a.val < i.val := by omega
      simp [h, ha, hk']
      <;> ring

theorem sum_pick (a : Fin K) (x y : ℝ) :
    (∑ i : Fin K, if i = a then x else y) =
      x + ((K : ℝ) - 1) * y := by
  have e (i : Fin K) :
      (if i = a then x else y) =
        (if i = a then x - y else 0) + y := by
    split <;> ring
  simp_rw [e]
  simp [Finset.sum_add_distrib]
  <;> ring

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
  let A := cyclicWSLS K
  let θ := bestPlusOneEnv K p q a
  let π := π_wsls K p q a
  let r := fun i => θ (A.arm i)
  let c := p - cyclicLoss K p q
  let h := fun i => (p - q) / wsDen K p q * height a i
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hk
  have hx : 0 < 1 - p := by linarith
  have hy : 0 < 1 - q := by linarith
  have hd : 0 < wsDen K p q := by
    unfold wsDen
    exact add_pos_of_pos_of_nonneg hy
      (mul_nonneg (by linarith : (0 : ℝ) ≤ (K : ℝ) - 1) hx.le)
  have hθ (i : Fin K) : 0 ≤ θ i ∧ θ i ≤ 1 := by
    dsimp [θ, bestPlusOneEnv]
    split <;> constructor <;> linarith
  have hs : IsStationary A θ π := by
    refine ⟨?_, ?_, balance_of_test ?_⟩
    · intro i
      unfold π π_wsls
      exact div_nonneg (by split <;> linarith) hd.le
    · unfold π π_wsls
      rw [← sumDivR, sum_pick]
      exact div_self hd.ne'
    · intro v
      have ef (i : Fin K) :
          π i * step A.f A.arm θ v i =
          π i * v i + ((1 - p) * (1 - q) / wsDen K p q) *
            (v (rot i) - v i) := by
        dsimp [π, π_wsls, A, cyclicWSLS, step, θ, bestPlusOneEnv]
        split <;> ring
      let E : Fin K ≃ Fin K :=
        Equiv.ofBijective rot
          ⟨rot_injective,
            Finite.injective_iff_surjective.mp rot_injective⟩
      have er : (∑ i, v (rot i)) = ∑ i, v i :=
        Equiv.sum_comp E v
      simp_rw [ef]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, er, sub_self, mul_zero, add_zero]
  have he (i : Fin K) :
      (1 - θ i) * (h (rot i) - h i) = c - θ i := by
    dsimp only [h, c, θ, cyclicLoss, bestPlusOneEnv]
    rw [← mul_sub, height_diff]
    unfold wsDen at hd ⊢
    split <;> field_simp [hd.ne'] <;> ring
  have hpz (i : Fin K) :
      c + h i = r i + step A.f A.arm θ h i := by
    change c + h i = θ i +
      (θ i * h i + (1 - θ i) * h (rot i))
    linear_combination -(he i)
  have bridge :=
    (poisson_cesaro_and_stationary_ergodic_bridge A θ hθ).2 r h c hpz
  have hr : statReward A θ π = c := by
    rw [reward_state]
    exact bridge.2 π hs
  refine ⟨hs, ?_, ⟨h, hpz⟩, fun i => (bridge.1 i).1, ?_⟩
  · change p - statReward A θ π = cyclicLoss K p q
    rw [hr]
    unfold c
    ring
  · intro i
    exact ⟨rfl, rfl, rfl⟩

/- Universal single-step comparison. -/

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
  let m := min (q / p) ((1 - p) / (1 - q))
  have hp' : 0 < p := lt_of_lt_of_le hq hqp
  have hx : 0 < 1 - p := by linarith
  have hy : 0 < 1 - q := by linarith
  have hm : 0 ≤ m :=
    le_min (div_nonneg hq.le hp'.le) (div_nonneg hx.le hy.le)
  obtain ⟨ha, hb⟩ := hθ (A.arm i)
  obtain ⟨hc, hd⟩ := hθ' (A.arm i)
  have et : m * θ (A.arm i) ≤ θ' (A.arm i) := by
    calc
      _ ≤ m * p := mul_le_mul_of_nonneg_left hb hm
      _ ≤ q := (le_div_iff₀ hp').mp (min_le_left _ _)
      _ ≤ _ := hc
  have ef : m * (1 - θ (A.arm i)) ≤ 1 - θ' (A.arm i) := by
    calc
      _ ≤ m * (1 - q) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      _ ≤ 1 - p := (le_div_iff₀ hy).mp (min_le_right _ _)
      _ ≤ _ := by linarith
  have gd : 0 < q * (1 - p) := mul_pos hq hx
  have hg : 0 ≤ gamma p q :=
    (div_pos (mul_pos hp' hy) gd).le
  have gt : p ≤ gamma p q * q := by
    unfold gamma
    rw [div_mul_eq_mul_div, le_div_iff₀ gd]
    nlinarith [mul_nonneg (mul_pos hp' hq).le (sub_nonneg.mpr hqp)]
  have gf : 1 - q ≤ gamma p q * (1 - p) := by
    unfold gamma
    rw [div_mul_eq_mul_div, le_div_iff₀ gd]
    nlinarith [mul_nonneg (mul_pos hy hx).le (sub_nonneg.mpr hqp)]
  have et' : θ (A.arm i) ≤ gamma p q * θ' (A.arm i) :=
    hb.trans (gt.trans (mul_le_mul_of_nonneg_left hc hg))
  have ef' : 1 - θ (A.arm i) ≤ gamma p q * (1 - θ' (A.arm i)) :=
    (show 1 - θ (A.arm i) ≤ 1 - q by linarith).trans
      (gf.trans (mul_le_mul_of_nonneg_left (by linarith) hg))
  refine ⟨?_, ?_, ?_⟩
  · change m * transProb A θ i j ≤ transProb A θ' i j
    unfold transProb
    rw [mul_add]
    apply add_le_add
    · by_cases he : A.f i true = j
      · simpa only [if_pos he] using et
      · simp only [if_neg he, mul_zero, le_refl]
    · by_cases he : A.f i false = j
      · simpa only [if_pos he] using ef
      · simp only [if_neg he, mul_zero, le_refl]
  · unfold transProb
    rw [mul_add]
    apply add_le_add
    · by_cases he : A.f i true = j
      · simpa only [if_pos he] using et'
      · simp only [if_neg he, mul_zero, le_refl]
    · by_cases he : A.f i false = j
      · simpa only [if_pos he] using ef'
      · simp only [if_neg he, mul_zero, le_refl]
  · intro e
    unfold transProb
    rw [e]

/- Exact obstruction to the proposed unconditional converse. -/

theorem frozen_stationary (θ : Fin 2 → ℝ) (a : Fin 2) :
    IsStationary frozen θ (point a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold point
    split <;> norm_num
  · simp [point]
  · intro j
    have e (i : Fin 2) :
        transProb frozen θ i j = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst j
        simp [transProb, frozen] <;> ring
      · simp [transProb, frozen, h]
    simp_rw [e]
    simp [mul_ite]

theorem frozen_regret (p q : ℝ) (a : Fin 2) :
    statRegret frozen p q a (point a) = 0 := by
  unfold statRegret
  rw [reward_state]
  simp [point, frozen, bestPlusOneEnv, ite_mul]

theorem regret_nonneg {A : Automaton S K} {p q : ℝ}
    {a : Fin K} {π : Fin S → ℝ} (hqp : q ≤ p)
    (hs : IsStationary A (bestPlusOneEnv K p q a) π) :
    0 ≤ statRegret A p q a π := by
  unfold statRegret
  rw [reward_state]
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ i, π i * p := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hs.1 i)
      unfold bestPlusOneEnv
      split
      · exact le_rfl
      · exact hqp
    _ = p := by rw [← Finset.sum_mul, hs.2.1, one_mul]

theorem sharp_unrestricted_stationary_floor
    (p q z : ℝ) (hqp : q ≤ p) :
    UniversalStationaryFloor p q z ↔ z ≤ 0 := by
  constructor
  · intro h
    have e := h frozen (point 0) (point 1)
      (frozen_stationary _ _) (frozen_stationary _ _)
    simpa only [frozen_regret, max_self] using e
  · intro hz A π₀ π₁ h₀ _
    exact hz.trans ((regret_nonneg hqp h₀).trans (le_max_left _ _))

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
  have hx : 0 < 1 - p := by linarith
  have hy : 0 < 1 - q := by linarith
  have hd : 0 < p - q := sub_pos.mpr hqp
  have hg : 0 < gamma p q :=
    div_pos (mul_pos (hq.trans hqp) hy) (mul_pos hq hx)
  have hc : 0 < cyclicLoss 2 p q := by
    unfold cyclicLoss wsDen
    norm_num
    positivity
  have hf (z : ℝ) (hz : 0 < z) :
      ¬ UniversalStationaryFloor p q z := by
    rw [sharp_unrestricted_stationary_floor p q z hqp.le]
    exact not_le.mpr hz
  refine ⟨?_, hf _ hc, hf _ (by positivity), hf _ (by positivity)⟩
  refine ⟨frozen, point 0, point 1, frozen_stationary _ _,
    frozen_stationary _ _, ?_⟩
  simp only [frozen_regret, max_self]

/- Checkpoint kernel. -/

theorem my_term_eq (p Y : ℝ) (k : ℕ) :
    p ^ k / Y ^ (k + 1) = (p / Y) ^ k / Y := by
  rw [div_pow, div_div, pow_succ]

theorem my_succ (p Y : ℝ) (L : ℕ) :
    my p Y (L + 1) = my p Y L + p ^ L / Y ^ (L + 1) := by
  unfold my
  rw [Finset.sum_range_succ]

theorem my_term_nonneg {p Y : ℝ} (hp : 0 ≤ p) (hY : 0 ≤ Y)
    (k : ℕ) : 0 ≤ p ^ k / Y ^ (k + 1) :=
  div_nonneg (pow_nonneg hp k) (pow_nonneg hY (k + 1))

theorem my_term_le {p Y : ℝ} (hp : 0 ≤ p) (hY : 0 ≤ Y)
    {k L : ℕ} (hk : k < L) :
    p ^ k / Y ^ (k + 1) ≤ my p Y L := by
  unfold my
  exact Finset.single_le_sum (fun i _ => my_term_nonneg hp hY i)
    (Finset.mem_range.mpr hk)

theorem mb_lt_div {a b c : ℝ} (hc : 0 < c) (h : a * c < b) :
    a < b / c :=
  (lt_div_iff₀ hc).mpr h

theorem my_identity {p Y : ℝ} (hY : Y ≠ 0) (L : ℕ) :
    (p - Y) * (Y ^ L * my p Y L) = p ^ L - Y ^ L := by
  induction L with
  | zero => simp [my]
  | succ n ih =>
    have hc : Y ^ (n + 1) * (p ^ n / Y ^ (n + 1)) = p ^ n := by
      rw [div_eq_mul_inv, mul_comm (p ^ n), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hY), one_mul]
    rw [my_succ]
    rw [pow_succ Y n] at hc ⊢
    rw [pow_succ p n]
    linear_combination Y * ih + (p - Y) * hc

theorem my_closed_ne {p Y : ℝ} (hY : Y ≠ 0) (hpY : p ≠ Y)
    (L : ℕ) :
    my p Y L = ((p / Y) ^ L - 1) / (p - Y) := by
  have hd : p - Y ≠ 0 := sub_ne_zero.mpr hpY
  have hYL : Y ^ L ≠ 0 := pow_ne_zero L hY
  rw [eq_div_iff hd, div_pow, eq_sub_iff_add_eq, eq_div_iff hYL]
  linear_combination my_identity (p := p) hY L

theorem my_closed_eq {Y : ℝ} (hY : Y ≠ 0) (L : ℕ) :
    my Y Y L = (L : ℝ) / Y := by
  induction L with
  | zero => simp [my]
  | succ n ih =>
    rw [my_succ, ih, my_term_eq Y Y n, div_self hY, one_pow]
    push_cast
    ring

theorem checkpoint_sandwich_gt {p Y : ℝ} (hY : 0 < Y)
    (hpY : Y < p) {L : ℕ} (hL : 1 ≤ L) :
    max 1 (p / Y) ^ (L - 1) / Y ≤ my p Y L ∧
      my p Y L ≤ (p / Y) ^ L / (p - Y) := by
  have hp := lt_trans hY hpY
  have hm := max_eq_right ((one_lt_div hY).mpr hpY).le
  constructor
  · rw [hm, ← my_term_eq p Y (L - 1)]
    exact my_term_le hp.le hY.le (by omega)
  · have hd : 0 < p - Y := sub_pos.mpr hpY
    rw [my_closed_ne hY.ne' hpY.ne' L]
    exact div_le_div_of_nonneg_right (by linarith) hd.le

theorem checkpoint_sandwich_lt {p Y : ℝ} (hp : 0 < p)
    (hpY : p < Y) {L : ℕ} (hL : 1 ≤ L) :
    max 1 (p / Y) ^ (L - 1) / Y ≤ my p Y L ∧
      my p Y L < 1 / (Y - p) := by
  have hY := lt_trans hp hpY
  have hm := max_eq_left ((div_lt_one hY).mpr hpY).le
  constructor
  · have h0 := my_term_le hp.le hY.le (show 0 < L by omega)
    rw [hm, one_pow]
    simpa using h0
  · have hd : 0 < Y - p := sub_pos.mpr hpY
    have hyL := pow_pos hY L
    have hpL := pow_pos hp L
    have key : my p Y L * (Y - p) * Y ^ L = Y ^ L - p ^ L := by
      linear_combination (-1 : ℝ) * my_identity (p := p) hY.ne' L
    apply mb_lt_div hd
    by_contra h
    have hm : (1 : ℝ) ≤ my p Y L * (Y - p) :=
      le_of_not_gt h
    have hm' := mul_le_mul_of_nonneg_right hm hyL.le
    rw [one_mul, key] at hm'
    exact (not_le_of_gt (sub_lt_self (Y ^ L) hpL)) hm'

theorem checkpoint_exponent_sandwich {p Y : ℝ}
    (hp : 0 < p) (hY : 0 < Y) (hpY : p ≠ Y)
    {L : ℕ} (hL : 1 ≤ L) :
    max 1 (p / Y) ^ (L - 1) / Y ≤ my p Y L ∧
    my p Y L ≤ max 1 (p / Y) ^ L / |p - Y| := by
  rcases lt_trichotomy p Y with h | h | h
  · obtain ⟨hl, hu⟩ := checkpoint_sandwich_lt hp h hL
    refine ⟨hl, ?_⟩
    rw [max_eq_left ((div_lt_one hY).mpr h).le, one_pow,
      abs_of_neg (sub_neg.mpr h), neg_sub]
    exact hu.le
  · exact (hpY h).elim
  · obtain ⟨hl, hu⟩ := checkpoint_sandwich_gt hY h hL
    refine ⟨hl, ?_⟩
    rw [max_eq_right ((one_lt_div hY).mpr h).le,
      abs_of_pos (sub_pos.mpr h)]
    exact hu

/- Automaton-level checkpoint occupancy (Green kernel of the checkpoint chain). -/

theorem ck_sum (p Y : ℝ) (L : ℕ) (ν : ℕ → ℝ) {j : ℕ} (hj : j < L) :
    ∑ i ∈ Finset.range L, ν i * ckKernel p Y i j =
      (1 - Y) * ν j + (if j = 0 then 0 else p * ν (j - 1)) := by
  have h1 : ∑ i ∈ Finset.range L, ν i * (if j = i then 1 - Y else 0) =
      (1 - Y) * ν j := by
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]; ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hj) h
  have h2 : ∑ i ∈ Finset.range L, ν i * (if j = i + 1 then p else 0) =
      (if j = 0 then 0 else p * ν (j - 1)) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [if_pos h0]
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg (show ¬ (j = i + 1) by omega), mul_zero]
    · rw [if_neg (show ¬ (j = 0) by omega), Finset.sum_eq_single (j - 1)]
      · rw [if_pos (show j = j - 1 + 1 by omega)]; ring
      · intro b _ hb
        rw [if_neg (show ¬ (j = b + 1) by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (show j - 1 < L by omega)) h
  unfold ckKernel
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]

theorem ckOcc_zero_mul {p Y : ℝ} (hY : Y ≠ 0) : ckOcc p Y 0 * Y = 1 := by
  unfold ckOcc
  rw [pow_zero, zero_add, pow_one, one_div, inv_mul_cancel₀ hY]

theorem ckOcc_succ_mul {p Y : ℝ} (hY : Y ≠ 0) (m : ℕ) :
    ckOcc p Y (m + 1) * Y = p * ckOcc p Y m := by
  unfold ckOcc
  rw [pow_succ Y (m + 1), pow_succ p m, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hY]
  ring

theorem ckOcc_is_occupancy {p Y : ℝ} (hY : Y ≠ 0) (L : ℕ) :
    IsCheckpointOccupancy p Y L (ckOcc p Y) := by
  intro j hj
  rw [ck_sum p Y L (ckOcc p Y) hj]
  rcases j with _ | m
  · rw [if_pos rfl, if_pos rfl]
    linear_combination ckOcc_zero_mul (p := p) hY
  · rw [if_neg (show m + 1 ≠ 0 by omega), if_neg (show m + 1 ≠ 0 by omega),
      Nat.add_sub_cancel]
    linear_combination ckOcc_succ_mul (p := p) hY m

theorem occupancy_unique {p Y : ℝ} (hY : Y ≠ 0) {L : ℕ} {ν : ℕ → ℝ}
    (hν : IsCheckpointOccupancy p Y L ν) :
    ∀ j < L, ν j = ckOcc p Y j := by
  intro j
  induction j with
  | zero =>
    intro hj
    have e := hν 0 hj
    rw [ck_sum p Y L ν hj, if_pos rfl, if_pos rfl] at e
    apply mul_left_cancel₀ hY
    linear_combination e - ckOcc_zero_mul (p := p) hY
  | succ m ih =>
    intro hj
    have e := hν (m + 1) hj
    rw [ck_sum p Y L ν hj, if_neg (show m + 1 ≠ 0 by omega),
      if_neg (show m + 1 ≠ 0 by omega), Nat.add_sub_cancel,
      ih (by omega)] at e
    apply mul_left_cancel₀ hY
    linear_combination e - ckOcc_succ_mul (p := p) hY m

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
  refine ⟨ckOcc_is_occupancy hY.ne' L,
    fun ν hν => occupancy_unique hY.ne' hν, ?_⟩
  intro ν hν
  have hu := occupancy_unique hY.ne' hν
  have hs : ∑ j ∈ Finset.range L, ν j = my p Y L := by
    rw [Finset.sum_congr rfl (fun j hj => hu j (Finset.mem_range.mp hj))]
    rfl
  obtain ⟨hl, hr⟩ := checkpoint_exponent_sandwich hp hY hpY hL
  refine ⟨hs, hs ▸ hl, hs ▸ hr, ?_⟩
  rcases lt_or_gt_of_ne hpY with h | h
  · refine ⟨0, by omega, ?_⟩
    rw [hu 0 (by omega), max_eq_left ((div_lt_one hY).mpr h).le, one_pow]
    unfold ckOcc
    rw [pow_zero, zero_add, pow_one]
  · refine ⟨L - 1, by omega, ?_⟩
    rw [hu (L - 1) (by omega), max_eq_right ((one_lt_div hY).mpr h).le]
    unfold ckOcc
    exact my_term_eq p Y (L - 1)


end CoverHellmanBanditSquareKArmed

end
