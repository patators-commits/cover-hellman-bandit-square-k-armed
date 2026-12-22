module

public import Mathlib

@[expose] public section

noncomputable section

open Real Filter
open scoped BigOperators Topology

namespace CoverHellmanBanditSquareKArmed.CoreGateway
/-!
  I. Автомат, вероятности переходов и чезаровский риск.

  false обозначает H₀ и руку A.
  true  обозначает H₁ и руку B.
-/

structure Machine (S : ℕ) where
  f : Fin S → Bool → Fin S
  e : Fin S → Bool
  start : Fin S

variable {S : ℕ}

def success (M : Machine S) (p q : ℝ)
    (h : Bool) (i : Fin S) : ℝ :=
  if M.e i = h then p else q

def symbolProb (M : Machine S) (p q : ℝ)
    (h : Bool) (i : Fin S) (b : Bool) : ℝ :=
  if b then success M p q h i
  else 1 - success M p q h i

def kernel (M : Machine S) (p q ε : ℝ)
    (h : Bool) (i j : Fin S) : ℝ :=
  (1 - ε) *
    (∑ b : Bool,
      if M.f i b = j then symbolProb M p q h i b else 0)
    + if j = M.start then ε else 0

def loss (M : Machine S) (p q : ℝ) (h : Bool) :
    ℕ → Fin S → ℝ
  | 0, i => if M.e i = h then 0 else 1
  | n + 1, i =>
      ∑ b : Bool,
        symbolProb M p q h i b * loss M p q h n (M.f i b)

def cesaroRisk (M : Machine S) (p q : ℝ) (n : ℕ) : ℝ :=
  (∑ t ∈ Finset.range n,
    (loss M p q false t M.start +
     loss M p q true t M.start) / 2) / (n : ℝ)

def IsRisk (M : Machine S) (p q R : ℝ) : Prop :=
  Tendsto (cesaroRisk M p q) atTop (𝓝 R)

def Stationary (P : Fin S → Fin S → ℝ)
    (w : Fin S → ℝ) : Prop :=
  ∀ j, (∑ i, w i * P i j) = w j

def ellH (p q : ℝ) : ℝ := p / q

def ellT (p q : ℝ) : ℝ := (1 - q) / (1 - p)

def randRate (p q : ℝ) : ℝ :=
  max (log (ellH p q)) (log (ellT p q))

def htRate (p q : ℝ) : ℝ :=
  (log (ellH p q) + log (ellT p q)) / 2

def psi (w₀ w₁ : Fin S → ℝ) (i : Fin S) : ℝ :=
  (log (w₀ i) + log (w₁ i)) / 2

def rho (a : ℝ) : ℝ :=
  (1 - exp (-a)) / 8

def defect (a : ℝ) : ℝ :=
  (1 - exp (-a)) ^ 2 / 16

def edgeCost (p q : ℝ) : ℝ :=
  -(log (p * q)) / 2

def saving (a d C : ℝ) : ℝ :=
  a * d / (4 * (d + 12 * C))

/-!
  II. Базовые тождества и позитивность констант.
-/

theorem symbol_nonneg
    (M : Machine S) {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (h : Bool) (i : Fin S) (b : Bool) :
    0 ≤ symbolProb M p q h i b := by
  unfold symbolProb success
  split_ifs <;> linarith

theorem diagonal_symbol_product
    (M : Machine S) {p q : ℝ}
    (hd : p + q = 1) (i : Fin S) (b : Bool) :
    symbolProb M p q false i b *
    symbolProb M p q true i b = p * q := by
  have hp : 1 - q = p := by linarith
  have hq : 1 - p = q := by linarith
  cases he : M.e i <;> cases b <;>
    simp [symbolProb, success, he, hp, hq, mul_comm]

theorem diagonal_iff
    {p q : ℝ} (hq : 0 < q)
    (hqp : q < p) (hp : p < 1) :
    ellH p q = ellT p q ↔ p + q = 1 := by
  unfold ellH ellT
  rw [div_eq_div_iff hq.ne' (by linarith : 1 - p ≠ 0)]
  constructor
  · intro h
    have hz : (p - q) * (1 - p - q) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · linarith
    · linarith
  · intro h
    have h₁ : 1 - p = q := by linarith
    have h₂ : 1 - q = p := by linarith
    simp only [h₁, h₂, mul_comm]

theorem offdiag_identity (x y : ℝ) :
    max x y = (x + y) / 2 + |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem offdiag_log_ne
    {p q : ℝ} (hq : 0 < q)
    (hqp : q < p) (hp : p < 1)
    (hd : p + q ≠ 1) :
    log (ellH p q) ≠ log (ellT p q) := by
  have h₀ : 0 < ellH p q := by
    unfold ellH
    exact div_pos (by linarith) hq
  have h₁ : 0 < ellT p q := by
    unfold ellT
    exact div_pos (by linarith) (by linarith)
  intro h
  have he := congrArg Real.exp h
  rw [Real.exp_log h₀, Real.exp_log h₁] at he
  exact hd ((diagonal_iff hq hqp hp).mp he)

theorem log_ratio_pos
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    0 < log (ellH p q) := by
  apply Real.log_pos
  unfold ellH
  exact (one_lt_div hq).mpr hqp

theorem edgeCost_pos
    {p q : ℝ} (hq : 0 < q)
    (hqp : q < p) (hp : p < 1) :
    0 < edgeCost p q := by
  have hp₀ : 0 < p := by linarith
  have hpq : p * q < 1 := by
    nlinarith [mul_pos hp₀ (show 0 < 1 - q by linarith)]
  have h := Real.log_neg (mul_pos hp₀ hq) hpq
  unfold edgeCost
  linarith

theorem rho_bounds {a : ℝ} (ha : 0 < a) :
    0 < rho a ∧ rho a < 1 / 8 := by
  have h₁ : exp (-a) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h₂ := Real.exp_pos (-a)
  unfold rho
  constructor <;> linarith

theorem defect_pos {a : ℝ} (ha : 0 < a) :
    0 < defect a := by
  have h : 0 < 1 - exp (-a) := by
    have := Real.exp_lt_one_iff.mpr
      (show -a < 0 by linarith)
    linarith
  unfold defect
  positivity

theorem defect_small {a : ℝ} (ha : 0 < a) :
    2 * defect a < a := by
  have h₁ := Real.add_one_le_exp (-a)
  have h₂ := Real.exp_pos (-a)
  have h₃ : exp (-a) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have h₄ :
      (1 - exp (-a)) ^ 2 ≤ 1 - exp (-a) := by
    nlinarith [mul_nonneg
      (show 0 ≤ 1 - exp (-a) by linarith) h₂.le]
  unfold defect
  nlinarith

theorem saving_pos
    {a d C : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hC : 0 < C) :
    0 < saving a d C := by
  unfold saving
  positivity

theorem saving_lt
    {a d C : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hC : 0 < C) :
    saving a d C < a / 4 := by
  unfold saving
  apply (div_lt_iff₀ (by positivity : 0 < 4 * (d + 12 * C))).mpr
  nlinarith [mul_pos ha hC]

/-!
  III. Стационарная стрелка и произведение весов.
-/

theorem stationary_edge_ge
    {P : Fin S → Fin S → ℝ}
    {w : Fin S → ℝ}
    (hP : ∀ i j, 0 ≤ P i j)
    (hw : ∀ i, 0 ≤ w i)
    (hs : Stationary P w)
    (i j : Fin S) :
    w i * P i j ≤ w j := by
  calc
    w i * P i j ≤ ∑ k, w k * P k j := by
      exact Finset.single_le_sum
        (f := fun k => w k * P k j)
        (fun k _ => mul_nonneg (hw k) (hP k j))
        (Finset.mem_univ i)
    _ = w j := hs j

theorem kernel_nonneg
    (M : Machine S) {p q ε : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (h : Bool) (i j : Fin S) :
    0 ≤ kernel M p q ε h i j := by
  unfold kernel
  apply add_nonneg
  · apply mul_nonneg (by linarith : 0 ≤ 1 - ε)
    apply Finset.sum_nonneg
    intro b _
    split
    · exact symbol_nonneg M hq hqp hp h i b
    · exact le_rfl
  · split <;> linarith

theorem kernel_edge
    (M : Machine S) {p q ε : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (h : Bool) (i : Fin S) (b : Bool) :
    (1 - ε) * symbolProb M p q h i b ≤
      kernel M p q ε h i (M.f i b) := by
  let F : Bool → ℝ := fun c =>
    if M.f i c = M.f i b then symbolProb M p q h i c else 0
  have hF : ∀ c, 0 ≤ F c := by
    intro c
    unfold F
    split
    · exact symbol_nonneg M hq hqp hp h i c
    · exact le_rfl
  have hs : symbolProb M p q h i b ≤ ∑ c, F c := by
    have hh := Finset.single_le_sum
      (f := F) (fun c _ => hF c) (Finset.mem_univ b)
    simpa [F] using hh
  unfold kernel
  apply le_trans
    (mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 - ε))
  change (1 - ε) * (∑ c, F c) ≤
    (1 - ε) * (∑ c, F c) +
      if M.f i b = M.start then ε else 0
  exact le_add_of_nonneg_right (by split <;> linarith)

theorem stationary_real_edge
    (M : Machine S) {p q ε : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    (h : Bool) {w : Fin S → ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hs : Stationary (kernel M p q ε h) w)
    (i : Fin S) (b : Bool) :
    w i * ((1 - ε) * symbolProb M p q h i b)
      ≤ w (M.f i b) := by
  exact le_trans
    (mul_le_mul_of_nonneg_left
      (kernel_edge M hq hqp hp he₀ he₁ h i b) (hw i))
    (stationary_edge_ge
      (kernel_nonneg M hq hqp hp he₀ he₁ h)
      hw hs i (M.f i b))

theorem diagonal_stationary_product
    (M : Machine S) {p q ε : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (hd : p + q = 1)
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1)
    {w₀ w₁ : Fin S → ℝ}
    (hw₀ : ∀ i, 0 ≤ w₀ i)
    (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hs₀ : Stationary (kernel M p q ε false) w₀)
    (hs₁ : Stationary (kernel M p q ε true) w₁)
    (i : Fin S) (b : Bool) :
    (1 - ε) ^ 2 * (p * q) * (w₀ i * w₁ i) ≤
      w₀ (M.f i b) * w₁ (M.f i b) := by
  have h₀ :=
    stationary_real_edge M hq hqp hp he₀ he₁ false hw₀ hs₀ i b
  have h₁ :=
    stationary_real_edge M hq hqp hp he₀ he₁ true hw₁ hs₁ i b
  have hn :
      0 ≤ w₁ i * ((1 - ε) * symbolProb M p q true i b) :=
    mul_nonneg (hw₁ i)
      (mul_nonneg (by linarith)
        (symbol_nonneg M hq hqp hp true i b))
  calc
    _ = (w₀ i * ((1 - ε) * symbolProb M p q false i b)) *
        (w₁ i * ((1 - ε) * symbolProb M p q true i b)) := by
          rw [← diagonal_symbol_product M hd i b]
          ring
    _ ≤ _ := mul_le_mul h₀ h₁ hn (hw₀ (M.f i b))

theorem psi_step
    {x y u v p q ε : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v)
    (hp : 0 < p) (hq : 0 < q) (he : ε < 1)
    (h : (1 - ε) ^ 2 * (p * q) * (x * y) ≤ u * v) :
    (log x + log y) / 2 - (log u + log v) / 2
      ≤ edgeCost p q - log (1 - ε) := by
  have he' : 0 < 1 - ε := by linarith
  have he₂ : 0 < (1 - ε) ^ 2 := pow_pos he' 2
  have hpq : 0 < p * q := mul_pos hp hq
  have hxy : 0 < x * y := mul_pos hx hy
  have hleft : 0 < (1 - ε) ^ 2 * (p * q) :=
    mul_pos he₂ hpq
  have hl := Real.log_le_log (mul_pos hleft hxy) h
  rw [Real.log_mul hleft.ne' hxy.ne',
      Real.log_mul he₂.ne' hpq.ne',
      Real.log_pow,
      Real.log_mul hx.ne' hy.ne',
      Real.log_mul hu.ne' hv.ne'] at hl
  norm_num at hl
  unfold edgeCost
  linarith

/-!
  IV. Концентрация на разрезе.
-/

theorem cut_concentration
    {x F A : ℝ}
    (hx : 0 < x)
    (h : (1 - x ^ 2 / 8) * F ≤
      A + (1 - x) * (F - A)) :
    (1 - x / 8) * F ≤ A := by
  by_contra hn
  have hlt : A < (1 - x / 8) * F := lt_of_not_ge hn
  have hm := mul_lt_mul_of_pos_left hlt hx
  nlinarith only [h, hm]

theorem dominant_share
    {A B F G M : ℝ}
    (_hM : 0 ≤ M) (hB : 0 ≤ B)
    (hA : A = M * B)
    (hF : F ≤ M * G) :
    B * F ≤ A * G := by
  rw [hA]
  have h := mul_le_mul_of_nonneg_left hF hB
  nlinarith only [h]

theorem rho_exp_bound (a : ℝ) :
    exp (-(a / 8)) ≤ 1 - rho a := by
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (a / 8))
    (Real.exp_pos (-(a / 8))).le
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(7 * a / 8)))
    (Real.exp_pos (-(a / 8))).le
  rw [← Real.exp_add,
      show -(a / 8) + a / 8 = 0 by ring,
      Real.exp_zero] at h₁
  rw [← Real.exp_add,
      show -(a / 8) + -(7 * a / 8) = -a by ring] at h₂
  unfold rho
  linarith

theorem rho_log_bound {a : ℝ} (_ha : 0 < a) :
    -log (1 - rho a) ≤ a / 8 := by
  have h := rho_exp_bound a
  have hl := Real.log_le_log (Real.exp_pos (-(a / 8))) h
  rw [Real.log_exp] at hl
  linarith

theorem no_jump
    {r L : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hL : 1 ≤ L) :
    r < (1 - r) ^ 2 * L := by
  have hh := mul_le_mul_of_nonneg_left hL
    (sq_nonneg (1 - r))
  have hr₂ : 0 ≤ r * r := mul_nonneg hr₀ hr₀
  nlinarith only [hh, hr₁, hr₂]

theorem no_jump_from_shares
    {r L u v w : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 8)
    (hL : 1 ≤ L)
    (hu : 1 - r ≤ u) (hv : 1 - r ≤ v)
    (hv₁ : v ≤ 1) (hw : w ≤ 1) :
    ¬ u * L * v ≤ (1 - v) * w := by
  intro h
  have h₀ : 0 ≤ 1 - r := by linarith
  have h₁ : 0 ≤ u := by linarith
  have h₂ : (1 - r) * (1 - r) ≤ u * v :=
    mul_le_mul hu hv h₀ h₁
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ L by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 1 - v by linarith)
  have h₅ := no_jump hr₀ hr₁ hL
  nlinarith

theorem regular_psi_drop
    {a X Y U V : ℝ}
    (ha : 0 < a)
    (hU : (1 - rho a) ^ 2 ≤ U)
    (hV : V ≤ 1)
    (hf : exp (2 * (X - Y)) * U = V) :
    X - Y ≤ a / 8 := by
  have hr := rho_bounds ha
  have he := rho_exp_bound a
  have he₀ := Real.exp_pos (-(a / 8))
  have hs :
      exp (-(a / 8)) * exp (-(a / 8)) ≤ U := by
    nlinarith [mul_le_mul he he he₀.le
      (show 0 ≤ 1 - rho a by linarith [hr.2])]
  have ht := mul_le_mul_of_nonneg_left hs
    (Real.exp_pos (2 * (X - Y))).le
  rw [hf, ← Real.exp_add, ← Real.exp_add] at ht
  have hle := le_trans ht hV
  have hh := Real.exp_le_one_iff.mp hle
  linarith

/-!
  V. Точная линейная оценка риска через размах.
-/

theorem risk_from_range
    {e₀ e₁ t : ℝ}
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (ht : 1 ≤ t)
    (h : (1 - e₀) * (1 - e₁) ≤ t ^ 2 * (e₀ * e₁)) :
    1 / (1 + t) ≤ (e₀ + e₁) / 2 := by
  have ht₀ : 0 ≤ t ^ 2 - 1 := by
    nlinarith
  have hd := mul_nonneg ht₀ (sq_nonneg (e₀ - e₁))
  have hprod :
      0 ≤ ((t + 1) * (e₀ + e₁) - 2) *
        ((t - 1) * (e₀ + e₁) + 2) := by
    nlinarith only [h, hd]
  have hpos : 0 < (t - 1) * (e₀ + e₁) + 2 := by
    nlinarith [mul_nonneg
      (show 0 ≤ t - 1 by linarith)
      (show 0 ≤ e₀ + e₁ by linarith)]
  have hmain :
      0 ≤ (t + 1) * (e₀ + e₁) - 2 :=
    nonneg_of_mul_nonneg_left hprod hpos
  apply (div_le_iff₀ (show 0 < 1 + t by linarith)).mpr
  nlinarith only [hmain]

theorem risk_from_likelihood_extremes
    {e₀ e₁ lo hi : ℝ}
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (he₀' : e₀ ≤ 1) (_he₁' : e₁ ≤ 1)
    (hlh : lo ≤ hi)
    (h₀ : exp (2 * lo) * (1 - e₁) ≤ e₀)
    (h₁ : exp (-(2 * hi)) * (1 - e₀) ≤ e₁) :
    1 / (1 + exp (hi - lo)) ≤ (e₀ + e₁) / 2 := by
  have ht : 1 ≤ exp (hi - lo) :=
    Real.one_le_exp_iff.mpr (by linarith)
  apply risk_from_range he₀ he₁ ht
  have hp := mul_le_mul h₀ h₁
    (mul_nonneg (Real.exp_pos (-(2 * hi))).le
      (sub_nonneg.mpr he₀')) he₀
  have hh := mul_le_mul_of_nonneg_left hp
    (sq_nonneg (exp (hi - lo)))
  have hid :
      exp (hi - lo) ^ 2 * exp (2 * lo) *
        exp (-(2 * hi)) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
        show hi - lo + (hi - lo) + 2 * lo + -(2 * hi) = 0
          by ring,
        Real.exp_zero]
  calc
    (1 - e₀) * (1 - e₁) =
        (exp (hi - lo) ^ 2 * exp (2 * lo) *
          exp (-(2 * hi))) * ((1 - e₀) * (1 - e₁)) := by
            rw [hid, one_mul]
    _ = exp (hi - lo) ^ 2 *
        (exp (2 * lo) * (1 - e₁) *
          (exp (-(2 * hi)) * (1 - e₀))) := by ring
    _ ≤ _ := hh

/-!
  VI. Простые пути и подсчёт исключительных вершин.

  U хранит исходные вершины пройденных стрелок.
  Условие i ∉ U исключает повторный расход вершины.
-/

inductive Route {S : ℕ} (M : Machine S) :
    Fin S → Fin S → Finset (Fin S) → Prop
  | nil (i : Fin S) : Route M i i ∅
  | cons {i j : Fin S} {U : Finset (Fin S)}
      (b : Bool) (fresh : i ∉ U)
      (tail : Route M (M.f i b) j U) :
      Route M i j (insert i U)

theorem route_cost
    {M : Machine S}
    {Φ price : Fin S → ℝ}
    (hedge : ∀ i b, Φ i - Φ (M.f i b) ≤ price i)
    {i j : Fin S} {U : Finset (Fin S)}
    (path : Route M i j U) :
    Φ i - Φ j ≤ ∑ v ∈ U, price v := by
  induction path with
  | nil i => simp
  | @cons i j U b fresh tail ih =>
    rw [Finset.sum_insert fresh]
    linarith [hedge i b]

theorem disjoint_route_cost
    {M : Machine S}
    {Φ price : Fin S → ℝ}
    (hedge : ∀ i b, Φ i - Φ (M.f i b) ≤ price i)
    {i j k l : Fin S} {U V : Finset (Fin S)}
    (hU : Route M i j U)
    (hV : Route M k l V)
    (hdis : Disjoint U V) :
    (Φ i - Φ j) + (Φ k - Φ l) ≤
      ∑ v ∈ U ∪ V, price v := by
  rw [Finset.sum_union hdis]
  exact add_le_add (route_cost hedge hU) (route_cost hedge hV)

theorem exceptional_card
    (bad ends : Finset (Fin S))
    (halo : Fin S → Finset (Fin S))
    (hend : ends.card ≤ 6)
    (hhalo : ∀ i ∈ bad, (halo i).card ≤ 6) :
    (ends ∪ bad.biUnion halo).card ≤ 6 * bad.card + 6 := by
  have h₁ := Finset.card_union_le ends (bad.biUnion halo)
  have h₂ :
      (bad.biUnion halo).card ≤ ∑ i ∈ bad, (halo i).card :=
    Finset.card_biUnion_le
  have h₃ :
      (∑ i ∈ bad, (halo i).card) ≤ ∑ _i ∈ bad, 6 :=
    Finset.sum_le_sum hhalo
  have h₄ : (∑ _i ∈ bad, 6 : ℕ) = bad.card * 6 := by
    simp
  omega

theorem price_budget
    (U E : Finset (Fin S))
    {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) :
    (∑ i ∈ U, (a / 8 + if i ∈ E then C else 0))
      ≤ a / 8 * (S : ℝ) + C * (E.card : ℝ) := by
  have hu : U.card ≤ S := by
    simpa using Finset.card_le_univ U
  have hf :
      (U.filter (fun i => i ∈ E)).card ≤ E.card := by
    apply Finset.card_le_card
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hu' : (U.card : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast hu
  have hf' :
      ((U.filter (fun i => i ∈ E)).card : ℝ) ≤
        (E.card : ℝ) := by
    exact_mod_cast hf
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hu'
    (show 0 ≤ a / 8 by linarith),
    mul_le_mul_of_nonneg_left hf' hC]

theorem gap_budget
    (cuts bad : Finset (Fin S))
    (g : Fin S → ℝ) {a d : ℝ}
    (ha : 0 ≤ a)
    (hsub : bad ⊆ cuts)
    (hg : ∀ i ∈ cuts,
      g i ≤ a - if i ∈ bad then d else 0) :
    (∑ i ∈ cuts, g i) ≤
      a * (S : ℝ) - d * (bad.card : ℝ) := by
  have h := Finset.sum_le_sum hg
  have hf : cuts.filter (fun i => i ∈ bad) = bad := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun hi => hi.2, fun hi => ⟨hsub hi, hi⟩⟩
  have hc : cuts.card ≤ S := by
    simpa using Finset.card_le_univ cuts
  have hc' : (cuts.card : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hf] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left hc' ha]

/-!
  VII. Алгебра замыкания для нескольких замкнутых классов.
-/

theorem geometric_mass_witness
    {x y u v W K : ℝ}
    (hrange : u - v ≤ W)
    (hx : K ≤ x + u)
    (hy : K ≤ y - v) :
    K - W / 2 ≤ max x y := by
  have hm₀ := le_max_left x y
  have hm₁ := le_max_right x y
  linarith

theorem entry_product_to_min
    {x y T : ℝ}
    (hx : x ≤ 0) (hy : y ≤ 0)
    (h : -T ≤ (x + y) / 2) :
    -2 * T ≤ min x y := by
  exact le_min (by linarith) (by linarith)

theorem nonunichain_accounting
    {a s C B BT BK X : ℝ}
    (hBK : 0 ≤ BK)
    (hbudget : BT + BK ≤ a * s / 8 + 6 * C * (B + 1))
    (hX : X ≤ a * s / 2 + 2 * BT + BK + 2 * C) :
    X ≤ 3 * a * s / 4 + 12 * C * B + 14 * C := by
  linarith

/-!
  VIII. Устранение числа плохих разрезов.

  Деления на B нет.
-/

theorem eliminate_bad_cuts
    {a d C s B X : ℝ}
    (hd : 0 < d) (hC : 0 < C)
    (h₁ : X ≤ a * s - d * B)
    (h₂ : X ≤ 3 * a * s / 4 + 12 * C * B) :
    X ≤ (a - saving a d C) * s := by
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ 12 * C by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hd.le
  have hkey : saving a d C * s ≤ a * s - X := by
    unfold saving
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀
      (show 0 < 4 * (d + 12 * C) by positivity)).mpr
    nlinarith only [h₃, h₄]
  nlinarith only [hkey]

theorem eliminate_with_log
    {a d C s B R : ℝ}
    (hd : 0 < d) (hC : 0 < C)
    (hs : 1 ≤ s)
    (h₁ : -log (2 * R) ≤ a * s - d * B)
    (h₂ : -log (2 * R) - log s ≤
      3 * a * s / 4 + 12 * C * B + 14 * C) :
    -log (2 * R) - log s - 14 * C ≤
      (a - saving a d C) * s := by
  have hlog : 0 ≤ log s := Real.log_nonneg hs
  apply eliminate_bad_cuts (B := B) hd hC
  · linarith
  · linarith

theorem absorb_polynomial
    {a g C s R : ℝ}
    (_hg : 0 < g) (hs : 0 < s) (hR : 0 < R)
    (h : -log (2 * R) - log s - 14 * C ≤
      (a - g) * s) :
    (g / 4 * exp (-14 * C)) *
      exp (-(a - g / 2) * s) ≤ R := by
  have hbase :
      exp (-14 * C) * exp (-(a - g) * s) ≤ 2 * R * s := by
    calc
      _ = exp (-14 * C + -(a - g) * s) := by
        rw [Real.exp_add]
      _ ≤ exp (log (2 * R) + log s) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = 2 * R * s := by
        rw [Real.exp_add,
            Real.exp_log (by positivity : 0 < 2 * R),
            Real.exp_log hs]
  have hlin : g / 2 * s ≤ exp (g / 2 * s) := by
    linarith [Real.add_one_le_exp (g / 2 * s)]
  have hexp :
      exp (-(a - g / 2) * s) * exp (g / 2 * s) =
        exp (-(a - g) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hlin
    (show 0 ≤ exp (-14 * C) * exp (-(a - g / 2) * s)
      by positivity)
  have hmain :
      (g / 2 * exp (-14 * C) *
        exp (-(a - g / 2) * s)) * s ≤ 2 * R * s := by
    calc
      _ = (exp (-14 * C) * exp (-(a - g / 2) * s)) *
          (g / 2 * s) := by ring
      _ ≤ (exp (-14 * C) * exp (-(a - g / 2) * s)) *
          exp (g / 2 * s) := hmul
      _ = exp (-14 * C) * exp (-(a - g) * s) := by
        rw [mul_assoc, hexp]
      _ ≤ _ := hbase
  have hh :
      g / 2 * exp (-14 * C) *
        exp (-(a - g / 2) * s) ≤ 2 * R := by
    by_contra hn
    have hlt :
        2 * R < g / 2 * exp (-14 * C) *
          exp (-(a - g / 2) * s) :=
      lt_of_not_ge hn
    exact (not_lt_of_ge hmain) (mul_lt_mul_of_pos_right hlt hs)
  linarith only [hh]

theorem diagonal_core
    {a d C s B R : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hC : 0 < C)
    (hs : 1 ≤ s) (hR : 0 < R)
    (h₁ : -log (2 * R) ≤ a * s - d * B)
    (h₂ : -log (2 * R) - log s ≤
      3 * a * s / 4 + 12 * C * B + 14 * C) :
    (saving a d C / 4 * exp (-14 * C)) *
      exp (-(a - saving a d C / 2) * s) ≤ R := by
  exact absorb_polynomial
    (saving_pos ha hd hC) (by linarith) hR
    (eliminate_with_log hd hC hs h₁ h₂)

/-!
  IX. Алгебра универсальной оценки M.

  m j — масса вершины ранга j+1.
  h — масса целевой руки в замкнутом классе.
-/

theorem class_mass_floor
    {μ h : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hh : 0 ≤ h)
    (m : ℕ → ℝ) (n : ℕ)
    (hm : ∀ j < n, m j * μ ^ (j + 1) ≤ h) :
    (1 - μ) * (h + ∑ j ∈ Finset.range n, m j) *
      μ ^ n ≤ h := by
  induction n with
  | zero =>
    simp
    nlinarith [mul_nonneg hμ hh]
  | succ n ih =>
    have hprev := ih (fun j hj => hm j (Nat.lt_succ_of_lt hj))
    have hlast := hm n (Nat.lt_succ_self n)
    have h₁ := mul_le_mul_of_nonneg_right hprev hμ
    have h₂ := mul_le_mul_of_nonneg_left hlast
      (show 0 ≤ 1 - μ by linarith)
    rw [Finset.sum_range_succ]
    rw [pow_succ] at h₂ ⊢
    nlinarith only [h₁, h₂]

theorem class_mass_lower
    {μ h : ℝ} (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hh : 0 ≤ h)
    (m : ℕ → ℝ) (n : ℕ)
    (hm : ∀ j < n, m j * μ ^ (j + 1) ≤ h)
    (htotal : 1 ≤ h + ∑ j ∈ Finset.range n, m j) :
    (1 - μ) * μ ^ n ≤ h := by
  have hb := class_mass_floor hμ hμ₁ hh m n hm
  have hmul := mul_le_mul_of_nonneg_left htotal
    (show 0 ≤ (1 - μ) * μ ^ n from
      mul_nonneg (by linarith) (pow_nonneg hμ n))
  nlinarith only [hb, hmul]

theorem two_path_cardinality
    (U V : Finset (Fin S))
    (hcommon : (U ∩ V).card ≤ 1) :
    U.card + V.card ≤ S + 1 := by
  have hu : (U ∪ V).card ≤ S := by
    simpa using Finset.card_le_univ (U ∪ V)
  have hid := Finset.card_union_add_card_inter U V
  omega

theorem M_product
    {μ h k : ℝ} {u v N : ℕ}
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hu : (1 - μ) * μ ^ u ≤ h)
    (hv : (1 - μ) * μ ^ v ≤ k)
    (hcount : u + v ≤ N) :
    (1 - μ) ^ 2 * μ ^ N ≤ h * k := by
  have h₀ : 0 ≤ 1 - μ := by linarith
  have hh : 0 ≤ h :=
    le_trans (mul_nonneg h₀ (pow_nonneg hμ u)) hu
  have hp : μ ^ N ≤ μ ^ (u + v) :=
    pow_le_pow_of_le_one hμ hμ₁ hcount
  calc
    _ ≤ (1 - μ) ^ 2 * μ ^ (u + v) :=
      mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = ((1 - μ) * μ ^ u) * ((1 - μ) * μ ^ v) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul hu hv
      (mul_nonneg h₀ (pow_nonneg hμ v)) hh

theorem M_sqrt
    {μ h k R : ℝ} {u v N : ℕ}
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1)
    (hu : (1 - μ) * μ ^ u ≤ h)
    (hv : (1 - μ) * μ ^ v ≤ k)
    (hcount : u + v ≤ N)
    (hR : (h + k) / 2 ≤ R) :
    (1 - μ) * sqrt (μ ^ N) ≤ R := by
  have h₀ : 0 ≤ 1 - μ := by linarith
  have hh : 0 ≤ h :=
    le_trans (mul_nonneg h₀ (pow_nonneg hμ u)) hu
  have hk : 0 ≤ k :=
    le_trans (mul_nonneg h₀ (pow_nonneg hμ v)) hv
  have hr : 0 ≤ R := by linarith
  have hp := M_product hμ hμ₁ hu hv hcount
  have hs := Real.sq_sqrt (pow_nonneg hμ N)
  have hsq :
      ((1 - μ) * sqrt (μ ^ N)) ^ 2 ≤ R ^ 2 := by
    rw [mul_pow, hs]
    nlinarith [sq_nonneg (h - k),
      sq_nonneg (R - (h + k) / 2),
      mul_nonneg (show 0 ≤ R - (h + k) / 2 by linarith)
        (show 0 ≤ R + (h + k) / 2 by linarith)]
  by_contra hn
  have ht : R < (1 - μ) * sqrt (μ ^ N) := lt_of_not_ge hn
  nlinarith [mul_pos
    (show 0 < (1 - μ) * sqrt (μ ^ N) - R by linarith)
    (show 0 < (1 - μ) * sqrt (μ ^ N) + R by linarith)]

/-!
  X. Поглощающие шлюзы и контрсемейство W.

  X = L^m, Y = L^k, U = p^k, z = p-q.
  V — масштабированная центральная функция Грина.
-/

def absorbRisk (X Y U z : ℝ) : ℝ :=
  (z + U * (X - 1)) /
    (z + U * (X ^ 2 - 1) + z * X ^ 2 * Y)

theorem absorb_balance
    {A B V X Y U z : ℝ}
    (hn : A + B = 1)
    (hl : V = B * (X * Y * z + U * (X - 1)))
    (hr : A * (z + U * (X - 1)) = X * V)
    (hden : 0 < z + U * (X ^ 2 - 1) + z * X ^ 2 * Y) :
    B = absorbRisk X Y U z := by
  unfold absorbRisk
  apply (eq_div_iff hden.ne').mpr
  have ha : A = 1 - B := by linarith
  rw [ha, hl] at hr
  nlinarith only [hr]

theorem absorb_upper
    {X Y U z : ℝ}
    (hX : 1 ≤ X) (hY : 0 < Y)
    (hU : 0 ≤ U) (hz : 0 < z)
    (hscale : U * X ≤ 1) :
    absorbRisk X Y U z * (X ^ 2 * Y) ≤ 1 + 1 / z := by
  have hX₂ : 0 ≤ X ^ 2 - 1 := by nlinarith
  have hD₀ :
      0 < z + U * (X ^ 2 - 1) + z * X ^ 2 * Y := by
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hz (mul_nonneg hU hX₂))
      (mul_nonneg (mul_nonneg hz.le (sq_nonneg X)) hY.le)
  have hN : z + U * (X - 1) ≤ z + 1 := by
    nlinarith
  have hD :
      z * (X ^ 2 * Y) ≤ z + U * (X ^ 2 - 1) + z * X ^ 2 * Y := by
    nlinarith [mul_nonneg hU hX₂]
  have hK : 0 ≤ 1 + 1 / z := by positivity
  unfold absorbRisk
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hD₀).mpr
  calc
    _ ≤ (z + 1) * (X ^ 2 * Y) :=
      mul_le_mul_of_nonneg_right hN
        (mul_nonneg (sq_nonneg X) hY.le)
    _ = (1 + 1 / z) * (z * (X ^ 2 * Y)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hK

theorem W_ratio
    {X Y U z : ℝ}
    (hX : 1 ≤ X) (hY : 0 < Y)
    (hU : 0 ≤ U) (hz : 0 < z)
    (hscale : U * X ≤ 1) :
    absorbRisk X Y U z * (X * Y) ≤ (1 + 1 / z) / X := by
  have h := absorb_upper hX hY hU hz hscale
  apply (le_div_iff₀ (show 0 < X by linarith)).mpr
  nlinarith only [h]

theorem W_three_fifths (m : ℕ) :
    absorbRisk ((3 / 2 : ℝ) ^ m) ((3 / 2 : ℝ) ^ m)
      ((3 / 5 : ℝ) ^ m) (1 / 5) *
      (((3 / 2 : ℝ) ^ m) * ((3 / 2 : ℝ) ^ m))
      ≤ 6 * (2 / 3 : ℝ) ^ m := by
  have hX : 1 ≤ (3 / 2 : ℝ) ^ m :=
    one_le_pow₀ (by norm_num)
  have hs :
      (3 / 5 : ℝ) ^ m * (3 / 2 : ℝ) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h := W_ratio hX
    (show 0 < (3 / 2 : ℝ) ^ m by positivity)
    (show 0 ≤ (3 / 5 : ℝ) ^ m by positivity)
    (show (0 : ℝ) < 1 / 5 by norm_num) hs
  calc
    _ ≤ (1 + 1 / (1 / 5 : ℝ)) / ((3 / 2 : ℝ) ^ m) := h
    _ = 6 * (2 / 3 : ℝ) ^ m := by
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num

theorem W_three_quarters (m : ℕ) :
    absorbRisk ((3 : ℝ) ^ m) ((3 : ℝ) ^ (4 * m))
      ((3 / 4 : ℝ) ^ (4 * m)) (1 / 2) *
      ((3 : ℝ) ^ m * (3 : ℝ) ^ (4 * m))
      ≤ 3 * (1 / 3 : ℝ) ^ m := by
  have hX : 1 ≤ (3 : ℝ) ^ m :=
    one_le_pow₀ (by norm_num)
  have hs :
      (3 / 4 : ℝ) ^ (4 * m) * (3 : ℝ) ^ m ≤ 1 := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h := W_ratio hX
    (show 0 < (3 : ℝ) ^ (4 * m) by positivity)
    (show 0 ≤ (3 / 4 : ℝ) ^ (4 * m) by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num) hs
  calc
    _ ≤ (1 + 1 / (1 / 2 : ℝ)) / ((3 : ℝ) ^ m) := h
    _ = 3 * (1 / 3 : ℝ) ^ m := by
      rw [div_eq_mul_inv, ← inv_pow]
      norm_num

/-!
  XI. Шлюзы, чётность и рациональные сертификаты V_Q.
-/

def geometric (L : ℝ) (n : ℕ) : ℝ :=
  (L ^ n - 1) / (L - 1)

def leftMass (p q : ℝ) (k : ℕ) : ℝ :=
  (1 - p ^ k) / q

def rightMass (p q : ℝ) (n k : ℕ) : ℝ :=
  (1 - q ^ k) / p * (p / q) ^ (n + k)

def gateRisk (p q : ℝ) (n k : ℕ) : ℝ :=
  let L := p / q
  let W := p ^ k / q
  let center :=
    geometric L (n / 2) +
      if n % 2 = 1 then L ^ (n / 2) / 2 else 0
  (leftMass p q k + W * center) /
    (leftMass p q k + W * geometric L n + rightMass p q n k)

def chainOdd (L : ℝ) (r : ℕ) : ℝ :=
  (L ^ (r + 1) + L ^ r - 2) /
    (2 * (L ^ (2 * r + 1) - 1))

theorem central_tie
    {x y : ℝ} (h : x = y) :
    x / 2 = (x + y) / 4 := by
  linarith

theorem gate_7_three_fifths :
    gateRisk (3 / 5) (2 / 5) 3 2 = 508 / 2641 := by
  norm_num [gateRisk, leftMass, rightMass, geometric]

theorem gate_8_three_fifths :
    gateRisk (3 / 5) (2 / 5) 4 2 = 1232 / 7955 := by
  norm_num [gateRisk, leftMass, rightMass, geometric]

theorem gate_7_three_quarters :
    gateRisk (3 / 4) (1 / 4) 3 2 = 59 / 2678 := by
  norm_num [gateRisk, leftMass, rightMass, geometric]

theorem gate_8_three_quarters :
    gateRisk (3 / 4) (1 / 4) 4 2 = 43 / 4012 := by
  norm_num [gateRisk, leftMass, rightMass, geometric]

theorem gate_beats_reflection :
    gateRisk (3 / 5) (2 / 5) 4 2 < 16 / 97 ∧
    gateRisk (3 / 4) (1 / 4) 4 2 < 1 / 82 := by
  rw [gate_8_three_fifths, gate_8_three_quarters]
  norm_num

theorem gate_10_counterexample :
    gateRisk (3 / 4) (1 / 4) 4 3 = 145 / 47044 ∧
    gateRisk (3 / 4) (1 / 4) 6 2 = 31 / 9022 ∧
    gateRisk (3 / 4) (1 / 4) 4 3 <
      gateRisk (3 / 4) (1 / 4) 6 2 := by
  norm_num [gateRisk, leftMass, rightMass, geometric]

theorem odd_chain_counterexample :
    chainOdd 3 1 = 5 / 26 ∧
    ((1 - chainOdd 3 1) / chainOdd 3 1) ^ 2 ≠ (3 : ℝ) ^ 3 := by
  norm_num [chainOdd]

theorem odd_chain_counterexample_two :
    chainOdd (3 / 2) 1 = 7 / 19 ∧
    ((1 - chainOdd (3 / 2) 1) / chainOdd (3 / 2) 1) ^ 2
      ≠ (3 / 2 : ℝ) ^ 3 := by
  norm_num [chainOdd]

theorem wsls_diagonal
    {p q : ℝ} (hq : 0 < q) (hd : p + q = 1) :
    1 / (1 + p / q) = q := by
  have he : 1 + p / q = 1 / q := by
    field_simp
    linarith
  rw [he]
  field_simp

/-!
  XII. Алгебра коридора экспонент.
-/

def gateRate (a b : ℝ) : ℝ :=
  a - a ^ 2 / (2 * b)

theorem gate_rate_strict
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a / 2 < gateRate a b := by
  have hb : 0 < b := by linarith
  have h : a ^ 2 / (2 * b) < a / 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * b)).mpr
    nlinarith [mul_pos ha (show 0 < b - a by linarith)]
  unfold gateRate
  linarith

theorem gate_rate_compatible
    {a b : ℝ} (hb : 0 < b) :
    gateRate a b ≤ b / 2 := by
  have h : a - b / 2 ≤ a ^ 2 / (2 * b) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * b)).mpr
    nlinarith [sq_nonneg (b - a)]
  unfold gateRate
  linarith

theorem gate_rate_balance
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a * (2 * (b - a) + a) /
      (2 * ((b - a) + a)) = gateRate a b := by
  have hb : 0 < b := by linarith
  unfold gateRate
  rw [show b - a + a = b by ring]
  field_simp
  ring

theorem golden_threshold
    {p q : ℝ} (_hp : 0 < p) (_hq : 0 < q)
    (hd : p + q = 1) :
    q < p ^ 2 ↔ 1 < p ^ 2 + p := by
  constructor <;> intro h <;> linarith

/-!
  XIII. Внешняя граница машинной формализации.

  Ветвь outside содержит исходную калибровочную оценку.

  Ветвь diagonal содержит две оценки регулярных разрезов
  и функции Грина с общим числом B плохих разрезов.

  Структура не содержит заключения T4, готового η,
  оптимальной экспоненты или предположения unichain.
-/

structure MarkovBridge (p q : ℝ) : Prop where
  risk_exists :
    ∀ (N : ℕ), 1 ≤ N → ∀ M : Machine N,
      ∃ R : ℝ, IsRisk M p q R ∧ 0 < R

  outside :
    p + q ≠ 1 →
    ∀ (N : ℕ), 1 ≤ N → ∀ M : Machine N,
    ∀ R : ℝ, IsRisk M p q R →
      (1 / 2 : ℝ) * exp (-(htRate p q) * (N : ℝ)) ≤ R

  diagonal :
    p + q = 1 →
    ∀ (N : ℕ), 1 ≤ N → ∀ M : Machine N,
    ∀ R : ℝ, IsRisk M p q R →
      ∃ B : ℕ, B ≤ N ∧
        -log (2 * R) ≤
          log (ellH p q) * (N : ℝ) -
            defect (log (ellH p q)) * (B : ℝ) ∧
        -log (2 * R) - log (N : ℝ) ≤
          3 * log (ellH p q) * (N : ℝ) / 4 +
          12 * edgeCost p q * (B : ℝ) +
          14 * edgeCost p q

def T4 (p q : ℝ) : Prop :=
  ∃ η c : ℝ, 0 < η ∧ 0 < c ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ M : Machine N,
      ∃ R : ℝ, IsRisk M p q R ∧
        c * exp (-(randRate p q - η) * (N : ℝ)) ≤ R

theorem universal_strict_randomization_gap
    {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (bridge : MarkovBridge p q) :
    T4 p q := by
  by_cases hd : p + q = 1
  · let a := log (ellH p q)
    let d := defect a
    let C := edgeCost p q
    let g := saving a d C

    have ha : 0 < a := log_ratio_pos hq hqp
    have hd₀ : 0 < d := defect_pos ha
    have hC : 0 < C := edgeCost_pos hq hqp hp
    have hg : 0 < g := saving_pos ha hd₀ hC

    have hrate : randRate p q = a := by
      unfold randRate
      rw [← (diagonal_iff hq hqp hp).mpr hd, max_self]

    refine ⟨g / 2, g / 4 * exp (-14 * C),
      by positivity, by positivity, ?_⟩

    intro N hN M
    obtain ⟨R, hR, hRpos⟩ := bridge.risk_exists N hN M
    obtain ⟨B, _, h₁, h₂⟩ := bridge.diagonal hd N hN M R hR
    have hs : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hN
    refine ⟨R, hR, ?_⟩
    rw [hrate]
    exact diagonal_core
      (a := a) (d := d) (C := C)
      (s := (N : ℝ)) (B := (B : ℝ)) (R := R)
      ha hd₀ hC hs hRpos h₁ h₂

  · let η := |log (ellH p q) - log (ellT p q)| / 2
    have hne := offdiag_log_ne hq hqp hp hd
    have hη : 0 < η := by
      unfold η
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
        (by norm_num)

    have hrate : randRate p q - η = htRate p q := by
      unfold randRate htRate η
      rw [offdiag_identity]
      ring

    refine ⟨η, 1 / 2, hη, by norm_num, ?_⟩
    intro N hN M
    obtain ⟨R, hR, _⟩ := bridge.risk_exists N hN M
    refine ⟨R, hR, ?_⟩
    rw [hrate]
    exact bridge.outside hd N hN M R hR

/-!
  XIV. Точная открытая гипотеза.

  E передаётся как независимо определённое значение
  оптимальной асимптотической экспоненты.
-/

structure ExactExponentFrontier (p q E : ℝ) : Prop where
  converse :
    E ≤ gateRate (log (ellH p q)) (log (1 / q))

theorem exact_exponent_if_converse
    {p q E : ℝ}
    (achievable :
      gateRate (log (ellH p q)) (log (1 / q)) ≤ E)
    (frontier : ExactExponentFrontier p q E) :
    E = gateRate (log (ellH p q)) (log (1 / q)) :=
  le_antisymm frontier.converse achievable

end CoverHellmanBanditSquareKArmed.CoreGateway
