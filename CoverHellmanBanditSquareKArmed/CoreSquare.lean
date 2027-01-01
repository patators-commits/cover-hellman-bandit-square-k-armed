module

public import Mathlib

@[expose] public section

open Finset
open scoped BigOperators

noncomputable section

namespace CoverHellmanBanditSquareKArmed.CoreSquare
/-! ============================================================
    I. Детерминированный автомат и чезаровская семантика
    ============================================================ -/

structure DetAutomaton (S K : ℕ) where
  f : Fin S → Bool → Fin S
  e : Fin S → Fin K
  start : Fin S

variable {S K : ℕ}

def step (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (g : Fin S → ℝ) (i : Fin S) : ℝ :=
  θ (A.e i) * g (A.f i true) +
    (1 - θ (A.e i)) * g (A.f i false)

def total (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r : Fin S → ℝ) :
    ℕ → Fin S → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i =>
      r i + step A θ (total A θ r n) i

def ValidEnvironment (θ : Fin K → ℝ) : Prop :=
  ∀ a, 0 ≤ θ a ∧ θ a ≤ 1

/-- Гармонический выигрыш и уравнение Пуассона. -/
structure IsCesaroGain (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r g : Fin S → ℝ) : Prop where
  harmonic : ∀ i, g i = step A θ g i
  poisson : ∃ h : Fin S → ℝ,
    ∀ i, g i + h i = r i + step A θ h i

/-- Определение через настоящие конечные средние. -/
def IsCesaroLimit (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r g : Fin S → ℝ) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |total A θ r n i / (n : ℝ) - g i| < ε

lemma convex_abs (a x y B : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |a*x + (1-a)*y| ≤ B := by
  have h1 : 0 ≤ 1-a := sub_nonneg.mpr ha'
  calc
    |a*x + (1-a)*y|
        ≤ |a*x| + |(1-a)*y| := abs_add_le _ _
    _ = a*|x| + (1-a)*|y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg h1]
    _ ≤ a*B + (1-a)*B :=
      add_le_add
        (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy h1)
    _ = B := by ring

lemma finite_bound (h : Fin S → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |h i| ≤ B := by
  refine ⟨∑ i, |h i|, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ => abs_nonneg _
  · intro i
    exact Finset.single_le_sum
      (f := fun j : Fin S => |h j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)

/-- Точная конечная телескопия с равномерным остатком. -/
theorem poisson_remainder
    (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r g h : Fin S → ℝ)
    (hv : ValidEnvironment θ)
    (hg : ∀ i, g i = step A θ g i)
    (hh : ∀ i, g i + h i = r i + step A θ h i)
    (B : ℝ) (hb : ∀ i, |h i| ≤ B) :
    ∀ n : ℕ, ∀ i,
      |total A θ r n i - (n : ℝ)*g i - h i| ≤ B := by
  intro n
  induction n with
  | zero =>
    intro i
    simpa [total] using hb i
  | succ n ih =>
    intro i
    let x := A.f i true
    let y := A.f i false
    let a := θ (A.e i)
    have he :
        total A θ r (n+1) i - ((n+1 : ℕ) : ℝ)*g i - h i =
          a*(total A θ r n x - (n : ℝ)*g x - h x) +
          (1-a)*(total A θ r n y - (n : ℝ)*g y - h y) := by
      have h₁ := hg i
      have h₂ := hh i
      simp only [total, Nat.cast_succ]
      dsimp [a, x, y]
      unfold step at h₁ h₂ ⊢
      linear_combination -h₂ - (n : ℝ)*h₁
    rw [he]
    exact convex_abs a _ _ B
      (hv (A.e i)).1 (hv (A.e i)).2 (ih x) (ih y)

/-- Уравнение Пуассона действительно задаёт предел Чезаро. -/
theorem poisson_implies_cesaro
    (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r g : Fin S → ℝ)
    (hv : ValidEnvironment θ)
    (hg : IsCesaroGain A θ r g) :
    IsCesaroLimit A θ r g := by
  obtain ⟨h, hh⟩ := hg.poisson
  obtain ⟨B, hB, hb⟩ := finite_bound h
  have hr := poisson_remainder A θ r g h hv hg.harmonic hh B hb
  intro i ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2*B/ε)
  refine ⟨N, ?_⟩
  intro n hn
  have hn' : (2*B/ε) < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n :=
    lt_of_le_of_lt (by positivity : 0 ≤ 2*B/ε) hn'
  have hsmall : 2*B < (n : ℝ)*ε :=
    (div_lt_iff₀ hε).mp hn'
  have he :
      total A θ r n i / (n : ℝ) - g i =
        (total A θ r n i - (n : ℝ)*g i) / (n : ℝ) := by
    field_simp
  rw [he, abs_div, abs_of_pos hn0]
  apply (div_lt_iff₀ hn0).mpr
  have htri :
      |total A θ r n i - (n : ℝ)*g i| ≤ 2*B := by
    calc
      _ = |(total A θ r n i - (n : ℝ)*g i - h i) + h i| := by
        congr 1
        ring
      _ ≤ |total A θ r n i - (n : ℝ)*g i - h i| + |h i| :=
        abs_add_le _ _
      _ ≤ B + B := add_le_add (hr n i) (hb i)
      _ = 2*B := by ring
  linarith

theorem cesaro_unique
    (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r g g' : Fin S → ℝ)
    (h : IsCesaroLimit A θ r g)
    (h' : IsCesaroLimit A θ r g') :
    g = g' := by
  funext i
  by_contra hne
  have hd : 0 < |g i - g' i| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  let ε := |g i - g' i| / 3
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨N, hN⟩ := h i ε hε
  obtain ⟨M, hM⟩ := h' i ε hε
  let n := max N M
  have ha := hN n (le_max_left _ _)
  have hb := hM n (le_max_right _ _)
  let z := total A θ r n i / (n : ℝ)
  have ht : |g i - g' i| ≤ |z - g i| + |z - g' i| := by
    calc
      _ = |(z - g' i) - (z - g i)| := by
        congr 1
        ring
      _ ≤ |z - g' i| + |z - g i| := abs_sub _ _
      _ = _ := by ring
  dsimp [z] at ht
  dsimp [ε] at ha hb
  linarith

/-! ============================================================
    II. Элементарные леммы о гармонических функциях
    ============================================================ -/

lemma harmonic_plateau (a x y c : ℝ)
    (ha : 0 < a) (ha' : a < 1)
    (hx : c ≤ x) (hy : c ≤ y)
    (h : c = a*x + (1-a)*y) :
    x = c ∧ y = c := by
  have h₁ : 0 ≤ a*(x-c) :=
    mul_nonneg ha.le (sub_nonneg.mpr hx)
  have h₂ : 0 ≤ (1-a)*(y-c) :=
    mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr hy)
  have he : a*(x-c) + (1-a)*(y-c) = 0 := by
    linear_combination -h
  have hx0 : a*(x-c) = 0 := by linarith
  have hy0 : (1-a)*(y-c) = 0 := by linarith
  constructor
  · exact sub_eq_zero.mp
      ((mul_eq_zero.mp hx0).resolve_left ha.ne')
  · exact sub_eq_zero.mp
      ((mul_eq_zero.mp hy0).resolve_left
        (sub_pos.mpr ha').ne')

lemma edge_transport (a x y z m : ℝ)
    (hm : 0 ≤ m) (ha : m ≤ a) (hb : m ≤ 1-a)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z = a*x + (1-a)*y) :
    m*x ≤ z ∧ m*y ≤ z := by
  constructor
  · have h₁ := mul_le_mul_of_nonneg_right ha hx
    have h₂ := mul_nonneg (le_trans hm hb) hy
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right hb hy
    have h₂ := mul_nonneg (le_trans hm ha) hx
    linarith

lemma path_transport
    (m : ℝ) (hm : 0 ≤ m)
    (x : ℕ → ℝ)
    (h : ∀ i, m*x (i+1) ≤ x i) :
    ∀ n : ℕ, m^n*x n ≤ x 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      m^(n+1)*x (n+1)
          = m^n*(m*x (n+1)) := by
              rw [pow_succ]
              ring
      _ ≤ m^n*x n :=
        mul_le_mul_of_nonneg_left (h n) (pow_nonneg hm n)
      _ ≤ x 0 := ih

lemma pow_antitone_unit
    (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1)
    {a b : ℕ} (hab : a ≤ b) :
    m^b ≤ m^a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  have hd : m^d ≤ 1 := pow_le_one₀ hm hm'
  calc
    m^a*m^d ≤ m^a*1 :=
      mul_le_mul_of_nonneg_left hd (pow_nonneg hm _)
    _ = m^a := mul_one _

/-- Бюджет двух непересекающихся конечных множеств. -/
theorem disjoint_budget (L R : Finset (Fin S))
    (h : Disjoint L R) :
    L.card + R.card ≤ S := by
  rw [← Finset.card_union_of_disjoint h]
  simpa using Finset.card_le_univ (L ∪ R)

/-- Непересечение строгих подуровней Парето. -/
theorem pareto_disjoint
    (u v : Fin S → ℝ) (x : Fin S)
    (h : ∀ y, u y < u x → v y < v x → False) :
    Disjoint
      (Finset.univ.filter fun y => u y < u x)
      (Finset.univ.filter fun y => v y < v x) := by
  rw [Finset.disjoint_left]
  intro y hy hz
  exact h y (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2

/-! ============================================================
    III. Лемма о слове выхода
    ============================================================ -/

/--
  Алгебраический вариант леммы выхода.
  x i — разность потенциалов относительно минимума.
  m*x(i+1) ≤ b+x(i) следует из уравнения Пуассона
  в состоянии правильной руки.
-/
theorem exitword_trapfree
    (m b : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hb : 0 ≤ b)
    (h0 : x 0 = 0)
    (hstep : ∀ i, i < n → m*x (i+1) ≤ b + x i)
    (hend : 1 ≤ b + x n) :
    (1-m)*m^n ≤ b := by
  have aux : ∀ i : ℕ, i ≤ n →
      m^i * (b + (1-m)*x i) ≤ b := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [h0]
    | succ i ih =>
      intro hi
      have hi' : i < n := by omega
      have hs := hstep i hi'
      have hmul :=
        mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hm')
      have hrec :
          m*(b + (1-m)*x (i+1)) ≤ b + (1-m)*x i := by
        nlinarith
      calc
        m^(i+1)*(b + (1-m)*x (i+1))
            = m^i*(m*(b + (1-m)*x (i+1))) := by
                rw [pow_succ]
                ring
        _ ≤ m^i*(b + (1-m)*x i) :=
          mul_le_mul_of_nonneg_left hrec (pow_nonneg hm i)
        _ ≤ b := ih (by omega)
  have hlast : 1-m ≤ b + (1-m)*x n := by
    have h₁ :=
      mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr hm')
    have h₂ := mul_nonneg hm hb
    nlinarith
  calc
    (1-m)*m^n = m^n*(1-m) := by ring
    _ ≤ m^n*(b + (1-m)*x n) :=
      mul_le_mul_of_nonneg_left hlast (pow_nonneg hm n)
    _ ≤ b := aux n le_rfl

/-! ============================================================
    IV. Универсальная граница в квадрате
    ============================================================ -/

structure Square (p q : ℝ) : Prop where
  q_pos : 0 < q
  q_half : q ≤ 1/2
  p_half : 1/2 ≤ p
  p_lt : p < 1
  gap : q < p

def base (p q : ℝ) : ℝ := min q (1-p)

lemma base_pos {p q : ℝ} (h : Square p q) :
    0 < base p q :=
  lt_min h.q_pos (sub_pos.mpr h.p_lt)

lemma base_le {p q : ℝ} (h : Square p q) :
    base p q ≤ 1 := by
  have hs : base p q ≤ q := min_le_left _ _
  linarith [h.q_half]

/-- Полиномиальный запас для ветви u+v ≥ 1. -/
theorem quarter_bound (p : ℝ) (hp : 0 ≤ p) :
    p^2*(1-p) ≤ 1/4 := by
  have h :
      0 ≤ (3*p-2)^2*(3*p+1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem trivial_branch
    {p q : ℝ} (h : Square p q)
    {S : ℕ} (hS : 1 ≤ S)
    (u v : ℝ) (huv : 1 ≤ u+v) :
    p^2*(base p q)^S ≤ ((u+v)/2)^2 := by
  have hp : 0 ≤ p := by linarith [h.p_half]
  have hm := (base_pos h).le
  have hpow : (base p q)^S ≤ base p q := by
    simpa using pow_antitone_unit
      (base p q) hm (base_le h) hS
  have hmq : base p q ≤ 1-p := min_le_right _ _
  calc
    p^2*(base p q)^S ≤ p^2*(1-p) :=
      mul_le_mul_of_nonneg_left
        (le_trans hpow hmq) (sq_nonneg _)
    _ ≤ 1/4 := quarter_bound p hp
    _ ≤ ((u+v)/2)^2 := by
      nlinarith [sq_nonneg (u+v-1)]

theorem product_branch (p m u v : ℝ) (S : ℕ)
    (h : p^2*m^S ≤ u*v) :
    p^2*m^S ≤ ((u+v)/2)^2 := by
  nlinarith [sq_nonneg (u-v)]

/--
  Конечный геометрический сертификат развилки.
  Числа a,b задают расходы состояний двух направлений.
  Поля не содержат требуемой итоговой границы произведения.
-/
structure ForkCertificate (S : ℕ) (p m u v : ℝ) where
  a : ℕ
  b : ℕ
  budget : a + b ≤ S
  left : p*m^a ≤ u
  right : p*m^b ≤ v

theorem fork_product
    {p m u v : ℝ} (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (C : ForkCertificate S p m u v) :
    p^2*m^S ≤ u*v := by
  have hl : 0 ≤ p*m^C.a :=
    mul_nonneg hp (pow_nonneg hm _)
  have hr : 0 ≤ p*m^C.b :=
    mul_nonneg hp (pow_nonneg hm _)
  have hu : 0 ≤ u := le_trans hl C.left
  calc
    p^2*m^S ≤ p^2*m^(C.a+C.b) :=
      mul_le_mul_of_nonneg_left
        (pow_antitone_unit m hm hm' C.budget) (sq_nonneg _)
    _ = (p*m^C.a)*(p*m^C.b) := by
      rw [pow_add]
      ring
    _ ≤ u*v :=
      mul_le_mul C.left C.right hr hu

/-- Верная дихотомия с уточнённым квантором. -/
theorem error_dichotomy
    {p q u v : ℝ} (h : Square p q)
    (hfork : u+v < 1 →
      Nonempty (ForkCertificate S p (base p q) u v)) :
    1 ≤ u+v ∨ p^2*(base p q)^S ≤ u*v := by
  by_cases ht : 1 ≤ u+v
  · exact Or.inl ht
  · obtain ⟨C⟩ := hfork (lt_of_not_ge ht)
    exact Or.inr
      (fork_product (by linarith [h.p_half])
        (base_pos h).le (base_le h) C)

theorem ceiling_square
    {p q u v : ℝ} (h : Square p q)
    (hS : 1 ≤ S)
    (hd : 1 ≤ u+v ∨ p^2*(base p q)^S ≤ u*v) :
    ((u+v)/2)^2 ≥ p^2*(base p q)^S := by
  rcases hd with hs | hp
  · exact trivial_branch h hS u v hs
  · exact product_branch p (base p q) u v S hp

def regret (p q u v : ℝ) : ℝ :=
  (p-q)*((u+v)/2)

theorem regret_square
    {p q u v : ℝ} (h : Square p q)
    (hS : 1 ≤ S)
    (hfork : u+v < 1 →
      Nonempty (ForkCertificate S p (base p q) u v)) :
    (p-q)^2*p^2*(base p q)^S ≤ (regret p q u v)^2 := by
  have hc := ceiling_square h hS (error_dichotomy h hfork)
  unfold regret
  calc
    (p-q)^2*p^2*(base p q)^S
        = (p-q)^2*(p^2*(base p q)^S) := by ring
    _ ≤ (p-q)^2*((u+v)/2)^2 :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = ((p-q)*((u+v)/2))^2 := by ring

/-- Положительная среда графовой части. -/
def envPlus (p q : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then p else q

def envMinus (p q : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then q else p

def wrongPlus (A : DetAutomaton S 2) (i : Fin S) : ℝ :=
  if A.e i = 0 then 0 else 1

def wrongMinus (A : DetAutomaton S 2) (i : Fin S) : ℝ :=
  if A.e i = 0 then 1 else 0

/-- Явное внешнее обязательство графовой части. -/
structure GraphForkTheorem : Prop where
  extract :
    ∀ {N : ℕ} (A : DetAutomaton N 2)
      (p q : ℝ) (u v : Fin N → ℝ),
      Square p q →
      IsCesaroGain A (envPlus p q) (wrongPlus A) u →
      IsCesaroGain A (envMinus p q) (wrongMinus A) v →
      ∀ x : Fin N, u x + v x < 1 →
        Nonempty (ForkCertificate N p (base p q) (u x) (v x))

/-- Теорема сборки с явно переданным графовым обязательством. -/
theorem det_bandit_square_converse
    (G : GraphForkTheorem)
    (A : DetAutomaton S 2)
    (p q : ℝ) (h : Square p q)
    (u v : Fin S → ℝ)
    (hu : IsCesaroGain A (envPlus p q) (wrongPlus A) u)
    (hv : IsCesaroGain A (envMinus p q) (wrongMinus A) v) :
    ((u A.start + v A.start)/2)^2 ≥
      p^2*(base p q)^S := by
  have hS : 1 ≤ S := by
    have hs := A.start.isLt
    omega
  exact ceiling_square h hS
    (error_dichotomy h (G.extract A p q u v h hu hv A.start))

/-! ============================================================
    V. Строгий критерий отсечения HT
    ============================================================ -/

def gamma (p q : ℝ) : ℝ :=
  p*(1-q)/(q*(1-p))

theorem min_max_identity (x y : ℝ) :
    min x y * max x y = x*y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem ht_cutoff_criterion
    {p q : ℝ} (h : Square p q) :
    1 / base p q < gamma p q ↔
      max q (1-p) < p*(1-q) := by
  have hm := base_pos h
  have hd : 0 < q*(1-p) :=
    mul_pos h.q_pos (sub_pos.mpr h.p_lt)
  have hid : base p q * max q (1-p) = q*(1-p) :=
    min_max_identity q (1-p)
  unfold gamma
  rw [div_lt_div_iff₀ hm hd]
  rw [one_mul, ← hid]
  constructor
  · intro he
    by_contra! hle
    have hh := mul_le_mul_of_nonneg_left hle hm.le
    linarith
  · intro he
    have hh := mul_lt_mul_of_pos_left he hm
    linarith

theorem four_points_cutoff :
    (max (3/10 : ℝ) (1-4/5) < (4/5)*(1-3/10)) ∧
    (max (1/4 : ℝ) (1-17/20) < (17/20)*(1-1/4)) ∧
    (max (2/5 : ℝ) (1-7/10) < (7/10)*(1-2/5)) ∧
    (max (1/5 : ℝ) (1-3/5) < (3/5)*(1-1/5)) := by
  simp only [max_lt_iff]
  norm_num

/-! ============================================================
    VI. Double Trap и уравнение возобновления
    ============================================================ -/

def renewalError (a b : ℝ) : ℝ := a/(a+b)

theorem double_trap_renewal
    {a b u : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : u = a + (1-a-b)*u) :
    u = renewalError a b := by
  unfold renewalError
  apply (eq_div_iff (by linarith : a+b ≠ 0)).mpr
  nlinarith

theorem renewal_probability
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < renewalError a b ∧ renewalError a b < 1 := by
  have hd : 0 < a+b := add_pos ha hb
  unfold renewalError
  constructor
  · exact div_pos ha hd
  · exact (div_lt_one hd).mpr (by linarith)

/-- Тождество конечной геометрической суммы. -/
theorem geom_identity (r : ℝ) (k : ℕ) :
    (r-1)*(∑ i ∈ Finset.range k, r^(i+1)) =
      r^(k+1)-r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rw [show r^(k+1+1) = r^(k+1)*r by rw [pow_succ]]
    linear_combination ih

theorem characteristic_factorization
    (m r : ℝ) (k : ℕ) :
    (1-m)*r^(k+1)-r+m =
      (r-1)*((1-m)*(∑ i ∈ Finset.range k, r^(i+1))-m) := by
  have h := geom_identity r k
  linear_combination -(1-m)*h

theorem characteristic_root
    (m r : ℝ) (k : ℕ)
    (h : (1-m)*(∑ i ∈ Finset.range k, r^(i+1)) = m) :
    (1-m)*r^(k+1)-r+m = 0 := by
  rw [characteristic_factorization, h]
  ring

/-- При критическом дрейфе g_n(1/2) = 1/n. -/
def geometricEscape (r : ℝ) (n : ℕ) : ℝ :=
  1 / (∑ i ∈ Finset.range n, r^i)

theorem critical_escape (n : ℕ) :
    geometricEscape 1 n = 1/(n : ℝ) := by
  simp [geometricEscape]

/-- Критическое линейное время выхода. -/
theorem critical_exit_time
    (T : ℕ → ℝ)
    (h0 : T 0 = 0)
    (hs : ∀ n, T (n+1) = T n + 2) :
    ∀ n : ℕ, T n = 2*(n : ℝ) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [hs, ih, Nat.cast_succ]
    ring

theorem critical_not_bounded :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 2*(n : ℝ) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn0 : (0 : ℝ) ≤ n := by positivity
  linarith [hC n]

/-! ============================================================
    VII. Модульная лестница Carbon
    ============================================================ -/

/-- Множитель одного пролёта длины B. -/
def checkpointFactor (x : ℝ) (B : ℕ) : ℝ :=
  (1-x)/x^B

/-- Рост при возврате в начало текущего пролёта. -/
def spanGrowth (x d : ℝ) : ℕ → ℝ
  | 0 => d
  | n+1 => spanGrowth x d n / x

theorem span_growth_formula (x d : ℝ) (n : ℕ) :
    spanGrowth x d n = d/x^n := by
  induction n with
  | zero => simp [spanGrowth]
  | succ n ih =>
    rw [spanGrowth, ih, pow_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Точная локальная телескопия. -/
theorem checkpoint_local
    (x d : ℝ) (B : ℕ)
    (hx : 0 < x) (hB : 1 ≤ B) :
    ((1-x)/x)*spanGrowth x d (B-1) =
      d*checkpointFactor x B := by
  rw [span_growth_formula]
  unfold checkpointFactor
  have he : x^B = x^(B-1)*x := by
    conv_lhs =>
      rw [show B = B-1+1 by omega, pow_succ]
  rw [he]
  field_simp

/-- Передача первой разности через список пролётов. -/
def checkpointRun (x : ℝ) : List ℕ → ℝ → ℝ
  | [], d => d
  | B :: bs, d =>
      checkpointRun x bs (d * checkpointFactor x B)

theorem modular_checkpoint_achievability
    (x : ℝ) (bs : List ℕ) (d : ℝ) :
    checkpointRun x bs d =
      d * (bs.map (checkpointFactor x)).prod := by
  induction bs generalizing d with
  | nil => simp [checkpointRun]
  | cons B bs ih =>
    rw [checkpointRun, ih]
    simp [mul_assoc]

/-- Нормирующий знаменатель вероятности выхода. -/
def checkpointDen (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | B :: bs =>
      1/x^(B-1) + checkpointFactor x B * checkpointDen x bs

/-- Суммарный прирост гармонической функции. -/
def checkpointHeight (x : ℝ) : List ℕ → ℝ → ℝ
  | [], _ => 0
  | B :: bs, d =>
      d/x^(B-1) +
        checkpointHeight x bs (d*checkpointFactor x B)

theorem checkpoint_height_formula
    (x : ℝ) (bs : List ℕ) (d : ℝ) :
    checkpointHeight x bs d = d * checkpointDen x bs := by
  induction bs generalizing d with
  | nil => simp [checkpointHeight, checkpointDen]
  | cons B bs ih =>
    rw [checkpointHeight, checkpointDen, ih]
    ring

lemma checkpoint_den_nonneg
    {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (bs : List ℕ) :
    0 ≤ checkpointDen x bs := by
  induction bs with
  | nil => simp [checkpointDen]
  | cons B bs ih =>
    rw [checkpointDen]
    have hf : 0 ≤ checkpointFactor x B := by
      unfold checkpointFactor
      exact div_nonneg (sub_nonneg.mpr hx'.le)
        (pow_nonneg hx.le _)
    exact add_nonneg (by positivity) (mul_nonneg hf ih)

lemma checkpoint_den_pos
    {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (B : ℕ) (bs : List ℕ) :
    0 < checkpointDen x (B :: bs) := by
  rw [checkpointDen]
  have hf : 0 ≤ checkpointFactor x B := by
    unfold checkpointFactor
    exact div_nonneg (sub_nonneg.mpr hx'.le)
      (pow_nonneg hx.le _)
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg hf (checkpoint_den_nonneg hx hx' bs))

def checkpointEscape (x : ℝ) (bs : List ℕ) : ℝ :=
  1/checkpointDen x bs

theorem checkpoint_normalization
    {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (B : ℕ) (bs : List ℕ) :
    checkpointHeight x (B :: bs)
      (checkpointEscape x (B :: bs)) = 1 := by
  rw [checkpoint_height_formula]
  unfold checkpointEscape
  exact one_div_mul_cancel (checkpoint_den_pos hx hx' B bs).ne'

/-- Множитель периодического слова. -/
theorem checkpoint_period
    (x : ℝ) (bs : List ℕ) :
    (bs.map (checkpointFactor x)).prod =
      (1-x)^bs.length / x^bs.sum := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons,
      List.sum_cons, ih, checkpointFactor, pow_succ, pow_add]
    rw [div_mul_div_comm]
    ring

/-- Точные контрольные дроби для S=9 и слова [2,2]. -/
theorem checkpoint_exact_test :
    checkpointEscape (1/5) [2,2] = 1/105 ∧
    checkpointEscape (3/5) [2,2] = 27/95 := by
  norm_num [checkpointEscape, checkpointDen, checkpointFactor]

theorem checkpoint_renewal_exact :
    renewalError ((2/5)*(1/105)) ((3/5)*(27/95)) =
      38/1739 ∧
    renewalError ((1/5)*(1/105)) ((4/5)*(27/95)) =
      19/2287 := by
  norm_num [renewalError]

/-! ============================================================
    VIII. K рук. Алгебра калибровки и минимакса
    ============================================================ -/

def envOneGood (p q : ℝ) (a i : Fin K) : ℝ :=
  if i = a then p else q

def treeFactor (p q : ℝ) (n : ℕ) : ℝ :=
  (q/p) * (gamma p q)^n

/--
  Суммирование поточечных сравнений положительных весов.
  Применимо к весам деревьев, включая склеенные рёбра.
-/
theorem sum_weight_comparison
    {ι : Type*} (T : Finset ι)
    (a b : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ T, a i ≤ c*b i) :
    (∑ i ∈ T, a i) ≤ c*(∑ i ∈ T, b i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Нужный выигрыш одного показателя для корня дерева. -/
theorem root_exponent_saving
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    (p/q)^(n-1) = (q/p)*(p/q)^n := by
  have he : (p/q)^n = (p/q)^(n-1)*(p/q) := by
    conv_lhs =>
      rw [show n = n-1+1 by omega, pow_succ]
  rw [he]
  field_simp

/-- Переход от отношения весов к сравнению шансов. -/
theorem odds_from_weights
    {A B A' B' H L : ℝ}
    (ha : 0 < A) (hb : 0 < B)
    (ha' : 0 < A') (hb' : 0 < B')
    (hl : 0 < L)
    (hu : A' ≤ H*A)
    (hd : L*B ≤ B') :
    (A'/(A'+B')) * (1-A/(A+B)) ≤
      (H/L) * (A/(A+B)) * (1-A'/(A'+B')) := by
  have hH : 0 < H := by
    by_contra h
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_gt h) ha.le
    linarith
  have h₁ := mul_le_mul_of_nonneg_right hu
    (mul_nonneg hl.le hb.le)
  have h₂ := mul_le_mul_of_nonneg_left hd
    (mul_nonneg hH.le ha.le)
  have hc : L*A'*B ≤ H*A*B' := by
    nlinarith
  have hab : 0 < A+B := add_pos ha hb
  have hab' : 0 < A'+B' := add_pos ha' hb'
  field_simp
  nlinarith

/--
  При S=K и равномерном опорном распределении
  калибровка даёт точный коэффициент.
-/
theorem uniform_calibration
    {k H z : ℝ} (hk : 1 < k) (hH : 0 < H)
    (_hz : 0 ≤ z)
    (hc : z*(1-1/k) ≤ H*(1/k)*(1-z)) :
    (k-1)/(k-1+H) ≤ 1-z := by
  have hk0 : 0 < k := by linarith
  have hd : 0 < k-1+H := by linarith
  have hh : z*(k-1) ≤ H*(1-z) := by
    have hmul := mul_le_mul_of_nonneg_left hc hk0.le
    field_simp at hmul
    nlinarith
  apply (div_le_iff₀ hd).mpr
  nlinarith

/--
  Ключевой скалярный переход от опорных шансов
  к минимаксному проигрышу.
-/
theorem calibrated_minimax_step
    {z w C F k : ℝ}
    (hk : 1 < k) (hC : 0 < C) (hF : 0 < F)
    (hw : 0 < w) (hz : 0 ≤ z)
    (hcal : z*(1-w) ≤ F*w*(1-z))
    (hchoice : (k-1)*F*w ≤ C*(1-w)) :
    (k-1)/(k-1+C) ≤ 1-z := by
  have hkm : 0 < k-1 := by linarith
  have hw' : 0 < 1-w := by
    have hh : 0 < (k-1)*F*w := by positivity
    have hc : 0 < C*(1-w) := lt_of_lt_of_le hh hchoice
    exact pos_of_mul_pos_right hc hC.le
  have hz' : 0 ≤ 1-z := by
    have h₁ : 0 ≤ z*(1-w) := mul_nonneg hz hw'.le
    have h₂ : 0 ≤ F*w*(1-z) := le_trans h₁ hcal
    by_contra! hneg
    have hlt : F*w*(1-z) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hF hw) hneg
    exact (not_lt_of_ge h₂) hlt
  have h₁ := mul_le_mul_of_nonneg_left hcal hkm.le
  have h₂ := mul_le_mul_of_nonneg_right hchoice hz'
  have h₃ : ((k-1)*z)*(1-w) ≤ (C*(1-z))*(1-w) := by
    nlinarith
  have h₄ : (k-1)*z ≤ C*(1-z) := by
    by_contra! hlt
    exact (not_lt_of_ge h₃) (mul_lt_mul_of_pos_right hlt hw')
  apply (div_le_iff₀ (by linarith : 0 < k-1+C)).mpr
  nlinarith

/--
  Конечная логарифмическая лемма выбора руки.
  d задаёт отклонения расхода памяти от среднего.
-/
theorem select_calibrated_arm
    (K : ℕ) (hK : 2 ≤ K)
    (w d : Fin K → ℝ)
    (hw : ∀ i, 0 < w i)
    (hs : ∑ i, w i = 1)
    (hd : ∑ i, d i = 0) :
    ∃ i, ((K : ℝ)-1) * Real.exp (d i) * w i ≤ 1-w i := by
  classical
  let k : ℝ := K
  let L : ℝ := ∑ i, Real.log (w i)
  let F : Fin K → ℝ :=
    fun i => L - k*Real.log (w i) - (k-1)*d i
  have hF : ∑ i, F i = 0 := by
    dsimp [F]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hd]
    simp [L, k]
  have hex : ∃ i, 0 ≤ F i := by
    by_contra! hneg
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlt : ∑ i, F i < 0 :=
      Finset.sum_neg (fun i _ => hneg i) hne
    linarith
  obtain ⟨i, hi⟩ := hex
  let c := w i * Real.exp (d i)
  have hc : 0 < c := mul_pos (hw i) (Real.exp_pos _)
  let T := (Finset.univ : Finset (Fin K)).erase i
  have hcard : (T.card : ℝ) = k-1 := by
    have hk : 1 ≤ K := by omega
    dsimp [T, k]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.cast_sub hk]
    norm_num
  have hlog : Real.log c = Real.log (w i) + d i := by
    dsimp [c]
    rw [Real.log_mul (hw i).ne' (Real.exp_pos _).ne',
      Real.log_exp]
  have hpoint : ∀ j ∈ T,
      c*(1 + Real.log (w j) - Real.log c) ≤ w j := by
    intro j _
    have hp : 0 < w j/c := div_pos (hw j) hc
    have h := Real.log_le_sub_one_of_pos hp
    rw [Real.log_div (hw j).ne' hc.ne'] at h
    have h' : 1 + Real.log (w j) - Real.log c ≤ w j/c := by
      linarith
    have hm := (le_div_iff₀ hc).mp h'
    linarith
  have hsum := Finset.sum_le_sum hpoint
  have hwT : (∑ j ∈ T, w j) = 1-w i := by
    have he := Finset.sum_erase_add
      (Finset.univ : Finset (Fin K)) w (Finset.mem_univ i)
    dsimp [T]
    linarith
  have hlT : (∑ j ∈ T, Real.log (w j)) =
      L - Real.log (w i) := by
    have he := Finset.sum_erase_add
      (Finset.univ : Finset (Fin K))
      (fun j => Real.log (w j)) (Finset.mem_univ i)
    dsimp [T, L]
    linarith
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hlT, hwT] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
    hcard, hlog] at hsum
  have hinside :
      k-1 ≤ (k-1 + (L - Real.log (w i))) -
        (k-1)*(Real.log (w i) + d i) := by
    dsimp [F] at hi
    nlinarith
  have hfinal := le_trans
    (mul_le_mul_of_nonneg_left hinside hc.le) hsum
  refine ⟨i, ?_⟩
  dsimp [c, k] at hfinal
  nlinarith

/--
  Данные, получаемые из марковских деревьев и предела рестарта.
  Условие сравнения записано без деления на шансы.
-/
structure TreeCalibration
    (S K : ℕ) (p q : ℝ) (z : Fin K → ℝ) where
  w : Fin K → ℝ
  n : Fin K → ℕ
  w_pos : ∀ i, 0 < w i
  w_sum : ∑ i, w i = 1
  budget : ∑ i, n i = S
  z_nonneg : ∀ i, 0 ≤ z i
  compare : ∀ i,
    z i*(1-w i) ≤ treeFactor p q (n i)*w i*(1-z i)

def information (p q : ℝ) : ℝ :=
  Real.log (gamma p q)

def Kfactor (S K : ℕ) (p q : ℝ) : ℝ :=
  (q/p)*Real.exp (information p q * S / K)

def Klower (S K : ℕ) (p q : ℝ) : ℝ :=
  (p-q)*(((K : ℝ)-1)/((K : ℝ)-1 + Kfactor S K p q))

theorem gamma_pos
    {p q : ℝ} (hq : 0 < q) (hpq : q < p) (hp : p < 1) :
    0 < gamma p q := by
  have hp0 : 0 < p := lt_trans hq hpq
  have hq1 : q < 1 := lt_trans hpq hp
  unfold gamma
  exact div_pos
    (mul_pos hp0 (sub_pos.mpr hq1))
    (mul_pos hq (sub_pos.mpr hp))

/-- Полное алгебраическое сведение калибровки к S/K. -/
theorem tree_bound_K
    {p q : ℝ} (hK : 2 ≤ K)
    (hq : 0 < q) (hpq : q < p) (hp : p < 1)
    (z : Fin K → ℝ)
    (C : TreeCalibration S K p q z) :
    ∃ i, Klower S K p q ≤ (p-q)*(1-z i) := by
  have hkNat : 1 < K := by omega
  have hk : (1 : ℝ) < K := by exact_mod_cast hkNat
  have hk0 : (0 : ℝ) < K := by linarith
  have hp0 : 0 < p := lt_trans hq hpq
  have hg := gamma_pos hq hpq hp
  let D := information p q
  let d : Fin K → ℝ :=
    fun i => (C.n i : ℝ)*D - D*S/K
  have hns : (∑ i, (C.n i : ℝ)) = (S : ℝ) := by
    exact_mod_cast C.budget
  have hd : ∑ i, d i = 0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hns]
    simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨i, hi⟩ :=
    select_calibrated_arm K hK C.w d C.w_pos C.w_sum hd
  have hC : 0 < Kfactor S K p q := by
    unfold Kfactor
    exact mul_pos (div_pos hq hp0) (Real.exp_pos _)
  have hF : 0 < treeFactor p q (C.n i) := by
    unfold treeFactor
    exact mul_pos (div_pos hq hp0) (pow_pos hg _)
  have hfac :
      treeFactor p q (C.n i) =
      Kfactor S K p q * Real.exp (d i) := by
    unfold treeFactor Kfactor
    rw [mul_assoc, ← Real.exp_add]
    have he :
        information p q * S / K + d i =
          (C.n i : ℝ)*information p q := by
      dsimp [d, D]
      ring
    rw [he, Real.exp_natCast_mul]
    unfold information
    rw [Real.exp_log hg]
  have hchoice :
      ((K : ℝ)-1)*treeFactor p q (C.n i)*C.w i ≤
        Kfactor S K p q*(1-C.w i) := by
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left hi hC.le
    nlinarith
  have hl := calibrated_minimax_step hk hC hF
    (C.w_pos i) (C.z_nonneg i) (C.compare i) hchoice
  refine ⟨i, ?_⟩
  unfold Klower
  exact mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hpq.le)

/-- Ветка отсутствующей руки. -/
theorem absent_arm_bound
    {p q : ℝ} (hK : 2 ≤ K)
    (hq : 0 < q) (hpq : q < p)
    (z : Fin K → ℝ) (i : Fin K) (hi : z i = 0) :
    Klower S K p q ≤ (p-q)*(1-z i) := by
  have hkNat : 1 < K := by omega
  have hk : (1 : ℝ) < K := by exact_mod_cast hkNat
  have hp0 : 0 < p := lt_trans hq hpq
  have hc : 0 < Kfactor S K p q := by
    unfold Kfactor
    exact mul_pos (div_pos hq hp0) (Real.exp_pos _)
  unfold Klower
  rw [hi, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hpq.le)
  apply (div_le_one (by linarith :
    0 < (K : ℝ)-1 + Kfactor S K p q)).mpr
  linarith

/-- Цена руки при циклическом Win-Stay, Lose-Shift. -/
def cyclicLoss (K : ℕ) (p q : ℝ) : ℝ :=
  (p-q)*(((K : ℝ)-1)*(1-p) /
    ((1-q)+((K : ℝ)-1)*(1-p)))

/-- При S=K аналитическая нижняя граница совпадает с ценой цикла. -/
theorem k_armed_tight_S_eq_K
    {p q : ℝ} (hK : 2 ≤ K)
    (hq : 0 < q) (hpq : q < p) (hp : p < 1) :
    Klower K K p q = cyclicLoss K p q := by
  have hkNat : 1 < K := by omega
  have hk : (1 : ℝ) < K := by exact_mod_cast hkNat
  have hk0 : (0 : ℝ) < K := by linarith
  have hp0 : 0 < p := lt_trans hq hpq
  have hg := gamma_pos hq hpq hp
  have hKf : Kfactor K K p q = (1-q)/(1-p) := by
    unfold Kfactor information
    rw [mul_div_cancel_right₀ _ hk0.ne', Real.exp_log hg]
    unfold gamma
    field_simp
  unfold Klower cyclicLoss
  rw [hKf]
  have h1 : 0 < 1-p := sub_pos.mpr hp
  have h2 : 0 < 1-q := by linarith
  have h3 : 0 < (K : ℝ)-1 := by linarith
  have h4 : 0 < (1-q)+((K : ℝ)-1)*(1-p) :=
    add_pos h2 (mul_pos h3 h1)
  have h5 : 0 < (K : ℝ)-1+(1-q)/(1-p) :=
    add_pos h3 (div_pos h2 h1)
  field_simp
  ring

theorem cyclic_control_point :
    cyclicLoss 3 (4/5) (3/10) = 2/11 := by
  norm_num [cyclicLoss]

/-! ============================================================
    IX. Точные контрпримеры Суда кванторов
    ============================================================ -/

def pureA : DetAutomaton 1 2 where
  f := fun i _ => i
  e := fun _ => 0
  start := 0

theorem pureA_plus (p q : ℝ) :
    IsCesaroGain pureA (envPlus p q) (wrongPlus pureA)
      (fun _ => 0) := by
  constructor
  · intro i
    simp [step, pureA]
  · refine ⟨fun _ => 0, ?_⟩
    intro i
    simp [step, pureA, wrongPlus]

theorem pureA_minus (p q : ℝ) :
    IsCesaroGain pureA (envMinus p q) (wrongMinus pureA)
      (fun _ => 1) := by
  constructor
  · intro i
    simp only [step, mul_one]
    ring
  · refine ⟨fun _ => 0, ?_⟩
    intro i
    simp [step, pureA, wrongMinus]

theorem unconditional_product_false :
    ¬ ((0 : ℝ)*1 ≥ (4/5)^2 * (base (4/5) (3/10))^1) := by
  norm_num [base, min_def]

theorem pureA_regret :
    regret (4/5) (3/10) 0 1 = 1/4 := by
  norm_num [regret]

theorem pureA_square_survives :
    ((0+1 : ℝ)/2)^2 ≥
      (4/5)^2 * (base (4/5) (3/10))^1 := by
  norm_num [base, min_def]

/-- Обе руки присутствуют, однако возвратный класс чистый. -/
def bothArmsTrap : DetAutomaton 2 2 where
  f := fun _ _ => 1
  e := fun i => if i = 0 then 1 else 0
  start := 0

theorem bothArmsTrap_plus (p q : ℝ) :
    IsCesaroGain bothArmsTrap (envPlus p q)
      (wrongPlus bothArmsTrap) (fun _ => 0) := by
  constructor
  · intro i
    simp [step]
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
    intro i
    fin_cases i <;>
      norm_num [step, bothArmsTrap, wrongPlus, envPlus]

theorem bothArmsTrap_minus (p q : ℝ) :
    IsCesaroGain bothArmsTrap (envMinus p q)
      (wrongMinus bothArmsTrap) (fun _ => 1) := by
  constructor
  · intro i
    simp only [step, mul_one]
    ring
  · refine ⟨fun i => if i = 0 then -1 else 0, ?_⟩
    intro i
    fin_cases i <;>
      norm_num [step, bothArmsTrap, wrongMinus, envMinus]

/-- Два поглотителя и поддельный идемпотент. -/
def identityKernel (i j : Fin 2) : ℝ :=
  if i = j then 1 else 0

def fakeKernel (_i j : Fin 2) : ℝ :=
  if j = 1 then 1 else 0

def kernelMul (P Q : Fin 2 → Fin 2 → ℝ)
    (i j : Fin 2) : ℝ :=
  ∑ k, P i k * Q k j

theorem fake_kernel_identities :
    kernelMul identityKernel fakeKernel = fakeKernel ∧
    kernelMul fakeKernel identityKernel = fakeKernel ∧
    kernelMul fakeKernel fakeKernel = fakeKernel := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [kernelMul, identityKernel, fakeKernel, Fin.sum_univ_two]

theorem fake_kernel_stochastic :
    ∀ i : Fin 2, ∑ j, fakeKernel i j = 1 := by
  intro i
  norm_num [fakeKernel, Fin.sum_univ_two]

theorem fake_kernel_wrong_support :
    identityKernel 0 1 = 0 ∧ fakeKernel 0 1 = 1 := by
  norm_num [identityKernel, fakeKernel]

/-- Точное опровержение ошибочного округления r₃.
    Истинный корень лежит между 0.1504353 и 0.1504354. -/
def cubic (r : ℚ) : ℚ :=
  17*(r+r^2+r^3)-3

theorem cubic_root_bracket :
    cubic (1504353/10000000) < 0 ∧
    0 < cubic (1504354/10000000) := by
  norm_num [cubic]

theorem incorrect_rounding :
    cubic (1504352/10000000) < 0 := by
  norm_num [cubic]

/-- Точная арифметика S=7 из рационального сертификата. -/
theorem VQ_S7 :
    regret (4/5) (3/10) (1/50) (12/355) = 191/14200 ∧
    regret (17/20) (1/4) (3/428) (1/76) = 123/20330 ∧
    regret (7/10) (2/5) (57/610) (38/275) = 23313/671000 ∧
    regret (3/5) (1/5) (38/605) (19/775) = 8189/468875 := by
  norm_num [regret]

/-! ============================================================
    X. Явные внешние обязательства формализации
    ============================================================ -/

/--
  Существование гармонического выигрыша и потенциала Пуассона
  для всякой конечной цепи.
-/
structure FiniteCesaroExistence : Prop where
  exists_gain :
    ∀ {N M : ℕ} (A : DetAutomaton N M)
      (θ : Fin M → ℝ) (r : Fin N → ℝ),
      ValidEnvironment θ →
      ∃ g, IsCesaroGain A θ r g

theorem cesaro_exists
    (E : FiniteCesaroExistence)
    (A : DetAutomaton S K)
    (θ : Fin K → ℝ) (r : Fin S → ℝ)
    (hv : ValidEnvironment θ) :
    ∃! g, IsCesaroLimit A θ r g := by
  obtain ⟨g, hg⟩ := E.exists_gain A θ r hv
  have hc := poisson_implies_cesaro A θ r g hv hg
  exact ⟨g, hc, fun g' hg' =>
    cesaro_unique A θ r g' g hg' hc⟩

def goodReward (A : DetAutomaton S K)
    (a : Fin K) (i : Fin S) : ℝ :=
  if A.e i = a then 1 else 0

/--
  Марковские деревья с общим рестартом.
  Ветка отсутствующей руки выделена явно.
-/
structure MarkovTreeTheorem : Prop where
  calibrate :
    ∀ {N M : ℕ} (A : DetAutomaton N M)
      (p q : ℝ) (g : Fin M → Fin N → ℝ),
      2 ≤ M → 0 < q → q < p → p < 1 →
      (∀ a, IsCesaroGain A (envOneGood p q a)
        (goodReward A a) (g a)) →
      (∃ a, g a A.start = 0) ∨
      Nonempty (TreeCalibration N M p q
        (fun a => g a A.start))

theorem k_armed_minimax_converse
    (T : MarkovTreeTheorem)
    (A : DetAutomaton S K)
    (p q : ℝ) (g : Fin K → Fin S → ℝ)
    (hK : 2 ≤ K) (hq : 0 < q)
    (hpq : q < p) (hp : p < 1)
    (hg : ∀ a, IsCesaroGain A (envOneGood p q a)
      (goodReward A a) (g a)) :
    ∃ i, Klower S K p q ≤ (p-q)*(1-g i A.start) := by
  rcases T.calibrate A p q g hK hq hpq hp hg with h | h
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, absent_arm_bound hK hq hpq
      (fun a => g a A.start) i hi⟩
  · obtain ⟨C⟩ := h
    exact tree_bound_K hK hq hpq hp (fun a => g a A.start) C

/--
  Открытый исследовательский рубеж.
  L и U передаются независимо от E.
  Доказательство оптимальности здесь не постулируется.
-/
structure ExponentSandwich (E L U : ℝ) : Prop where
  achievable : L ≤ E
  converse : E ≤ U

theorem exact_when_bounds_meet
    {E L U : ℝ}
    (h : ExponentSandwich E L U)
    (he : L = U) :
    E = L := by
  exact le_antisymm (h.converse.trans_eq he.symm) h.achievable

end CoverHellmanBanditSquareKArmed.CoreSquare
end
