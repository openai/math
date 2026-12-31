module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Energy
import Mathlib.Tactic.LinearCombination

/-!
# External ledger

Book of charges for triangles around one orbit. The block-internal
row losses are used separately.

The triangles for charging the external loss are at
`intercept θ x`, where x is one *common* (heated) marker including
the highest-slope family's markers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Finset

/-- Price data, blocks indexed by J. -/
structure Book (J : Type) where
  /-- Capped contacts (matrix on blocks), actual units at lower band slope. -/
  d : J → J → ℝ
  /-- Total amplitude (leaf amplitude a times block size). -/
  width : J → ℝ
  /-- Scalar value per age: a * exp(x-h) * log p. -/
  rod : J → ℝ
  /-- Internal contact row, v_p units. -/
  row : J → ℝ
  /-- Allowed rate (before annular charge and slack), v_p units. -/
  fee : J → ℝ
  /-- Marker loading (1/l high slope, 0 otherwise). -/
  load : J → ℝ
  /-- High indicator. -/
  hit : J → ℝ

variable {J : Type} [Fintype J]

namespace Book

variable (b : Book J)

def center (θ : ℝ) (j : J) := b.width j * θ

def charge (θ x : ℝ) (j : J) := b.width j * (θ + b.load j * x)

def intercept (θ x : ℝ) (j : J) := ∑ k, b.d j k * b.charge θ x k

/-- Coefficient of x in intercept. -/
def bonus (j : J) := ∑ k, b.d j k * (b.width k * b.load k)

/-- Scalar external loss allocation (*twice* counted). -/
def cross (θ : ℝ) (j : J) :=
  b.center θ j * (b.intercept θ 0 j - b.d j j * b.center θ j)


/-- Energy allocation (twice, in units). V common marker variance. -/
def cost (θ V : ℝ) (j : J) :=
  b.center θ j * b.intercept θ 0 j + b.bonus j * b.width j * b.load j * V

/-- Credit from a clean block (twice), covariance c with its marker,
second moment m of its marker. -/
def clean (θ m c : ℝ) (j : J) :=
  2 * b.center θ j * b.intercept θ 0 j +
  2 * b.width j * b.bonus j * c -
  b.d j j * b.width j ^ 2 * (θ^2 + m)

/-- Crude credit from any block (twice), no marker loading. -/
def crude (θ Q : ℝ) (j : J) :=
  2 * b.center θ j * (b.intercept θ 0 j - b.d j j * b.width j * Q)

/-- Required contribution to external loss (twice). -/
def need (θ m ε : ℝ) (j : J) :=
  b.cross θ j + b.width j *
    (b.bonus j * b.hit j - b.d j j * b.width j * m - b.rod j * ε)

def weight (j : J) := b.width j * b.rod j

structure Law (δ : ℝ) : Prop where
  cap : Cap b.d
  width j : 0 ≤ b.width j
  rod j : 0 ≤ b.rod j
  row j : 0 ≤ b.row j
  fee j : 0 ≤ b.fee j
  load j : 0 ≤ b.load j
  small j : b.load j ≤ 1
  hit j : 0 ≤ b.hit j
  /-- External different covered by fee + rebate, including terminal charge. -/
  rent j :
    b.rod j * (δ - b.row j) + b.d j j * b.width j ≤
      b.rod j * b.fee j + b.bonus j * b.hit j

/-- Curvature error from bandwidth, at maximum parameter Q. -/
def Tight (δ ρ Q ε : ℝ) : Prop :=
  ∀ j, (ρ - 1) * (Q * b.intercept Q 0 j + b.rod j * max (δ - b.row j) 0) ≤ b.rod j * ε

/-- Rebate precision needed, relative to marker comparison tolerance η. -/
def Warm (η ε : ℝ) : Prop := ∀ j, b.bonus j * η ≤ b.rod j * ε

/-- If paying crudely, terminal slope must be tiny. -/
def Mild (Q ε : ℝ) : Prop := ∀ j, 2 * b.d j j * b.width j * Q^2 ≤ b.rod j * ε

omit [Fintype J] in
@[simp] lemma charge_zero (θ : ℝ) (j : J) : b.charge θ 0 j = b.center θ j := by
  simp [charge, center]

omit [Fintype J] in
lemma charge_eq (θ x : ℝ) (j : J) :
    b.charge θ x j = b.center θ j + b.width j * b.load j * x := by
  unfold charge center; ring

lemma intercept_eq (θ x : ℝ) (j : J) :
    b.intercept θ x j = b.intercept θ 0 j + b.bonus j * x := by
  rw [intercept, intercept, bonus, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [charge_zero, charge_eq]; ring

variable {b} {θ Q δ ε η ρ m V c : ℝ}

namespace Law

lemma bonus (h : b.Law δ) (j) : 0 ≤ b.bonus j :=
  sum_nonneg fun _ _ => mul_nonneg (h.cap.nonneg ..) (mul_nonneg (h.width _) (h.load _))

lemma weight (h : b.Law δ) (j) : 0 ≤ b.weight j :=
  mul_nonneg (h.width _) (h.rod _)

lemma charge_left (h : b.Law δ) (j) {x} (hx : -θ ≤ x) (hθ : 0 ≤ θ) : 0 ≤ b.charge θ x j := by
  refine mul_nonneg (h.width j) ?_
  linear_combination mul_le_mul_of_nonneg_left hx (h.load j) +
    mul_le_mul_of_nonneg_right (h.small j) hθ

lemma charge_right (h : b.Law δ) (j) {x} (hx : x ≤ Q - θ) (hθ : θ ≤ Q) :
    b.charge θ x j ≤ b.width j * Q := by
  apply mul_le_mul_of_nonneg_left _ (h.width j)
  linear_combination mul_le_mul_of_nonneg_left hx (h.load j) +
    mul_le_mul_of_nonneg_right (h.small j) (sub_nonneg.mpr hθ)

lemma center_nonneg (h : b.Law δ) (hθ : 0 ≤ θ) (j) :
    0 ≤ b.center θ j := mul_nonneg (h.width j) hθ

lemma intercept_nonneg (h : b.Law δ) (hθ : 0 ≤ θ) (j) : 0 ≤ b.intercept θ 0 j :=
  sum_nonneg fun _ _ => mul_nonneg (h.cap.nonneg ..) (b.charge_zero .. ▸ h.center_nonneg hθ _)

lemma intercept_mono (h : b.Law δ) (j) : Monotone fun θ => b.intercept θ 0 j :=
  fun _ _ hθ => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (by rw [charge_zero, charge_zero]; exact mul_le_mul_of_nonneg_left hθ (h.width k))
    (h.cap.nonneg ..)

lemma intercept_mono_right (h : b.Law δ) (θ j) : Monotone fun x => b.intercept θ x j :=
  fun x y e => by
    dsimp only
    rw [b.intercept_eq _ x, b.intercept_eq _ y]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (h.bonus j))

lemma clean_need (h : b.Law δ) (hw : b.Warm η ε)
    (j : J) (hc : b.hit j ≤ 2 * c - b.load j * V + η) :
    b.need θ m ε j ≤ b.clean θ m c j - b.cost θ V j := by
  have g : b.bonus j * b.hit j - b.rod j * ε ≤ b.bonus j * (2 * c - b.load j * V) := by
    linear_combination mul_le_mul_of_nonneg_left hc (h.bonus j) + hw j
  unfold need cross clean cost center
  linear_combination mul_le_mul_of_nonneg_left g (h.width j)

/-- No covariance condition needed if bonus zero (ordinary branch). -/
lemma dry_need (h : b.Law δ) (hε : 0 ≤ ε) (j : J) (hn : b.bonus j = 0) :
    b.need θ m ε j ≤ b.clean θ m c j - b.cost θ V j := by
  unfold need cross clean cost center
  rw [hn]
  linear_combination mul_nonneg (h.width j) (mul_nonneg (h.rod j) hε)

lemma crude_need (h : b.Law δ) (he : b.Mild Q ε)
    (hm : 0 ≤ m) (j : J) (hn : b.bonus j = 0) :
    b.need θ m ε j ≤ b.crude θ Q j - b.cost θ V j := by
  have g : b.d j j * b.width j * (2 * θ * Q - θ^2 - m) ≤ b.rod j * ε := by
    refine le_trans ?_ (he j)
    calc
      _ ≤ b.d j j * b.width j * (2 * Q^2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (θ-Q), sq_nonneg Q, hm]) (mul_nonneg (h.cap.nonneg ..) (h.width j))
      _ = _ := by ring
  unfold need cross crude cost center
  rw [hn]
  linear_combination mul_le_mul_of_nonneg_left g (h.width j)

lemma rebate (h : b.Law δ) (hm : 0 ≤ m) (hm' : m ≤ 1) (j) :
    b.rod j * ((δ - b.row j) * m - b.fee j) ≤
      b.bonus j * b.hit j - b.d j j * b.width j * m := by
  have g := add_nonneg (mul_nonneg (h.rod j) (h.fee j)) (mul_nonneg (h.bonus j) (h.hit j))
  linear_combination mul_le_mul_of_nonneg_left (h.rent j) hm +
    mul_le_mul_of_nonneg_right hm' g

lemma curve (h : b.Law δ) (ht : b.Tight δ ρ Q ε)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hθ : 0 ≤ θ) (hq : θ ≤ Q) (hr : 1 ≤ ρ) (j) :
    (ρ - 1) * (b.cross θ j + b.weight j * ((δ - b.row j) * m - b.fee j)) ≤
      b.weight j * ε := by
  let x := Q * b.intercept Q 0 j
  have hx : b.cross θ j ≤ b.width j * x := by
    calc
      _ ≤ b.center θ j * b.intercept Q 0 j :=
        mul_le_mul_of_nonneg_left
          ((sub_le_self _ (mul_nonneg (h.cap.nonneg ..) (h.center_nonneg hθ j))).trans
            (h.intercept_mono _ hq)) (h.center_nonneg hθ j)
      _ ≤ _ := by
        unfold center x
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq
          (h.intercept_nonneg (hθ.trans hq) j)) (h.width j)
  let y := max (δ - b.row j) 0
  have hy : (δ - b.row j) * m - b.fee j ≤ y :=
    (sub_le_self _ (h.fee j)).trans (by
      simpa using
        mul_le_mul (show δ - b.row j ≤ y from le_max_left ..) hm' hm (le_max_right ..))
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hx (mul_le_mul_of_nonneg_left hy (h.weight j))) (sub_nonneg.mpr hr)) ?_
  unfold x y Book.weight
  linear_combination mul_le_mul_of_nonneg_left (ht j) (h.width j)

lemma pays (h : b.Law δ) (ht : b.Tight δ ρ Q ε)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hθ : 0 ≤ θ) (hq : θ ≤ Q) (hr : 1 ≤ ρ) (he : 0 ≤ ε) (j) :
    ρ * b.cross θ j - b.need θ m ε j ≤
      ρ * b.weight j * (b.fee j + 2 * ε - (δ - b.row j) * m) := by
  have h₁ := h.curve ht hm hm' hθ hq hr j
  have h₂ := mul_le_mul_of_nonneg_right hr (mul_nonneg (h.weight j) he)
  unfold need
  unfold Book.weight at h₁ h₂ ⊢
  linear_combination h₁ + 2 * h₂ +
    mul_le_mul_of_nonneg_left (h.rebate hm hm' j) (h.width j)

end Law

open scoped BigOperators

variable {N : Type*}

/-- Twice scalar internal loss per normalized units. -/
def inside (b : Book J) (θ : ℝ) (j : J) := b.weight j * b.row j * θ ^ 2

/-- Summing the ledger with internal bound. Rank unit `u`. (S) scalar loss,
(X) actual loss, (x) actual internal losses. -/
theorem Law.bound (h : b.Law δ) (ht : b.Tight δ ρ Q ε)
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 1 ≤ ρ) (he : 0 ≤ ε)
    {u : ℝ} (hu : 0 ≤ u)
    {s : Finset N} (hs : s.Nonempty)
    {θ : N → ℝ} (h₀ : ∀ k ∈ s, 0 ≤ θ k) (hQ : ∀ k ∈ s, θ k ≤ Q)
    {S X : N → ℝ} {x : N → J → ℝ} {A : ℝ}
    (scalar : ∀ k ∈ s, 2 * S k = u * ρ * ∑ j, (b.inside (θ k) j + b.cross (θ k) j))
    (external : ∀ k ∈ s, u * ∑ j, b.need (θ k) m ε j ≤ 2 * (X k - ∑ j, x k j))
    (intern : ∀ j, 𝔼 k ∈ s, (u * ρ * b.inside (θ k) j - 2 * x k j) ≤
      u * ρ * b.weight j * (A + ε - b.row j * m)) :
    𝔼 k ∈ s, (2 * (S k - X k)) ≤
      ∑ j, u * ρ * b.weight j * (b.fee j + A + 3 * ε - δ * m) := by
  let int k j := u * ρ * b.inside (θ k) j - 2 * x k j
  let rem j := u * ρ * b.weight j * (b.fee j + 2 * ε - (δ - b.row j) * m)
  calc
    _ ≤ 𝔼 k ∈ s, ∑ j, (int k j + rem j) := ?_
    _ ≤ _ := by
      rw [expect_sum_comm]
      apply sum_le_sum
      intro j _
      rw [expect_add_distrib, expect_const hs]
      unfold int rem
      linear_combination intern j
  apply expect_le_expect
  intro k hk
  calc
    _ ≤ ∑ j, (int k j + (u * ρ * b.cross (θ k) j - u * b.need (θ k) m ε j)) := by
      have hh := scalar k hk
      rw [sum_add_distrib] at hh
      unfold int
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      linear_combination hh + external k hk
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      refine add_le_add le_rfl ?_
      unfold rem
      linear_combination mul_le_mul_of_nonneg_left
        (h.pays ht hm hm' (h₀ k hk) (hQ k hk) hr he j) hu

end Book

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
