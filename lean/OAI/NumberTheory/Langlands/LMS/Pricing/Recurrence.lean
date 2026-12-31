module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Balance recurrence

An elementary substitute for binomial estimates in Paper 1 Q:balance
and Paper 7 wave-gaussian G3.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS.Pricing

/-- Sufficient conditions on attainable comparison costs at nodes of a
quadrant grid. Interior comparisons peel one copy on each branch, making
a direct sum with average cost. On axes, just need linear growth. -/
structure Recurrence (p q : ℝ) (P : ℕ → ℕ → ℝ → Prop) : Prop where
  left : ∃ C, ∀ k, P k 0 (k * C)
  right : ∃ C, ∀ l, P 0 l (l * C)
  step {k l a b} : P k (l + 1) a → P (k + 1) l b → P (k + 1) (l + 1) (p * a + q * b)

private noncomputable def barrier (p q : ℝ) (k l : ℕ) :=
  (q * k - p * l) ^ 2 + p * q * (k + l : ℝ)

variable {p q : ℝ} {P : ℕ → ℕ → ℝ → Prop}

private theorem barrier_back (hpq : p + q = 1) (k l : ℕ) :
    p * barrier p q k (l + 1) + q * barrier p q (k + 1) l =
      barrier p q (k + 1) (l + 1) := by
  rw [show q = 1 - p by linarith]
  unfold barrier
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
  ring

private theorem barrier_forward (hpq : p + q = 1) (k l : ℕ) :
    p * barrier p q (k + 1) l + q * barrier p q k (l + 1) =
      barrier p q k l + 2 * p * q := by
  rw [show q = 1 - p by linarith]
  unfold barrier
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
  ring

private theorem linear_bound (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ b, ∀ t : ℝ, t * C ≤ a * t ^ 2 + b := by
  obtain ⟨d, hd⟩ : ∃ d, C = a * d := ⟨_, (mul_div_cancel₀ _ ha.ne').symm⟩
  refine ⟨a * (d / 2) ^ 2, fun t => ?_⟩
  rw [hd]
  linarith only [mul_nonneg ha.le (sq_nonneg (t - d / 2))]

private theorem barrier_cost (h : Recurrence p q P)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b, ∀ k l, ∃ c, P k l c ∧ K * c ≤ ε * barrier p q k l + b := by
  obtain ⟨C, hC⟩ := h.left
  obtain ⟨D, hD⟩ := h.right
  obtain ⟨a, ha⟩ := linear_bound (K * C) (show 0 < ε * q ^ 2 by positivity)
  obtain ⟨b, hb⟩ := linear_bound (K * D) (show 0 < ε * p ^ 2 by positivity)
  refine ⟨max a b, ?_⟩
  intro k
  induction k with
  | zero =>
    intro l
    refine ⟨_, hD l, ?_⟩
    rw [barrier, Nat.cast_zero]
    linarith only [hb l, le_max_right a b,
      show 0 ≤ ε * p * q * l by positivity]
  | succ k ih =>
    intro l
    induction l with
    | zero =>
      refine ⟨_, hC (k + 1), ?_⟩
      rw [barrier, Nat.cast_zero]
      linarith only [ha k.succ, le_max_left a b,
        show 0 ≤ ε * p * q * k.succ by positivity]
    | succ l ih' =>
      obtain ⟨x, px, hx⟩ := ih (l + 1)
      obtain ⟨y, py, hy⟩ := ih'
      refine ⟨_, h.step px py, ?_⟩
      rw [← barrier_back hpq]
      linarith only [mul_le_mul_of_nonneg_left hx hp.le,
        mul_le_mul_of_nonneg_left hy hq.le, congrArg (· * max a b) hpq]

/-- A bounded above grid function cannot have uniformly
positive forward drift. -/
private theorem drift (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (f : ℕ → ℕ → ℝ) {b δ : ℝ} (hb : ∀ k l, f k l ≤ b)
    (hd : ∀ k l, f k l + δ ≤ p * f (k + 1) l + q * f k (l + 1)) :
    δ ≤ 0 := by
  let s := Set.range (Function.uncurry f)
  have hs : BddAbove s := by
    use b
    rintro _ ⟨_, rfl⟩
    apply hb
  have le (k l) : f k l ≤ sSup s := le_csSup hs ⟨(k, l), rfl⟩
  suffices sSup s ≤ sSup s - δ by linarith
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨k, l⟩, rfl⟩
  change f k l ≤ _
  linarith only [hd k l, mul_le_mul_of_nonneg_left (le (k + 1) l) hp.le,
    mul_le_mul_of_nonneg_left (le k (l + 1)) hq.le, congrArg (· * sSup s) hpq]

/-- If all attainable comparison costs pay a linear fee, then the fee
must be nonpositive on the balanced diagonal. The quadratic barrier
overwhelms linear costs at the axes and propagates by exact averaging.
Its forward drift can be made arbitrarily small. -/
theorem Recurrence.balance (h : Recurrence p q P)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (K D E : ℝ) (hcost : ∀ k l c, P k l c → k * D + l * E ≤ K * c) :
    p * D + q * E ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hbar : ε * (2 * p * q) ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p, sq_nonneg q]) hε.le
  suffices p * D + q * E - ε * (2 * p * q) ≤ 0 by linarith
  obtain ⟨b, hb⟩ := barrier_cost h hp hq hpq K hε
  refine drift hp hq hpq (fun k l => k * D + l * E - ε * barrier p q k l) (b := b) ?_ ?_
  · intro k l
    obtain ⟨c, hc, le⟩ := hb k l
    linarith only [hcost k l c hc, le]
  · intro k l
    push_cast
    linarith only [congrArg (ε * ·) (barrier_forward hpq k l),
      congrArg (· * (k * D + l * E)) hpq]

end OAI.NumberTheory.Langlands.LMS.Pricing
