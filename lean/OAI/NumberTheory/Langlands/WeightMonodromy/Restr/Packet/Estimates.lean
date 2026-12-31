module

public import OAI.NumberTheory.Langlands.CAT0Defs
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Two estimation lemmas (CAT orthant rigidity, repeated halving)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

section CAT

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X]

/--
Suppose mapping a ray midpoint-linearly to a CAT space, distances to O
grow at least at some rate. Then the endpoint distance admits the corresponding
lower bound. Only the doubling instances of the midpoint rule are needed here.
-/
theorem speed_lower (o : X) (x : ℝ → X) (v : ℝ)
    (hscale : ∀ t, 0 ≤ t → v * t ≤ dist (x t) o)
    (hdbl : ∀ t, 0 ≤ t → interp (x 0) (x (2*t)) (1/2) = x t) :
    v ≤ dist (x 1) (x 0) := by
  have h (n : ℕ) : dist (x (2^n)) (x 0) = 2^n * dist (x 1) (x 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← ih]
      have he := dist_interp_left (x 0) (x (2*2^n)) (t := 1/2) (by norm_num) (by norm_num)
      rw [hdbl _ (by positivity), dist_comm (x 0)] at he
      linear_combination -2 * he
  by_contra! hv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (dist (x 0) o / (v - dist (x 1) (x 0))) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (sub_pos.mpr hv)] at hn
  apply hn.not_ge
  rw [mul_sub, ← h]
  linear_combination hscale (2^n) (by positivity) + dist_triangle (x (2^n)) (x 0) o

/-- A midpoint-affine realization of an orthant retaining squared distances to one point
is isometric across axes. -/
theorem orthant_axes (o : X) (f : ℝ → ℝ → X) (u v : ℝ)
    (hrad : ∀ ⦃a b⦄, 0 ≤ a → 0 ≤ b → dist (f a b) o ^ 2 = u * a^2 + v * b^2)
    (hmid : ∀ ⦃a b c d⦄, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      interp (f a b) (f c d) (1/2) = f ((a+c)/2) ((b+d)/2)) :
    dist (f 1 0) (f 0 1) ^ 2 = u + v := by
  have hle {a b c d} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      dist (f a b) (f c d) ^ 2 ≤ u * (c-a)^2 + v * (d-b)^2 := by
    have h := dist_interp_sq_le (f a b) (f c d) o (t := 1/2) (by norm_num) (by norm_num)
    rw [hmid ha hb hc hd, hrad (by positivity) (by positivity), hrad ha hb, hrad hc hd] at h
    linear_combination 4 * h
  refine le_antisymm ?_ ?_
  · linear_combination hle zero_le_one le_rfl le_rfl zero_le_one
  -- Lower bound two positive-direction distances by extending those segments.
  have hor : dist (f 1 0) o ≤ dist (f 1 1) (f 0 1) := by
    refine speed_lower o (fun t => f t 1) _ (fun t ht => ?_) (fun t ht => ?_)
    · refine le_of_sq_le_sq ?_ dist_nonneg
      rw [mul_pow, hrad zero_le_one le_rfl, hrad ht zero_le_one]
      linear_combination sq_nonneg (dist (f 0 1) o) + hrad le_rfl zero_le_one
    · rw [hmid le_rfl zero_le_one (by positivity) zero_le_one]
      congr 1 <;> ring
  have ver : dist (f 0 2) o ≤ dist (f 1 0) (f 1 2) := by
    rw [dist_comm (f 1 0)]
    convert speed_lower o (fun t => f 1 (2*t)) (dist (f 0 2) o) ?_ ?_ using 1
    · norm_num
    · intro t ht
      refine le_of_sq_le_sq ?_ dist_nonneg
      rw [mul_pow, hrad le_rfl (by norm_num), hrad zero_le_one (by positivity)]
      linear_combination sq_nonneg (dist (f 1 0) o) + hrad zero_le_one le_rfl
    · intro t ht
      rw [hmid zero_le_one (by norm_num) zero_le_one (by positivity)]
      congr 1 <;> ring
  have h₁ := pow_le_pow_left₀ dist_nonneg hor 2
  have h₂ := pow_le_pow_left₀ dist_nonneg ver 2
  rw [hrad zero_le_one le_rfl] at h₁
  rw [hrad le_rfl (by norm_num)] at h₂
  have h := dist_interp_sq_le (f 1 0) (f 1 2) (f 0 1) (t := 1/2) (by norm_num) (by norm_num)
  rw [hmid zero_le_one le_rfl zero_le_one (by norm_num)] at h
  norm_num at h
  linear_combination 2*h + 2*h₁ + h₂/2
    + hle zero_le_one (by norm_num : (0:ℝ) ≤ 2) le_rfl zero_le_one

end CAT

section Halving

/--
Repeated-halving trick to squeeze additive quantities to zero.

For us `X` ranges over variable cells in one phase period; `D` is a discrepancy
from a purported value; `B` is usually a product of horizontal mass and vertical
uncertainty, so that splitting in two (halving the uncertainty) halves the total
bound. No uniform choice of grids or countable-additivity needed.
-/
theorem squeeze_halving {X : Sort*} (P : X → Prop) (D B : X → ℝ)
    (start : ∀ x, P x → D x ≤ B x)
    (split : ∀ x, P x → ∃ y z, P y ∧ P z ∧ D x ≤ D y + D z ∧
      2 * (B y + B z) ≤ B x)
    (x : X) (hx : P x) : D x ≤ 0 := by
  have all (n : ℕ) : 2^n * D x ≤ B x := by
    induction n generalizing x with
    | zero => simpa using start x hx
    | succ n ih =>
      obtain ⟨y,z,hy,hz,h,h'⟩ := split x hx
      rw [pow_succ', mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h'
      calc
        _ ≤ 2^n * (D y + D z) := mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ B y + B z := by rw [mul_add]; exact add_le_add (ih y hy) (ih z hz)
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B x / D x) (by norm_num : (1:ℝ) < 2)
  exact hn.not_ge ((le_div_iff₀ h).mpr (all n))

end Halving

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
