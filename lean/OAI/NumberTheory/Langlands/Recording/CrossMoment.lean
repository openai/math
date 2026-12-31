module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Cross moments: composable Cauchy–Schwarz bounds -/

public section
namespace OAI.NumberTheory.Langlands.Recording

/-- Cross moment bound relative to given (bounds on) second moments.
A positive-semidefinite 2×2 matrix. -/
@[expose] def CrossMoment (a x y : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ x * (t * t) + 2*a * t + y

namespace CrossMoment

lemma prod (b c : ℝ) : CrossMoment (b*c) (b^2) (c^2) := by
  intro t
  linarith only [sq_nonneg (b*t + c)]

variable {a x y : ℝ}

lemma mono (h : CrossMoment a x y) {x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    CrossMoment a x' y' := fun t =>
  (h t).trans (add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_right hx (mul_self_nonneg _)) _) hy)

lemma scale (h : CrossMoment a x y) {c : ℝ} (hc : 0 ≤ c) :
    CrossMoment (c*a) (c*x) (c*y) := by
  intro t
  linarith only [mul_nonneg hc (h t)]

lemma sq_le (h : CrossMoment a x y) : a^2 ≤ x * y := by
  have := discrim_le_zero h
  unfold discrim at this
  linarith

lemma abs_le (h : CrossMoment a x y) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : x ≤ b^2) (hy : y ≤ c^2) :
    |a| ≤ b*c :=
  le_of_sq_le_sq (by rw [sq_abs, mul_pow]; exact (h.mono hx hy).sq_le) (mul_nonneg hb hc)

lemma abs_le_of_one (h : CrossMoment a x y) {c : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ 1) (hy : y ≤ c^2) :
    |a| ≤ c := by simpa using h.abs_le zero_le_one hc (by simpa) hy

open scoped BigOperators

variable {I : Type*} [Fintype I] {A X Y : I → ℝ}

lemma sum (h : ∀ i, CrossMoment (A i) (X i) (Y i)) :
    CrossMoment (∑ i, A i) (∑ i, X i) (∑ i, Y i) := by
  intro t
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => h i t

lemma weighted {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, CrossMoment (A i) (X i) (Y i)) :
    CrossMoment (∑ i, w i * A i) (∑ i, w i * X i) (∑ i, w i * Y i) :=
  sum fun i => (h i).scale (hw i)

lemma expect (h : ∀ i, CrossMoment (A i) (X i) (Y i)) :
    CrossMoment (𝔼 i, A i) (𝔼 i, X i) (𝔼 i, Y i) := by
  intro t
  simp_rw [Finset.mul_expect, Finset.expect_mul, ← Finset.expect_add_distrib]
  exact Finset.expect_nonneg fun i _ => h i t

lemma sq_weighted_le {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i ≤ 1) (f : I → ℝ) :
    (∑ i, w i * f i)^2 ≤ ∑ i, w i * (f i)^2 := by
  have g := weighted hw fun i => prod 1 (f i)
  simp only [one_pow, one_mul, mul_one] at g
  simpa using (g.mono h le_rfl).sq_le

end CrossMoment
end OAI.NumberTheory.Langlands.Recording
