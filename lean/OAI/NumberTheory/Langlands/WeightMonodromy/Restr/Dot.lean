module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Basic algebra of width, depth and degree

Also widening while preserving hubs, and trimming to a given depth cost.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open Finset

variable {V A G : Type} (W : World V A G)

theorem World.hub_mono (v) : Monotone (W.hub v) := by
  intro x y h
  unfold hub
  cases W.addr v with
  | none => exact le_rfl
  | some i => exact h i

section width

variable [Fintype A]

theorem width_zero : width (0 : A → ℝ) = 0 := by simp [width]

theorem width_add (x y : A → ℝ) : width (x + y) = width x + width y := by
  simp only [width, Pi.add_apply, sum_add_distrib]

theorem width_sub (x y : A → ℝ) : width (x - y) = width x - width y := by
  simp only [width, Pi.sub_apply, sum_sub_distrib]

theorem width_neg (x : A → ℝ) : width (-x) = -width x := by
  simp only [width, Pi.neg_apply, sum_neg_distrib]

theorem width_single [DecidableEq A] (i : A) (t : ℝ) :
    width (Pi.single i t) = t := by
  simp [width, Pi.single_apply]

theorem width_mono : Monotone (width (A := A)) :=
  fun _ _ h => sum_le_sum fun i _ => h i

/-- Increase the width using a spare address. -/
theorem World.exists_widen (h : ∃ i, ∀ v, W.addr v ≠ some i)
    {x} {H : ℝ} (hx : width x ≤ H) :
    ∃ y ≥ x, width y = H ∧ ∀ v, W.hub v y = W.hub v x := by
  classical
  obtain ⟨i, hi⟩ := h
  refine ⟨x + Pi.single i (H - width x), ?_, ?_, fun v => ?_⟩
  · refine le_add_of_nonneg_right fun j => ?_
    rw [Pi.zero_apply, Pi.single_apply]
    exact ite_nonneg (sub_nonneg.mpr hx) le_rfl
  · rw [width_add, width_single, add_sub_cancel]
  · unfold hub
    cases e : W.addr v with
    | none => rfl
    | some j =>
      have hji : j ≠ i := fun he => hi v (by rw [e, he])
      simp [hji]

end width

namespace World

variable [Fintype V]

theorem dot_zero : W.dot 0 = 0 := by simp [dot]

theorem dot_add (a b) : W.dot (a + b) = W.dot a + W.dot b := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_neg (a) : W.dot (-a) = -W.dot a := by
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem dot_sub (a b) : W.dot (a - b) = W.dot a - W.dot b := by
  rw [sub_eq_add_neg, dot_add, dot_neg]; rfl

theorem dot_smul (t : ℝ) (a) : W.dot (t • a) = t * W.dot a := by
  rw [dot, dot, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem dot_single [DecidableEq V] (v : V) (t : ℝ) :
    W.dot (Pi.single v t) = W.n v * t := by
  simp [dot, Pi.single_apply]

theorem degree_zero : W.degree 0 = 0 := by rw [degree, dot_zero, neg_zero]

theorem degree_add (a b) : W.degree (a + b) = W.degree a - W.dot b := by
  rw [degree, dot_add, neg_add]
  rfl

theorem degree_sub (a b) : W.degree (a - b) = W.degree a + W.dot b := by
  rw [sub_eq_add_neg, degree_add, dot_neg, sub_neg_eq_add]

/-- Trim to a given depth cost. -/
theorem trim {a} (ha : 0 ≤ a) {r} (hr : 0 ≤ r) (hr' : r ≤ W.dot a) :
    ∃ b, 0 ≤ b ∧ b ≤ a ∧ W.dot b = r := by
  rcases hr.eq_or_lt with h | h
  · exact ⟨0, le_rfl, ha, W.dot_zero.trans h⟩
  have hd := h.trans_le hr'
  refine ⟨(r / W.dot a) • a, ?_, ?_, ?_⟩
  · exact fun v => mul_nonneg (div_nonneg hr hd.le) (ha v)
  · exact fun v => mul_le_of_le_one_left (ha v) ((div_le_one hd).mpr hr')
  · rw [dot_smul, div_mul_cancel₀ _ hd.ne']

variable (hn : ∀ v, 0 < W.n v)
include hn

theorem dot_mono : Monotone W.dot :=
  fun _ _ h => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hn v).le

theorem dot_nonneg {a} (ha : 0 ≤ a) : 0 ≤ W.dot a := by
  simpa only [dot_zero] using W.dot_mono hn ha

theorem degree_anti : Antitone W.degree :=
  fun _ _ h => neg_le_neg (W.dot_mono hn h)

end World
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
