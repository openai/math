module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.BTMetric.Interval
import OAI.NumberTheory.Langlands.LMS.ShearLe

/-! Solar maps are monotone (shear criterion). -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.Solar

variable {C : Ac} [Tensor C] [Rows C] {s t : Bool}
  {S : LMS C s} {T : LMS C t}
  {A : Row C} (e : S.Solar T)

@[simp] theorem map_zero (A) : e (0 : S A) = 0 :=
  dist_eq_zero.mp ((e.dist_zero 0).trans (dist_self 0))

@[simp] theorem rk_map (x : S A) : rk (e x) = rk x := by
  have h := BTMetric.dist_shift_left_sq (e x) 0 1
  rw [← e.map_shift, dist_zero, dist_zero, BTMetric.dist_shift_left_sq, S.mass, T.mass,
    S.rk_zero, T.rk_zero] at h
  linarith

theorem monotone (A) : Monotone (e.toFun : S A → T A) := by
  intro x y h
  rw [← T.shear_sum_eq_iff, ← e.map_sum, ← e.map_act, (S.shear_sum_eq_iff x y).mpr h]

theorem map_inf_of_dist {x y : S A} (h : dist (e x) (e y) = dist x y) :
    e (x ⊓ y) = e x ⊓ e y :=
  (BTMetric.map_inf_sup_of_dist (e.monotone _) e.dist_le h).1

theorem map_sup_of_dist {x y : S A} (h : dist (e x) (e y) = dist x y) :
    e (x ⊔ y) = e x ⊔ e y :=
  (BTMetric.map_inf_sup_of_dist (e.monotone _) e.dist_le h).2

end OAI.NumberTheory.Langlands.LMS.Solar
