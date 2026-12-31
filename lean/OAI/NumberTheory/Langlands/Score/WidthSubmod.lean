module

public import OAI.NumberTheory.Langlands.Score.WidthBounds
import OAI.NumberTheory.Langlands.Score.PairSuper
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Width is a submodular Lipschitz seminorm
-/

public section

namespace OAI.NumberTheory.Langlands.Score

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {I : Type*}

section

variable [Finite I] (X : I → C)

theorem charge_sup (x y : I → ℝ) :
    charge X (x ⊔ y) = charge X x ⊔ charge X y := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_charge, ge_sup, ge_charge, ge_charge, ← Sb.face_union]
  exact congrArg _ (Set.ext fun _ => by simp)

theorem charge_inf (x y : I → ℝ) :
    charge X (x ⊓ y) = charge X x ⊓ charge X y := by
  refine Score.ext (funext fun t => ?_)
  rw [ge_charge, ge_inf, ge_charge, ge_charge, ← Sb.face_inter]
  exact congrArg _ (Set.ext fun _ => by simp)

variable {X} {F : Score (Sb (bipro X))}

theorem width_submod (hf : F.L2) (x y : I → ℝ) :
    F.width (x ⊔ y) + F.width (x ⊓ y) ≤ F.width x + F.width y := by
  have h (x y : I → ℝ) :
      F.npair (charge X x) + F.npair (charge X y) ≤
      F.npair (charge X (x ⊔ y)) + F.npair (charge X (x ⊓ y)) := by
    unfold npair
    rw [← add_div, ← add_div, charge_sup, charge_inf]
    exact div_le_div_of_nonneg_right (pair_super hf (l2_charge ..) (l2_charge ..)) (rk_nonneg _)
  unfold width
  rw [neg_sup, neg_inf]
  linarith [h x y, h (-x) (-y)]

end

variable [Fintype I] {X : I → C} {F : Score (Sb (bipro X))}

theorem lipschitzWith_width (hf : F.L2) :
    LipschitzWith (2 * F.nd1 0).toNNReal F.width := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  refine (width_abs_sub_le hf _ _).trans ?_
  have h := abs_width_sub_le_d1 hf (show (0 : Score (Sb (bipro X))).L2 from
    (bounded_constant 0).l2) (x := x - y) (norm_nonneg (x - y)) (fun i => by
      simpa using norm_le_pi_norm (x - y) i)
  rw [zero_width, sub_zero, mul_right_comm] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right
    (by simp) (norm_nonneg _)))

theorem continuous_width (hf : F.L2) : Continuous F.width :=
  (lipschitzWith_width hf).continuous

end OAI.NumberTheory.Langlands.Score
