module

public import OAI.NumberTheory.Langlands.LMS.GradingDefs
public import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Grading

/-!
# Uniform control of operations

Record standard bounds in a form convenient for closure arguments.
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open scoped NNReal

variable {C : Ac} [Tensor C] [Rows C] {A B D : Row C}

/-- Uniform Lipschitz bound and pointwise bound at zero. -/
@[expose]
def Controlled (φ : (S : LMS C) → S A → S B → S D) : Prop :=
  (∃ K : ℝ≥0, ∀ S, LipschitzWith K (Function.uncurry (φ S))) ∧
    ∃ c : ℝ, ∀ S, dist (φ S 0 0) 0 ≤ c

namespace Controlled

lemma shift (A : Row C) (r : ℝ) :
    Controlled (fun S (x : S A) (_ : S A) => shift x r) := by
  refine ⟨⟨1, fun S => ?_⟩, |r|, fun S => ?_⟩
  · exact LipschitzWith.of_dist_le_mul fun x y => by
      simp only [Function.uncurry, BTMetric.dist_shift_shift, NNReal.coe_one, one_mul,
        Prod.dist_eq]
      exact le_max_left ..
  · rw [BTMetric.dist_shift_self, mass, Real.sqrt_one, one_mul]

lemma sup (A : Row C) : Controlled (fun S (x y : S A) => x ⊔ y) :=
  ⟨⟨2, fun _ => BTMetric.lipschitz_sup⟩, 0, by simp⟩

lemma inf (A : Row C) : Controlled (fun S (x y : S A) => x ⊓ y) :=
  ⟨⟨2, fun _ => BTMetric.lipschitz_inf⟩, 0, by simp⟩

lemma act (e : A.Iso B) : Controlled (fun S x (_ : S A) => S.act e x) := by
  refine ⟨⟨1, fun S => ?_⟩, 0, by simp⟩
  exact LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Function.uncurry, dist_act, NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_left ..

lemma sum (h : A.Same B) : Controlled (fun S => S.sum h) :=
  ⟨⟨1, fun S => S.lipschitz_sum h⟩, 0, by simp⟩

lemma mul (A B : Row C) : Controlled (fun S (x : S A) (y : S B) => S.mul x y) :=
  ⟨⟨2, fun S => S.lipschitz_mul A B⟩, 0, by simp⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma proj (h : A.Same B) :
    Controlled (fun S x (_ : S h.sum) => S.proj h x) := by
  refine ⟨⟨⟨√(h.sum.dim / A.dim), by positivity⟩, fun S => ?_⟩, 0, by simp⟩
  exact LipschitzWith.of_dist_le_mul fun x y =>
    ((S.lipschitz_proj h).dist_le_mul x.1 y.1).trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.dist_eq]; exact le_max_left ..) (by positivity))

end Controlled

end OAI.NumberTheory.Langlands.LMS
