module

public import OAI.Yamabe.Manifolds.TorusBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OAI

/-!
Circle character as a complex-valued function.
-/

open scoped Real

public section
noncomputable section
namespace Yamabe.Manifolds

variable {n : ℕ∞}

lemma smooth_toCircle :
    Smooth n (fun x : UnitAddCircle => (AddCircle.toCircle x : ℂ)) := by
  rw [smooth_via_circle_iff, smooth_iff]
  simp only [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

@[jet]
lemma SmoothWithin.toCircle {X : Type*} [TopologicalSpace X] [Space X]
    {f : X → UnitAddCircle} {s x} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => (AddCircle.toCircle (f y) : ℂ)) s x :=
  smooth_toCircle.comp_smoothWithin hf

lemma diff_toCircle (x : UnitAddCircle) (v : ℝ) :
    diff (fun y : UnitAddCircle => (AddCircle.toCircle y : ℂ)) x v =
      (AddCircle.toCircle x : ℂ) * (2 * (π : ℝ) * Complex.I) * v := by
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : UnitAddCircle) = x := ⟨_, coe_circleLog x⟩
  rw [diff_at_coe_circle]
  simp only [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  rw [((((hasDerivAt_id' t).const_mul (2*π)).ofReal_comp.mul_const
    Complex.I).cexp.hasFDerivAt).fderiv]
  simp
  exact mul_comm ..

end Yamabe.Manifolds

end

end

end OAI
