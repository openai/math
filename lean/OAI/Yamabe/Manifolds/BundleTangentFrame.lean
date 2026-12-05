module

public import OAI.Yamabe.Manifolds.BundleTangent
public import OAI.Yamabe.Manifolds.ProductModel

namespace OAI

/-!
# Tangent frame
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set

namespace Yamabe.Manifolds

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ∞} {s : Set X} {x : X}

variable {y : X}

theorem tangentBundle_frame_of_eq {L : E ≃L[ℝ] E} (h : diff (coord x) y = (L : E →L[ℝ] E)) :
    (tangentBundle X).frame x y = L.symm := by
  have hi : (diff (coord x) y).IsInvertible := ⟨L, h.symm⟩
  have he : hi.choose = L := ContinuousLinearEquiv.coe_injective (hi.choose_spec.trans h)
  simp only [tangentBundle, dite_eq_left hi, he]

theorem tangentBundle_frame [RegularModel X 1] (hy : y ∈ chartSource x) :
    (tangentBundle X).frame x y = (coordDiff x hy).symm := tangentBundle_frame_of_eq rfl

theorem coe_tangentBundle_frame [RegularModel X 1] (hy : y ∈ chartSource x) :
    ((tangentBundle X).frame x y : E →L[ℝ] E) = diffWithin (chartInverse x) (chartImage x) (fullChart x y) := by
  rw [tangentBundle_frame hy]; rfl

theorem coe_tangentBundle_frame_symm [RegularModel X 1] (hy : y ∈ chartSource x) :
    ((tangentBundle X).frame x y).symm.toContinuousLinearMap = diff (coord x) y := by
  rw [tangentBundle_frame hy]; rfl

@[simp] theorem tangentBundle_frame_self [RegularModel X 0] (x : X) : (tangentBundle X).frame x x = 1 :=
  tangentBundle_frame_of_eq (L := 1) (diff_coord_self x)

theorem tangentBundle_self (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    tangentBundle E = 1 := by
  apply Bundle.ext
  funext x y
  exact tangentBundle_frame_of_eq (L := 1) (x := x) (diff_coord_self y)

end Yamabe.Manifolds

end

end

end OAI
