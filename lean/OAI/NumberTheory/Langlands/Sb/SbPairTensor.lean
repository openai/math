module

public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.Sb.Prod
import OAI.NumberTheory.Langlands.AFProd
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Independent rectangles are tensor products; distributivity on subobjects. -/

public section

namespace OAI.NumberTheory.Langlands.Sb
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {X Y : C} (U : Sb X) (V : Sb Y)

theorem rect_eq_tensor : (pair X Y).rect U V = U.tensor V :=
  (U.tensor_eq_inf V).symm

theorem rk_tensor : rk (U.tensor V) = rk U * rk V := by
  rw [tensor_eq_inf, rk_cyl_inf]

end OAI.NumberTheory.Langlands.Sb

namespace OAI.NumberTheory.Langlands.Sb
open scoped Ac

variable {C : Ac} [Abel C] [SemTensor C] [TensorRightExact C]
variable {X Y Z : C} (U : Sb X) (V : Sb Y) (W : Sb Z)

theorem prod_tensor :
    ((tRight Z).bipIso X Y).hom.push ((U.prod V).tensor W) =
      (U.tensor W).prod (V.tensor W) := by
  refine (tRight Z).push_bipIso_of_functorial (fun _ S => S.tensor W) ?_ U V
  intro X Y f S T h
  change (f ⊗ₐ aid Z).push (S.tensor W) ≤ T.tensor W
  rw [push_tensor]
  exact tensor_mono h (by simp)

theorem tensor_prod :
    ((tLeft X).bipIso Y Z).hom.push (U.tensor (V.prod W)) =
      (U.tensor V).prod (U.tensor W) := by
  refine (tLeft X).push_bipIso_of_functorial (fun _ S => U.tensor S) ?_ V W
  intro Y Z f S T h
  change (aid X ⊗ₐ f).push (U.tensor S) ≤ U.tensor T
  rw [push_tensor]
  exact tensor_mono (by simp) h

end OAI.NumberTheory.Langlands.Sb

