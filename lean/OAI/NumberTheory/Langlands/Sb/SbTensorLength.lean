module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Length of tensor subobject
-/

public section

namespace OAI.NumberTheory.Langlands.Sb

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {X Y : C} (U : Sb X) (V : Sb Y)

theorem len_obj_tensor :
    len C (U.tensor V).obj = len C U.obj * len C V.obj := by
  rw [← len_tObj]
  exact (len C).iso ((U.tensor V).incl_monic.iso
    (U.incl_monic.tensor V.incl_monic) (U.tensor V).range_incl)

theorem len_sb_tensor : (len C).sb (U.tensor V) = (len C).sb U * (len C).sb V :=
  U.len_obj_tensor V

end OAI.NumberTheory.Langlands.Sb
