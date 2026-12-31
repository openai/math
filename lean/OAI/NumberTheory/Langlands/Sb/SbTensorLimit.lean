module

public import OAI.NumberTheory.Langlands.Sb.SbTensorLength
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.Combinatorics.Langlands.ScalesGap.ScalesGapLimit

import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Gap scaling for tensor of subobjects
-/

public section

namespace OAI.NumberTheory.Langlands.Sb

open Combinatorics.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {X Y : C} (U : Sb X) (V : Sb Y)

theorem scalesGap_tensor_left : ScalesGap (rk U) (U.tensor (Y := Y)) :=
  ScalesGap.of_sup (tensor_sup U) fun _ _ => by rw [rk_tensor, rk_tensor]; ring

theorem scalesGap_tensor_right : ScalesGap (rk V) (fun u : Sb X => u.tensor V) :=
  ScalesGap.of_sup (fun _ _ => sup_tensor ..) fun _ _ => by rw [rk_tensor, rk_tensor]; ring

end OAI.NumberTheory.Langlands.Sb
