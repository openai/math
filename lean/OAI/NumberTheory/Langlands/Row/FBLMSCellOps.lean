module

public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.CTensor
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.DisplacementConv

/-!
# Reading the formal-bundle LMS operations on completed forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]

namespace Row

open Geometry.Langlands
open FB

variable {A B : Row (FB C)}

theorem val_asCell_point (x : BL A.obj) :
    (A.asCell (A.point x)).val = Finish.mk x.toForm := by
  rw [A.asCell_point, LForm.Chart.val_embed, LForm.Chart.put]
  exact congrArg Finish.mk (LForm.reframe_refl _)

theorem val_asCell_act (i : A.Iso B) (x : system C A) :
    (B.asCell ((system C).act i x)).val =
      CForm.reframe ((gen C).iso i.toIsoA) (A.asCell x).val := by
  refine A.dense_point.induction_on x (isClosed_eq ?_ ?_) fun a => ?_
  · exact EBT.Cell.continuous_val.comp
      (B.asCell.continuous.comp ((system C).continuous_act i))
  · exact (CForm.continuous_reframe _).comp
      (EBT.Cell.continuous_val.comp A.asCell.continuous)
  · rw [← A.point_act B, val_asCell_point, val_asCell_point, CForm.reframe_mk,
      BL.toForm_act]
    have h : bisoGen ((bd C).iso i.toIsoA) = (gen C).iso i.toIsoA :=
      IsoA.ext (bmapGen_bd _)
    rw [h]

theorem val_asCell_sum (h : A.Same B) (x : system C A) (y : system C B) :
    (h.sum.asCell ((system C).sum h x y)).val =
      CForm.sum (A.asCell x).val (B.asCell y).val := by
  let a := fun p : system C A × system C B =>
    (h.sum.asCell ((system C).sum h p.1 p.2)).val
  let b := fun p : system C A × system C B =>
    CForm.sum (A.asCell p.1).val (B.asCell p.2).val
  change a (x,y) = b (x,y)
  refine (A.dense_point.prodMap B.dense_point).induction_on (x,y) (isClosed_eq ?_ ?_) ?_
  · exact EBT.Cell.continuous_val.comp (h.sum.asCell.continuous.comp
      ((system C).continuous_sum h))
  · exact CForm.continuous_sum
      (EBT.Cell.continuous_val.comp (A.asCell.continuous.comp continuous_fst))
      (EBT.Cell.continuous_val.comp (B.asCell.continuous.comp continuous_snd))
  · rintro ⟨u,v⟩
    dsimp only [a, b, Prod.map]
    rw [← A.point_sum B, val_asCell_point, val_asCell_point, val_asCell_point]
    exact (congrArg Finish.mk (u.toForm_sum v)).trans (CForm.sum_mk ..).symm

theorem val_asCell_mul (x : system C A) (y : system C B) :
    ((A * B).asCell ((system C).mul x y)).val =
      CForm.tensor (A.asCell x).val (B.asCell y).val := by
  let a := fun p : system C A × system C B =>
    ((A * B).asCell ((system C).mul p.1 p.2)).val
  let b := fun p : system C A × system C B =>
    CForm.tensor (A.asCell p.1).val (B.asCell p.2).val
  change a (x,y) = b (x,y)
  refine (A.dense_point.prodMap B.dense_point).induction_on (x,y) (isClosed_eq ?_ ?_) ?_
  · exact EBT.Cell.continuous_val.comp ((A * B).asCell.continuous.comp
      ((system C).continuous_mul A B))
  · exact CForm.continuous_tensor
      (EBT.Cell.continuous_val.comp (A.asCell.continuous.comp continuous_fst))
      (EBT.Cell.continuous_val.comp (B.asCell.continuous.comp continuous_snd))
  · rintro ⟨u,v⟩
    dsimp only [a, b, Prod.map]
    rw [← A.point_tensor B, val_asCell_point, val_asCell_point, val_asCell_point]
    exact (congrArg Finish.mk (u.toForm_tensor v)).trans (CForm.tensor_mk ..).symm

theorem displacement_asCell (x y : system C A) :
    displacement (A.asCell x) (A.asCell y) = ENNReal.ofReal A.dim • displacement x y :=
  displacement_of_scaled_gap A.dim_pos.le fun t => by
    rw [← A.asCell_shift, A.gap_asCell]

end Row
end OAI.NumberTheory.Langlands
