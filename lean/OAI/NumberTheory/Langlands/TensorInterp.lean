module

public import OAI.NumberTheory.Langlands.CTensor
public import OAI.NumberTheory.Langlands.BLTensorGap
public import OAI.NumberTheory.Langlands.BT.BiLatMap

/-!
# Interpolation tensor compatibility

Calculated directly by lattice formulas, not via displacement convolution.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac
open BT

universe u

variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]
variable [AptAPI.{u}]

namespace BL

variable {A B : FB C}

/-- Interpolation commutes with simultaneous tensor product on bounded lattices.
Use `letI := BT.metricSpace _` for the instances. -/
theorem tensor_interp
    [MetricSpace (BL A)] [BTMetric (BL A)]
    [MetricSpace (BL B)] [BTMetric (BL B)]
    [MetricSpace (BL (A ⊗ₒ B))] [BTMetric (BL (A ⊗ₒ B))]
    (x x' : BL A) (y y' : BL B) (t : ℝ) :
    tensor (interp x x' t) (interp y y' t) =
      interp (tensor x y) (tensor x' y') t := by
  refine interp_bi_lat tensor ?_ ?_ ..
  · exact (fun b => ⟨fun u v => tensor_sup_left u v b, fun u v => tensor_inf_left u v b,
      fun u s => by rw [shift_eq_move,shift_eq_move]; exact tensor_move_left u b s⟩)
  · exact (fun a => ⟨tensor_sup_right a, tensor_inf_right a, fun _ _ => by rw [shift_eq_move,shift_eq_move]; exact tensor_move_right ..⟩)

end BL

namespace LForm.Cell

variable [GenericKit.{u}] {P Q : FG C} {L : LForm P} {M : LForm Q}

/-- Interpolation commutes with simultaneous tensor product on d₂ completions. -/
theorem tensor_interp (x x' : Cell L) (y y' : Cell M) (t : ℝ) :
    tensor (interp x x' t) (interp y y' t) =
      interp (tensor x y) (tensor x' y') t :=
  interp_bi_lat tensor
    (fun _ => ⟨fun _ _ => EBT.Cell.ext (CForm.sup_tensor ..),
      fun _ _ => EBT.Cell.ext (CForm.inf_tensor ..),
      fun _ _ => EBT.Cell.ext (CForm.eshift_tensor_left ..).symm⟩)
    (fun _ => ⟨fun _ _ => EBT.Cell.ext (CForm.tensor_sup ..),
      fun _ _ => EBT.Cell.ext (CForm.tensor_inf ..),
      fun _ _ => EBT.Cell.ext (CForm.eshift_tensor_right ..).symm⟩)
    x x' y y' t

end LForm.Cell
end OAI.NumberTheory.Langlands
