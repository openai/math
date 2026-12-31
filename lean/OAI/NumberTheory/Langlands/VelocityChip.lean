module

public import OAI.NumberTheory.Langlands.CForm.Chip
public import OAI.NumberTheory.Langlands.VelocityLaws

/-! # Rays of indicators on the base -/

public section

namespace OAI.NumberTheory.Langlands
open scoped Ac
universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P Q R : FG C}


theorem CForm.advance_ind (x : CForm P) (U : Sb P) {d : ℝ} (hd : 0 ≤ d) :
    advance x ((Score2.ind U).scale d) = chip x U d :=
  advance_chip x U hd

namespace LForm

open CategoryTheory.Langlands Geometry.Langlands

theorem ray_ind_val (L : LForm P) (x : L.Cell) (U : Sb P) {d : ℝ} (hd : 0 ≤ d) :
    ((L.velocity (Score2.ind U)).ray x d).val = CForm.chip x.val U d := by
  rw [velocity_ray_val,CForm.advance_ind _ _ hd]

theorem ray_ind_base {A : FB C} (U : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    ((base A).velocity (Score2.ind U)).ray 0 d =
      (baseChart A).embed ((BL.ofSb (genRed d U)).move d) := by
  apply EBT.Cell.ext
  rw [ray_ind_val _ _ _ hd,EBT.Cell.val_zero,CForm.chip_base _ hd,Chart.val_embed]
  exact congrArg Finish.mk (reframe_refl _).symm

end LForm
end OAI.NumberTheory.Langlands
