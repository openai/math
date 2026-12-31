module

public import OAI.NumberTheory.Langlands.FBLMSCell
public import OAI.NumberTheory.Langlands.Velocity
public import OAI.NumberTheory.Langlands.SolarScoreExt
public import OAI.NumberTheory.Langlands.LMSPull
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.CAT0Ray

/-!
# Comparing a prism with velocity

In a local model the direction theorem gives the specialization
of scores as velocities. An external specialization map into the
same cell agrees as soon as they agree on chips (scaled indicators).
-/

public section

namespace OAI.NumberTheory.Langlands

universe u

variable {C : Ac.{u}} [GenericKit.{u}] [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C]

theorem LForm.solar_velocity [VelocityKit.{u}] {P : FG C} (L : LForm P) (x : L.Cell) :
    IsSolar 0 x (fun F => (L.velocity F).ray x 1) where
  norm F := by
    rw [← dist_eq_d₂, ← dist_eq_d₂, Tits.dist_ray_base _ _ zero_le_one,
      one_mul, ← L.velocity_zero, L.velocity.dist_eq]
  map_shift F t := EBT.Cell.ext (by
    rw [EBT.Cell.val_shift, L.velocity_ray_one_val, L.velocity_ray_one_val,
      Score2.shift_eq, CForm.advance_addConst])
  monotone := by
    intro F G h
    rw [← EBT.Cell.val_le, L.velocity_ray_one_val, L.velocity_ray_one_val]
    exact CForm.mono_advance le_rfl h

namespace LMS.Embedding

open CategoryTheory.Langlands Geometry.Langlands

variable [LocalCore C] [SemTensor C] [TailTensor C] [CompletionTheory.{u}]
  {D : Ac.{u}} [Tensor D] [Rows D] {S : LMS D} {U : RowFun D (FB C)}
  (i : S.Embedding ((FB.system C).pull U))
  {A : Row D}

theorem solar_cell :
    IsSolar (0 : Weight A.dimPos (S A)) 0
      (fun y => (U.row A).asCell (i y.val)) where
  norm y := by
    rw [← dist_eq_d₂, ← dist_eq_d₂, ← (U.row A).asCell_zero, Row.dist_asCell]
    refine (congrArg₂ (fun a b => √a * b) (U.row_dim A) (i.dist_zero _)).trans
      (Weight.dist_eq y 0).symm
  map_shift y t := (congrArg _ (i.map_shift _ t)).trans (Row.asCell_shift ..)
  monotone := fun _ _ h => (Row.asCell_le _).mpr (i.monotone _ h)

variable [VelocityKit.{u}] {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {R : Prism L (0 : Weight A.dimPos (S A))}

/-- To compare a specialization of scores given by a prism with the
velocity specialization on FB, it suffices to check on chips. -/
theorem prism_sends_velocity (r : RankMono L (Sb (gen C (U.row A).obj))) (hr : r.scale = 1)
    (h : ∀ u : L, ∀ w : PosReal,
      ((U.row A).asCell (i (R.rect w u).val.val.val)).val =
        CForm.advance (Finish.mk (LForm.base _)) ((Score2.ind (r u)).scale w))
    (F : Score2 L) {y : S A} (hy : R.Sends F.toScore ⟨y⟩) :
    (U.row A).asCell (i y) =
      ((LForm.base _).velocity (r.mapScore2 F)).ray 0 1 := by
  have := BTMetric.rankCC (Weight A.dimPos (S A))
  exact hy.eq_map_of_ind i.solar_cell (LForm.solar_velocity _ _) r hr
    (fun u w => EBT.Cell.ext (by rw [LForm.velocity_ray_one_val]; exact h u w)) F

end LMS.Embedding
end OAI.NumberTheory.Langlands
