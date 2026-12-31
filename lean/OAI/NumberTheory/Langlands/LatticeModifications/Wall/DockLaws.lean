module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
import OAI.NumberTheory.Langlands.AG.Op.ExternalCalibration

/-! # Calibration of port orientations -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space Shape uBranch

variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
variable [MarkerOrientation R.p R.k R.n R.E]
variable [MarkerOrientationLaws R.p R.k R.n R.E]

variable [GradeLaw (Space R.k)]
theorem prove_dockOrientLaws : DockOrientLaws R where
  calibrated S a t m r Y f hf := by
    rw [Roster.jetDimens,Nat.cast_sum, ← Finset.sum_neg_distrib]
    exact Op.Calibrated.family
      (fun i => MarkerOrientationLaws.calibrated (r i) (hf.polePart i))
      (fun _ => 𝟙 Y) (S.dock_pb ..)
  base S a t m r Y Z f g hf j e := by
    have h (i) : j ≫ S.polePart f i = S.polePart g i := by subst g; rfl
    have sq i := pb_map_portal t m j (h i)
    have uw : (fun i => (orient t m _).base (sq i)) =
        (fun i => orient t m (S.polePart g i)) :=
      funext fun i => MarkerOrientationLaws.base (r i) (hf.polePart i) ..
    have top : S.portBase t m j e ≫ pi.lift (S.portPart _ _ _) =
        pi.lift (S.portPart t m g) ≫ pi.map (fun i => uBranch.map _ _ j (h i)) :=
      pi.hom_ext fun i => pb.hom_ext
        (congrArg (· ≫ S.hallSlot _ i) (S.portBase_fst t m j e)) rfl
    rw [dockOrient,dockOrient,← uw, ← Op.family_base,Op.base_base,Op.base_base]
    · congr 1
    · exact fun i => (MarkerOrientationLaws.calibrated (r i) (hf.polePart i)).rep
