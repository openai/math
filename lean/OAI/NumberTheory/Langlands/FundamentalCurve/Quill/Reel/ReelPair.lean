module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Shuttle on joint names -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open scoped Ac
open Simulation

variable {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E] [Abel E]
  (J : TFun C D) (i : TFun C E) (L : AF D E)
namespace Reel
variable {J i L} [Abel C] (r : Reel J i L) {a b : D} (f : Mor a b) {X Y : C}

abbrev duet (x : Cast J X) (y : Cast J Y) :=
  pairRead i (Can L f) (r.cut f ((castOps J).both x y))

omit [Abel C] in
def cylinder (x : Cast J X) (Y : C) :=
  (r.turn _ Y).hom ≫ₐ (r.send f x) ▷ₐ _ ≫ₐ (tAssoc ..).hom

theorem duet_eq (x : Cast J X) (y : Cast J Y) :
    r.duet f x y = (L.map (_ ◁ₐ y.f) ≫ₐ r.cylinder f x Y).range := by
  unfold duet pairRead cut cylinder
  rw [← Mor.range_seq,← r.tandem]
  exact ((L.iso (tAssoc ..)).hom_epic.range_seq _).symm

theorem swap (x : Cast J X) (y : Cast J Y) :
    r.duet f y x = (Can L f ◁ₐ (tBraid (i X) (i Y)).hom).push (r.duet f x y) := by
  have h : r.cut f ((castOps J).both y x) =
      (Can L f ◁ₐ i.map (tBraid X Y).hom).push (r.cut f ((castOps J).both x y)) := by
    rw [← r.push]
    change (L.map (b ◁ₐ (y.f ⊗ₐ x.f ≫ₐ _)) ≫ₐ _).range =
      (L.map (b ◁ₐ ((x.f ⊗ₐ y.f ≫ₐ _) ≫ₐ J.map _)) ≫ₐ _).range
    rw [Mor.seq_assoc,J.braid,← Mor.seq_assoc,SemTensor.tBraid_nat,Mor.seq_assoc,
      wl_seq b (tBraid ..).hom,L.map_seq,Mor.seq_assoc]
    exact ((((tLeft b).seq L).iso (tBraid ..)).hom_epic.range_seq _).symm
  unfold duet pairRead
  rw [h,← Mor.seq_push,← Mor.seq_push,← wl_seq,← wl_seq]
  congr 2
  apply (i.mul X Y).hom_epic.cancel.mp
  rw [← Mor.seq_assoc,i.braid]
  simp

variable [TensorRightExact E]

omit [Abel C] in
theorem cylinder_range (x : Cast J X) (Y : C) :
    (r.cylinder f x Y).range = leftCyl (r.cut f x) (i Y) := by
  unfold cylinder leftCyl cut
  rw [(r.turn ..).hom_epic.range_seq,Mor.range_seq,
    (TensorRightExact.tRight_rightExact _).sub_range]
  rfl

theorem left_le (x : Cast J X) (y : Cast J Y) :
    r.duet f x y ≤ leftCyl (r.cut f x) (i Y) := by
  rw [duet_eq,← cylinder_range]
  exact Mor.range_seq_le ..

theorem left (x : Cast J X) (Y : C) :
    r.duet f x ((castOps J).old (⊤ : Sb Y)) = leftCyl (r.cut f x) (i Y) := by
  rw [duet_eq,← cylinder_range]
  have h : (⊤ : Sb Y).incl.IsIso := by
    rw [Mor.isIso_iff]
    exact ⟨Sb.incl_monic _,Mor.epic_iff_range.mpr (Sb.range_incl _)⟩
  exact (((J.toAF.seq (tLeft _)).seq L).map_isIso h).epic.range_seq _

def bench : Bench i (castOps J) where
  H := Can L f
  cut := r.cut f
  old := r.old f
  push := r.push f
  plus := r.plus f
  left := r.left f
  right X y := (r.swap f y _).trans (congrArg _ (r.left f y X))
  both x y := le_inf (r.left_le f x y)
    ((r.swap f y x).trans_le (Mor.push_mono _ (r.left_le f y x)))

end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
