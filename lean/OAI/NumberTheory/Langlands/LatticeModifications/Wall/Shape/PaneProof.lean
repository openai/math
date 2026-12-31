module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pane
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shutter

/-!
# Pane law via Batan
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space _root_.CategoryTheory

variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

variable [ChernAPI R.k]

private lemma dual {X : Space R.k} {G : GD X} (L : ELine G) :
    c1 L.dual.val = -c1 L.val := by
  let N := L.dual.mul L
  have : (N.mul N).cls = N.cls := by simp [N]
  obtain ⟨i⟩ := (ELine.cls_eq_iff ..).mp this
  have e : c1 N.val + c1 N.val = c1 N.val :=
    (ChernAPI.c1_mul _ _).symm.trans (c1_iso ((EQC.forget _).mapIso i))
  have z : c1 N.val = 0 := add_left_cancel (e.trans (add_zero _).symm)
  exact eq_neg_of_add_eq_zero_left ((ChernAPI.c1_mul _ _).symm.trans z)

open Shutter AuxWindow

theorem paneLaw [ProjChowAPI R.k] : PaneLaw S := by
  constructor
  rintro ⟨i,j|j⟩
  · obtain ⟨L,e,p⟩ := (legSeal S).line i j
    refine ⟨L.dual, by rw [dual,e];rfl, fun h => ?_⟩
    rw [glimmerLine,← EPic.pull_cls,ELine.cls_dual,map_neg, EPic.pull_cls,
      ← EPic.pull_cls (L := ELine.dual _),ELine.cls_dual,map_neg, EPic.pull_cls,p h]
  · obtain ⟨L,e,p⟩ := (high_covers S ⟨i, .inr j⟩).line ((high_card ..).pull _)
    refine ⟨L,?_,p⟩
    rw [e, enamelPrice, auxHp, ← A.pull_comp]
    exact chern_pull (Grass.hasRank_Q (W S i j) 1).isBundle (S.retreat 1 ≫ atAux S i j) 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
