module

public import OAI.NumberTheory.Langlands.LatticeModifications.EditLaw

/-! # Digit charts over a point -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoBundle.Pen
open AG Space
open isoJet hiding pt lower comp_app

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  {l : ℕ} {i o : pt k ⟶ latSpace p k n E}
  (P : Pen l i o)

private abbrev pair (X : Space k) : X ⟶ pt k ×ₛ X := prod.lift X.toPt (𝟙 X)

def quill : teich p k n E l ⟶ isoJet p k n E l :=
  (prod.lift (toPt _) (𝟙 _) ≫ P.chart) ≫ jet ..

variable [JetDigitIso p k n E]

private lemma outer :
    IsPullback (pair _ ≫ P.chart) (toPt _) (base ..) (𝟙 _) := by
  have := JetDigitIso.isIso P
  have : IsIso (pair (teich p k n E l)) := ⟨prod.snd,rfl,rfl⟩
  exact .of_horiz_isIso ⟨rfl⟩

lemma quill_pb :
    IsPullback P.quill (toPt _) (ends ..) (prod.lift i o) :=
  P.outer.paste_horiz (isoBundle.isPullback ..)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [JetOrientation p k n E]
    [JetOrientationLaws p k n E] [JetDigitLaw p k n E]

lemma quill_orient : (isoJet.orient ..).base P.quill_pb = teich.orient .. := by
  have := JetDigitIso.isIso P
  have : IsIso (pair (teich p k n E l)) := ⟨prod.snd,rfl,rfl⟩
  refine Eq.trans (Op.base_base _ (isoBundle.isPullback ..) P.outer).symm ?_
  change (isoBundle.orient ..).base P.outer = _
  have hs := (JetOrientationLaws.strong l).base (isoBundle.isPullback _ i o)
  have s : IsPullback (pair _) (𝟙 _) P.chart (pair _ ≫ P.chart) :=
    .of_vert_isIso ⟨rfl⟩
  rw [← JetDigitLaw.orient P,
    Op.post_base _ (.iso _) hs.rep P.outer s (Category.id_comp _) (show IsPullback _ _ prod.fst _ from .of_horiz_isIso ⟨rfl⟩),
    Op.post_id _ (hs.base P.outer).rep,
    Op.base_base]
  exact Op.base_id _

end OAI.NumberTheory.Langlands.LatticeModifications.isoBundle.Pen
