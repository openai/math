module

public import OAI.NumberTheory.Langlands.RecordingScript
import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageMore
import OAI.CategoryTheory.Langlands.AllMul
public import OAI.CategoryTheory.Langlands.AllPerm
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-! Lift desk matching when active at one right slot. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C M : Ac} [Tensor C]

lemma tAllPerm_last {I J : Type*} [Finite I] [Finite J]
    (X : I → C) (e : J ≃ I) (j : J) :
    (tAllPerm X e).hom ≫ₐ (tLast (fun k => X (e k)) j).hom =
      (tLast X (e j)).hom ≫ₐ (tAllRestPerm X e j).hom ▷ₐ _ := by
  unfold tLast
  have u := congrArg IsoA.hom (tAllPerm_peel X e j)
  simp only [IsoA.trans_hom] at *
  rw [← Mor.seq_assoc, u]
  strings!

variable {I L : Type} [Finite I] {W : Backstage C M}

namespace Backstage

lemma Lift.Shows.move {X Y X' Y' : C} {A : W.Lift X} {B : W.Lift Y}
    {g : Mor A.obj B.obj} {f : Mor X Y} (h : A.Shows B g f)
    {e : IsoA X X'} {d : IsoA Y Y'} {f' : Mor X' Y'}
    (sq : f' ≫ₐ d.inv = e.inv ≫ₐ f) :
    (A.move e).Shows (B.move d) g f' := by
  change W.see.map g ≫ₐ B.iso.hom ≫ₐ d.hom = (A.iso.hom ≫ₐ e.hom) ≫ₐ f'
  apply d.inv_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, d.hom_inv, sq]
  rw [Mor.seq_aid, IsoA.hom_inv_seq]
  exact h

lemma shows_piece [Abel C] [Abel M] {X X' : C} {Y Y' : I → C}
    (hw : W.Good) (D : ∀ i, W.Lift (Y i)) (D' : ∀ i, W.Lift (Y' i))
    (f : Mor X X') (g : ∀ i, Mor (Y i) (Y' i)) (i : I)
    {h : Mor (D i).obj (D' i).obj} (hh : (D i).Shows (D' i) h (g i)) :
    (pieceLift X D i).Shows (pieceLift X' D' i)
      (W.act.map (f ⊗ₐ tAllMap (fun k : {k // k ≠ i} => g k)) h)
      (f ⊗ₐ tAllMap g) :=
  (hh.pad hw _).move (tLastWith_nat f g i)

end Backstage

namespace Recording.Script

open Backstage

variable (T : Script W I L)

abbrev battery (j : I) : AF C M :=
  (tRight (T.back j)).seq (W.act.right T.right)

def peel (j : I) (X : C) :
    IsoA (X ⊗ₒ T.desk.slot) ((X ⊗ₒ T.back j) ⊗ₒ T.desk.right) :=
  ((IsoA.refl X).tensor
    (tLastWith (tAll T.left) (fun _ => T.desk.right) j)).trans (tAssoc ..).symm

abbrev socket (j : I) (X : C) : W.Lift (X ⊗ₒ T.desk.slot) :=
  ((W.plain T.right).pad _).move (T.peel j X).symm

abbrev pairs (i : I) : W.Lift (T.desk.pair i) :=
  (W.plain T.right).pad _

private def sw (A B D : C) : IsoA ((A ⊗ₒ B) ⊗ₒ D) ((A ⊗ₒ D) ⊗ₒ B) :=
  (tAssoc ..).trans <| ((IsoA.refl _).tensor (tBraid ..)).trans (tAssoc ..).symm

private lemma peel_match (π : Perm I) (i : I) (X : C) :
    ∃ h : IsoA (X ⊗ₒ T.back (π i)) ((X ⊗ₒ tRest T.desk.pair i) ⊗ₒ T.left i),
      ((IsoA.refl X).tensor (T.desk.matchIso π)).trans (tLastWith X T.desk.pair i) =
        (T.peel (π i) X).trans ((h.tensor (.refl _)).trans (tAssoc ..)) := by
  let A := T.desk.left
  let B : I → C := fun _ => T.desk.right
  let g : IsoA (T.back (π i)) (tRest T.desk.pair i ⊗ₒ A i) :=
    ((tLast A i).tensor (tAllRestPerm B π i)).trans <|
    (sw ..).trans ((tAllMul ..).tensor (.refl _))
  refine ⟨((IsoA.refl X).tensor g).trans (tAssoc ..).symm, IsoA.ext ?_⟩

  simp only [tLastWith, Desk.matchIso, IsoA.trans_hom, IsoA.tensor_hom]
  erw [← raₐ% tMap_seq, Mor.seq_assoc, tAllMul_last, ← raₐ% tMap_seq,
    tAllPerm_last B π i]
  unfold g tInterchange sw peel tLastWith back
  strings!

variable [Abel C] [Abel M] (hw : W.Good)

include hw

lemma shows_socket (j : I) {X Y : C} (f : Mor X Y) :
    (T.socket j X).Shows (T.socket j Y) ((T.battery j).map f) (f ▷ₐ _) :=
  ((W.plain T.right).shows_aid.pad hw (f ▷ₐ T.back j)).move (by unfold peel back; strings!)

lemma has_match (π : Perm I) (j : I) (X : C) :
    (T.socket j X).Has (pieceLift X T.pairs (π.symm j))
      ((IsoA.refl X).tensor (T.desk.matchIso π)) := by
  obtain ⟨i,rfl⟩ := π.surjective j
  rw [π.symm_apply_apply]
  obtain ⟨h,hh⟩ := T.peel_match π i X
  apply (Lift.has_move _ (tLastWith X T.desk.pair i).symm).symm.cancel_right
  erw [hh]
  exact (Lift.has_move _ (T.peel _ X).symm).symm.trans
    (((W.plain T.right).has_refl.pad hw h).trans (hw.has_assoc ..))

end Recording.Script
end OAI.NumberTheory.Langlands
