module

public import OAI.NumberTheory.Langlands.Price.CompareDefs

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Using an advance step at an exit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

def Port.free (X : RatSlot) : Port X where
  covers _ _ _ _ := True
  iso _ _ := trivial
  mono _ _ _ _ _ := trivial

/-- Applying a display on the destination side
(e.g. going to a full colored category at the end). -/
lemma Advance.push {X Y Z : RatSlot} {G : Grid} {n P R C D η}
    {S : X.Act ⥤ Y.Act} {L : X.Coef ⥤ Y.Act}
    {β : X.Γ (G.label n) ⋙ L ⟶ S}
    (a : Advance G n P R C D η β)
    {J : Y.Act ⥤ Z.Act}
    (d : ∀ z, (Y.P z).Display (Z.P z) J)
    {S' : X.Act ⥤ Z.Act} {L' : X.Coef ⥤ Z.Act}
    {β' : X.Γ (G.label n) ⋙ L' ⟶ S'}
    (seed : L ⋙ J ≅ L')
    (sq : ∀ A, ∃ i : J.obj (S.obj A) ≅ S'.obj A,
      J.map (β.app A) ≫ i.hom = seed.hom.app _ ≫ β'.app A) :
    Advance G n P (Port.free Z) C D η β' := by
  intro k e h A t M q hq B b tri
  obtain ⟨W,g,tg⟩ := Y.Act.cone (L.map q ≫ β.app A)
  obtain ⟨i,u⟩ := sq A


  have tg' : Z.Act.tri (L'.map q ≫ β'.app A) (i.inv ≫ J.map g) := by
    refine ((d I).exact tg).of_iso (seed.app M) i (Iso.refl _) ?_ (by simp)
    erw [J.map_comp, Category.assoc, u, ← Category.assoc, seed.hom.naturality q, Category.assoc]
    rfl
  obtain ⟨j,_⟩ := tg'.cone_iso tri
  exact OnTrack.iso ((a t q hq tg).map d (fun _ => trivial)) j

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
