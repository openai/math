module

public import OAI.NumberTheory.Langlands.LatticeModificationsSceneBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Recipe

import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Audit
import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Unique

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

open CategoryTheory DG

variable {ι : Type} {L : Lab ι}

/-- Sealing request using the house on the tube as test target. -/
abbrev houseRequest (A : Scene L) (a : Diag A.seed.shape A.house.C) : SealBase where
  K := A.seed.shape
  T := A.house.C
  eval := a
  I := L.tube
  price z := A.house.P.price z.val

variable {A : Scene L}

/-- Checkpoint consequence for any ready scene. Its section venue,
price family and generators are the actual transfinite sealing up
to enhanced equivalence; its test functor the sealing evaluation
under the equivalence, up to enhanced iso. -/
theorem Ready.recipe (h : A.Ready) (m : Seal.Mode) :
    (∀ z : L.tube, m.Complete ((A.sec m).P.price z) ∧
      ((A.sec m).P.price z).Display (A.house.P.price z) (A.test m).h) ∧
    ∃ (a : Diag A.seed.shape A.house.C) (y : Diag A.seed.shape (A.sec m).C),
      a.sketch = A.eval ∧ y.sketch = A.gen m ∧
    ∃ (D : DGCat.{0}) (_ : Stable D) (x : Diag A.seed.shape D) (t : Enh D A.house.C)
      (v : ↥L.tube → Price D.triCat),
      Nonempty (SealRig.Recipe (A.houseRequest a) m x t) ∧ t.comp x = a ∧
      (∀ z : L.tube, m.Complete (v z) ∧ (v z).Display (A.house.P.price z) t.h) ∧
    ∃ (F : Enh (A.sec m).C D) (G : Enh D (A.sec m).C),
      Nonempty (G.comp F ≅ (A.sec m).C.eta) ∧ Nonempty (F.comp G ≅ D.eta) ∧
      Nonempty (F.comp y ≅ x) ∧ Nonempty (t.comp F ≅ A.test m) ∧
      (∀ z : L.tube, ((A.sec m).P.price z).Display (v z) F.h) ∧
      DMap.mk (t.comp F) = A.see m := by
  have := sealLaw
  refine ⟨fun z => ⟨h.complete m z.2,h.display m z.2⟩, A.eval.diag,
    (A.seal m).gen, A.eval.sketch_diag, rfl,?_⟩
  have cp : ∀ z, m.Complete (A.base.price z) :=
    fun z => ⟨fun _ => (h z.2).directComplete, fun _ => (h z.2).inverseComplete⟩
  obtain ⟨D,st,x,t,⟨r⟩⟩ := SealRig.recipe_exists A.base m
  obtain ⟨eval,v,b⟩ := SealRig.recipe_works cp r
  obtain ⟨e⟩ := (h.spec m).agreement
  obtain ⟨F,hF,d,⟨w⟩⟩ := SealRig.unique cp (h.spec m) b (eqToIso eval ≪≫ e.symm)
  refine ⟨D,st,x,t,v,⟨r⟩,eval,fun z => ⟨b.complete z,b.display z⟩,
    F,(inv (DMap.mk F)).rep,DMap.mk_eq.mp ?_,DMap.mk_eq.mp ?_,⟨w.seed⟩,⟨w.over⟩,
    ?_,DMap.mk_eq.mpr ⟨w.over⟩⟩
  · rw [DMap.mk_comp, DMap.mk_rep, IsIso.hom_inv_id]; rfl
  · rw [DMap.mk_comp, DMap.mk_rep, IsIso.inv_hom_id]; rfl
  · intro z
    rw [A.price_eq m z.2]
    exact d z

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
