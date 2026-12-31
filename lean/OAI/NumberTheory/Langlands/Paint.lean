module
public import OAI.NumberTheory.Langlands.DG.DGCat.Reindex
public import OAI.NumberTheory.Langlands.DG.DMapH
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Skin
import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.DG.Fibration
import OAI.NumberTheory.Langlands.Price.Compare

/-! DG lifting along a skin. -/

public section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

variable {A B C : DGCat.{0}}

lemma DGCat.wrap_mono (C : DGCat.{0}) (p : C.Obj → Prop) : Mono (C.ι p).arr where
  right_cancellation {A} F G h := by
    have t : DMap.mk ((C.ι p).enh.comp F.rep) = DMap.mk ((C.ι p).enh.comp G.rep) := by
      simpa only [Strict.arr, DMap.mk_comp, DMap.mk_rep] using h
    rw [Strict.enh_comp, Strict.enh_comp] at t
    have f := ((C.ι_qff p).post A.bar).full
    have g := ((C.ι_qff p).post A.bar).faithful
    rw [← F.mk_rep, ← G.mk_rep, DMap.mk_eq]
    exact ⟨(((C.ι p).post A.bar).h.preimageIso (DMap.isoOfEq t))⟩

lemma DGCat.wrap (F : A ⟶ C) (p : C.Obj → Prop) (h : ∀ X, p (F.obj X)) :
    ∃ G, G ≫ (C.ι p).arr = F := by
  obtain ⟨G, t⟩ := Diag.factor_full p F.rep h
  exact ⟨DMap.mk G, by rw [Strict.arr, ← DMap.mk_comp, Strict.enh_comp, t, DMap.mk_rep]⟩

end OAI.NumberTheory.Langlands.DG
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
open CategoryTheory DG
variable {I : Type} {L : Lab I} {V : L.Venue}
namespace Skin
variable (k : V.Skin)

def ι : k.hull.C ⟶ V.C := k.strict.arr

instance : Mono k.ι := V.C.wrap_mono k.p

def incIso : k.ι.h ≅ k.inc :=
  k.strict.hArr ≪≫ eqToIso k.strict_h

instance : k.ι.h.Full := .of_iso k.incIso.symm
instance : k.ι.h.Faithful := .of_iso k.incIso.symm

lemma di {z} (hz : z ∈ L.tube) :
    (k.hull.P.price z).Display (V.P.price z) k.ι.h :=
  (k.display hz).of_iso k.incIso.symm

variable {A : DGCat.{0}} (F : A ⟶ V.C) (h : ∀ X, k.p (F.obj X))

include h in
lemma cover : ∃ G, G ≫ k.ι = F := DGCat.wrap F k.p h

@[no_expose] def lift : A ⟶ k.hull.C := (k.cover F h).choose

lemma lift_ι : k.lift F h ≫ k.ι = F := (k.cover F h).choose_spec

/-- Fixed identification of a lifted functor post inclusion with its model.
No coherence implied. -/
@[no_expose] def liftInc : (k.lift F h).h ⋙ k.inc ≅ F.h :=
  Functor.isoWhiskerLeft _ k.incIso.symm ≪≫
    (DMap.hComp _ k.ι).symm ≪≫ eqToIso (congrArg DMap.h (k.lift_ι F h))

end Skin
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
end
