module

public import OAI.NumberTheory.Langlands.ChargePull
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bracket
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.TriCat.TriShift

/-!
# Walking matinees

A matinee on DG underlying categories borne along a DG arrow
(the latter typically given by a walk, we'll compose such data).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee

open _root_.CategoryTheory DG
open scoped Ac

variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
  {x : C.triCat.ac} {y : D.triCat.ac} {z : E.triCat.ac}

/-- Arrow representation in AC. -/
abbrev onMap (F : C ⟶ D) : AF C.triCat.ac D.triCat.ac := TriCat.af F.h

private def packed {T : TriCat.{0}} {X Y : T} (e : X ≅ Y) :
    IsoA (T.pack X) (T.pack Y) :=
  ⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩

private def id : AI (onMap (𝟙 C)) (AF.id _) where
  app X := packed (T := C.triCat) ((DMap.hId C).app (C.triCat.unpack X))
  natural f := (DMap.hId C).hom.naturality f.untri

private def comp (F : C ⟶ D) (G : D ⟶ E) :
    AI (onMap (F ≫ G)) ((onMap F).seq (onMap G)) where
  app X := packed (T := E.triCat) ((F.hComp G).app (C.triCat.unpack X))
  natural f := (F.hComp G).hom.naturality f.untri

def On (m : Matinee x y) (F : C ⟶ D) : Prop :=
  Nonempty (AI m.play (onMap F))

variable {m : Matinee x y} {F : C ⟶ D}

lemma on_id {z : C.triCat.ac} (u : IsoA x z) : (over u).On (𝟙 C) := ⟨id.symm⟩

lemma On.seq {n : Matinee y z} {G : D ⟶ E} (h : m.On F) (k : n.On G) :
    (m.seq n).On (F ≫ G) :=
  let ⟨j⟩ := h
  let ⟨l⟩ := k
  ⟨(j.post _).trans ((l.pre _).trans (comp F G).symm)⟩

lemma On.shifter (h : m.On F) : Shifter m.play := by
  obtain ⟨j⟩ := h
  intro X i
  exact ⟨(j.app _).trans (packed (
    (TriCat.Exact.shift F.exact X i).some ≪≫
    (TriCat.shift_iso (j.app (C.triCat.pack X)).untri.symm i).some))⟩

abbrev ride (m : Matinee x y) (a : C.triCat.Obj) :=
  D.triCat.unpack (m.play (C.triCat.pack a))

lemma On.pull (h : m.On F) {G : Type*} [AddCommGroup G] {q : D.triCat → G}
    (charge : IsCharge q) :
    q ∘ m.ride = F.pull q :=
  let ⟨j⟩ := h
  funext fun a => charge.iso (j.app (C.triCat.pack a)).untri

private lemma even (F : C ⟶ D) (G : D ⟶ C) (e : F ≫ G = 𝟙 C) :
    Nonempty (AI ((onMap F).seq (onMap G)) (AF.id _)) := by
  have i : Nonempty (AI (onMap (F ≫ G)) (AF.id _)) := by rw [e]; exact ⟨id⟩
  exact ⟨(comp F G).symm.trans i.some⟩

lemma On.retreat (h : m.On F) [IsIso F] : ∃ n, n.On (inv F) ∧ Returns n m := by
  obtain ⟨j⟩ := h
  obtain ⟨_,t⟩ := m.turn (onMap (inv F))
    ((j.post _).trans (even _ _ (IsIso.hom_inv_id F)).some)
    ((j.pre _).trans (even _ _ (IsIso.inv_hom_id F)).some)
  exact ⟨_,⟨AI.refl _⟩,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee
