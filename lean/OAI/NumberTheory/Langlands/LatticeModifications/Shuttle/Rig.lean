module

public import OAI.NumberTheory.Langlands.DG.Control
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Rigged functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


variable {C D E : DGCat.{0}} {F G : C.Obj ⥤ D.Obj} {H : D.Obj ⥤ E.Obj}

/-- Has an on-the-nose enhanced lift. -/
def Rig (F : C.Obj ⥤ D.Obj) : Prop :=
  ∃ X : (C ⇉ D).Obj, X.h = F

namespace Rig

lemma enh (X : (C ⇉ D).Obj) : Rig X.h := ⟨X,rfl⟩
lemma strict (X : Strict C D) : Rig X.h := ⟨X.enh, X.enh_h⟩

lemma comp (f : Rig F) (h : Rig H) : Rig (F ⋙ H) := by
  obtain ⟨X,rfl⟩ := f
  obtain ⟨Y,rfl⟩ := h
  exact ⟨_, Y.comp_h X⟩

variable {L : Type} [Category.{0} L] {j : L ⥤ C.Obj}

lemma liftIso (f : Rig F) (g : Rig G) (k : Control C D j)
    (n : ∀ a b, D.NoNeg (F.obj (j.obj a)) (G.obj (j.obj b)))
    (i : j ⋙ F ≅ j ⋙ G) :
    ∃ u : F ≅ G, ∀ a, u.hom.app (j.obj a) = i.hom.app a := by
  obtain ⟨X,rfl⟩ := f
  obtain ⟨Y,rfl⟩ := g
  obtain ⟨v,e⟩ := k.lift_iso n i
  exact ⟨(underlying _ _).mapIso v, e⟩

variable [Stable C] [Stable D]

lemma exact (f : Rig F) : Exact F := by obtain ⟨X,rfl⟩ := f; exact X.exact

def Cone (u : F ⟶ G) : Prop :=
  ∃ P : (C ⇉ D).Obj, ∀ X, ∃ v : _ ⟶ P.ob X, D.triCat.tri (u.app X) v

omit [Stable C] in
lemma liftCone (f : Rig F) (g : Rig G) (k : Control C D j)
    (n : ∀ a b, D.NoNeg (F.obj (j.obj a)) (G.obj (j.obj b)))
    (i : j ⋙ F ⟶ j ⋙ G) :
    ∃ u : F ⟶ G, Cone u ∧ ∀ a, u.app (j.obj a) = i.app a := by
  obtain ⟨X,rfl⟩ := f
  obtain ⟨Y,rfl⟩ := g
  obtain ⟨v,e⟩ := k.lift n i
  obtain ⟨P,w,t⟩ := (C ⇉ D).triCat.cone v
  exact ⟨(underlying _ _).map v,
    ⟨P,fun a => ⟨_, (vert (K := C.bar) D a).exact t⟩⟩, e⟩

lemma Cone.via [Stable E] {u : F ⟶ G} (c : Cone u) (h : Exact H) :
    C.triCat.Stable (fun X => IsIso (H.map (u.app X))) := by
  obtain ⟨P,p⟩ := c
  refine (((TriCat.stable_zero E.triCat).comap h).comap P.exact).congr (fun X => ?_)
  obtain ⟨_,t⟩ := p X
  exact (h t).iso₁_iff.symm

lemma Cone.iso {u : F ⟶ G} (c : Cone u) :
    C.triCat.Stable (fun X => IsIso (u.app X)) :=
  c.via (H := 𝟭 _) (fun _ _ _ _ _ t => t)

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
