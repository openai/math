module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
import OAI.NumberTheory.Langlands.TriCat.CuffAPI
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Pinning and banding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory DG TriCat Graph

variable {ι : Type} {L : Lab ι} {G H : Graph}

namespace Widen

variable {C D : DGCat.{0}} [Stable C] [Stable D] {X Y Z : G.Rep C.Obj}
    {q : X ⟶ Y}

lemma Pinned.banding (h : Pinned q) : Banding q := by
  intro i
  obtain ⟨_, k⟩ := h i
  exact k.chain

lemma Pinned.pin (h : Pinned q) : Pinned (Widen.pin X Y) :=
  Classical.epsilon_spec ⟨q, h⟩

lemma Pinned.post (h : Pinned q) (f : C ⟶ D) :
    Pinned ((Rep.postF f.h).map q) := by
  intro i
  obtain ⟨e, k⟩ := h i
  exact ⟨e, k.map f.exact⟩

lemma Pinned.pre (h : Pinned q) (f : H.Map G)
    (hf : ∀ i, Function.Surjective (f.map (i := i) (j := i))) :
    Pinned ((Rep.preF f).map q) := by
  intro i
  obtain ⟨e, k⟩ := h (f.obj i)
  obtain ⟨e, rfl⟩ := hf i e
  exact ⟨e, k⟩

lemma Pinned.iso (h : Pinned q) (j : Y ≅ Z) : Pinned (q ≫ j.hom) := by
  intro i
  obtain ⟨e, k⟩ := h i
  exact ⟨e, k.of_iso (.refl _) (Rep.isoAt j i) (by simp)
    (by simp; rfl)⟩

lemma Banding.post (h : Banding q) (f : C ⟶ D) :
    Banding ((Rep.postF f.h).map q) :=
  fun i => (h i).map f.exact

lemma Banded.post (h : Banded X Y) (f : C ⟶ D) : Banded (X.post f.h) (Y.post f.h) := by
  obtain ⟨_, k⟩ := h
  exact ⟨_, k.post f⟩

lemma Banded.pre (h : Banded X Y) (f : H.Map G) : Banded (X.pre f) (Y.pre f) := by
  obtain ⟨q, k⟩ := h
  exact ⟨(Rep.preF f).map q, fun i => k (f.obj i)⟩

lemma Banded.trans (h : Banded X Y) (k : Banded Y Z) : Banded X Z := by
  obtain ⟨q, h⟩ := h
  obtain ⟨q', k⟩ := k
  exact ⟨q ≫ q', fun i => (h i).comp (k i)⟩

lemma Banded.iso (j : X ≅ Y) : Banded X Y :=
  ⟨j.hom, fun i => CuffChain.iso (C := C.triCat) (Rep.isoAt j i)⟩

lemma Banded.refl (X : G.Rep C.Obj) : Banded X X :=
  .iso (.refl _)

lemma Banded.of_iso (h : Banded X Y) {X' Y' : G.Rep C.Obj} (i : X ≅ X') (j : Y ≅ Y') :
    Banded X' Y' :=
  (Banded.iso i.symm).trans (h.trans (.iso j))

end Widen

namespace Bedplate

open Widen

variable {S T : Bedplate L G} {r : ℝ} {θ : S.C ⟶ T.C}

lemma Widening.banded (h : S.Widening T r θ) : Banded T.gen (S.gen.post θ.h) := by
  obtain ⟨_, k⟩ := h.pinned
  exact ⟨_, k.banding⟩

lemma Widening.widens_some (h : S.Widening T r θ) : ∃ s, S.Widens T s :=
  Classical.epsilon_spec (p := fun θ => ∃ s, S.Widening T s θ) ⟨θ, r, h⟩

lemma Widens.resize (h : S.Widens T r) : Pinned (S.resize T) := by
  obtain ⟨_, k⟩ := h.pinned
  exact k.pin

lemma Widening.pre (h : S.Widening T r θ) (f : H.Map G)
    (hf : ∀ i, Function.Surjective (f.map (i := i) (j := i))) :
    (S.pre f).Widening (T.pre f) r θ := by
  obtain ⟨_, k⟩ := h.pinned
  exact ⟨fun i j => h.narrow (f.obj i) (f.obj j), fun _ hx => h.shows hx, _, k.pre f hf⟩

end Bedplate

end OAI.NumberTheory.Langlands.LatticeModifications
