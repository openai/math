module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
public import OAI.NumberTheory.Langlands.DG.DGCat.TR
import OAI.NumberTheory.Langlands.DG.DGCat.Compare

/-!
# Joint triangles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device

open _root_.CategoryTheory Limits DG DGCat


variable {E : DGCat.{0}} {D : Device E} {x y z : D.Cell}

lemma Joint.id (x : D.Cell) : Joint x x (𝟙 x.X) := by simp [Joint]

lemma Joint.comp {f : x.X ⟶ y.X} {g : y.X ⟶ z.X} (hf : Joint x y f) (hg : Joint y z g) :
    Joint x z (f ≫ g) := by
  rw [Joint, Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf,
    Category.assoc]

lemma Joint.add {f g : x.X ⟶ y.X} (hf : Joint x y f) (hg : Joint x y g) :
    Joint x y (f + g) := by
  rw [Joint, Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]

/-- Joint isomorphism. -/
def Like (x y : D.Cell) : Prop := ∃ e : x.X ≅ y.X, Joint x y e.hom

lemma Like.refl (x : D.Cell) : Like x x := ⟨.refl _, Joint.id x⟩

lemma Like.trans (h : Like x y) (h' : Like y z) : Like x z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨i, hi⟩ := h'
  exact ⟨e ≪≫ i, he.comp hi⟩

lemma Like.symm (h : Like x y) : Like y x := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  rw [Joint, Iso.symm_hom, ← cancel_epi (D.L.h.map e.hom),
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
  rw [← Category.assoc, he]; simp

variable [Stable E]

abbrev Cell.post (x : D.Cell) (n : ℤ) : D.Cell where
  X := (E.shiftF n).h.obj x.X
  slide := asIso (D.L.shiftMap n x.X) ≪≫
    ((D.M.shiftF n).h.mapIso x.slide ≪≫ (asIso (D.R.shiftMap n x.X)).symm)

@[reassoc]
lemma slide_post (x : D.Cell) (n : ℤ) :
    (x.post n).slide.hom ≫ D.R.shiftMap n x.X =
    D.L.shiftMap n x.X ≫ (D.M.shiftF n).h.map x.slide.hom := by
  simp [Cell.post]

lemma Joint.post {f : x.X ⟶ y.X} (hf : Joint x y f) (n : ℤ) :
    Joint (x.post n) (y.post n) ((E.shiftF n).h.map f) := by
  rw [Joint, ← cancel_mono (D.R.shiftMap n y.X), Category.assoc, Category.assoc,
    slide_post, D.R.shift_nat, D.L.shift_nat_assoc, slide_post_assoc,
    ← Functor.map_comp, ← Functor.map_comp, hf]

lemma Joint.fullCone {f : x.X ⟶ y.X} (hf : Joint x y f) :
    ∃ (z : D.Cell) (g : y.X ⟶ z.X) (h : z.X ⟶ E.S.obj x.X),
      E.FullTri f g h ∧ Joint y z g ∧ Joint z (x.post 1) h := by
  obtain ⟨Z, g, t⟩ := E.triCat.cone f
  obtain ⟨h, t⟩ := Tri.full t
  obtain ⟨i, hg, hh⟩ := (D.L.fullTri t).completeIso (D.R.fullTri t)
    x.slide y.slide hf
  refine ⟨⟨Z, i⟩, g, h, t, hg, ?_⟩
  rw [Joint, ← cancel_mono (D.R.shiftMap 1 x.X), Category.assoc, Category.assoc, slide_post,
    ← Category.assoc]
  exact hh

lemma Joint.cone {f : x.X ⟶ y.X} (hf : Joint x y f) :
    ∃ (z : D.Cell) (g : y.X ⟶ z.X), E.Tri f g ∧ Joint y z g := by
  obtain ⟨z, g, _, t, hg, -⟩ := hf.fullCone
  exact ⟨z, g, t.tri, hg⟩

lemma Joint.fiber {g : y.X ⟶ z.X} (hg : Joint y z g) :
    ∃ (x : D.Cell) (f : x.X ⟶ y.X), E.Tri f g ∧ Joint x y f := by
  obtain ⟨X, f, t⟩ := E.triCat.fiber g
  obtain ⟨_, t⟩ := Tri.full t
  obtain ⟨i, -, hf⟩ := ((D.L.fullTri t).rotate).completeIso ((D.R.fullTri t).rotate)
    y.slide z.slide hg
  refine ⟨⟨X, D.M.S.preimageIso i⟩, f, t.tri, ?_⟩
  change D.L.h.map f ≫ y.slide.hom = D.M.S.preimage i.hom ≫ D.R.h.map f
  apply D.M.S.map_injective
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage]
  simpa only [Preadditive.neg_comp, Preadditive.comp_neg, neg_inj] using hf

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
