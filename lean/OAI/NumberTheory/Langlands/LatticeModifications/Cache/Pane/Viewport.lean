module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Window

/-! Source compatibility as squares. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Rees

lemma id_square {C : Type} [SmallCategory C] {x y : C} {f g : x ⟶ y} (e : Aligned f g) :
    f ≫ 𝟙 y = 𝟙 x ≫ g := by simp [e.eq]

lemma inverse_square {C : Type} [SmallCategory C] {x y x' y' : C}
    (i : x ≅ x') (j : y ≅ y') {f : x ⟶ y} {g : x' ⟶ y'}
    (h : f ≫ j.hom = i.hom ≫ g) : g ≫ j.inv = i.inv ≫ f := by
  rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h]
  simp

variable {A B M : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    [SmallCategory B] [Preadditive B] [Linear ℚ B]
    {X D C : DGCat.{0}} (g : B ⥤ X.Obj) [g.Additive] (p : A → B → Prop)
    (a : Nick M (cpx A) (X ⇉ D)) {x y : Pad p} (u : x ⟶ y)

attribute [local irreducible] DGCat.instCategoryObj

lemma shift_square :
    ((panel (window g p) a).map u).src ≫ (plate (window g p) a y).hom.src =
      (plate (window g p) a x).hom.src ≫
        (a.post (vert D (g.obj x.x)).enh).src.h.map ((cpx.ι A).map u.s) ≫
          (a.src.ob ((cpx.ι A).obj y.s)).h.map (g.map u.x) :=
  id_square (via_vert g p a u)

variable (b : Nick M (cpx A) C) (i : Enh C (X ⇉ D))

lemma post_square :
    ((panel (window g p) (b.post i)).map u).src ≫ (receipt (window g p) b i y).hom.src =
      (receipt (window g p) b i x).hom.src ≫
        (i.h ⋙ (vert _ (g.obj x.x)).h).map (b.src.h.map ((cpx.ι A).map u.s)) ≫
        (i.ob (b.src.ob ((cpx.ι A).obj y.s))).h.map (g.map u.x) :=
  id_square (via_post g p b i u)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
