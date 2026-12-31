module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Relief

/-!
# Whirling

Precomposition rotates articles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Test

set_option backward.isDefEq.lazyProjDelta false
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj


variable {A B C : DGCat.{0}}

@[implicit_reducible] def Whirl (A B C : DGCat.{0}) :
    Enh A B ⥤ (Enh B C ⥤ Enh A C) where
  obj F := (F.pre C).h
  map f := {
    app X := postMap X f
    naturality _ _ g := (post_pre_comm g f).symm
  }
  map_id F := NatTrans.ext (funext fun X => postMap_id X F)
  map_comp f g := NatTrans.ext (funext fun X => postMap_comp X f g)

abbrev spin (C : DGCat.{0}) (F : Enh A B) := (F.pre C).h

lemma spin_unit (A C : DGCat.{0}) : spin C A.eta = 𝟭 _ := by
  change (A.eta.pre C).h = _
  rw [DGCat.Obj.eta_pre, Strict.id_h]

lemma spin_comp {D : DGCat.{0}} (G : Enh B D) (F : Enh A B) :
    spin C (G.comp F) = spin C G ⋙ spin C F := by
  change ((G.comp F).pre C).h = _
  rw [DGCat.Obj.comp_pre, Strict.comp_h]

/-- A spinning section, shorn of any coherence assertion. -/
def ray {F : Enh A A} (f : A.eta ⟶ F) (X : Enh A C) :
    X ⟶ (spin C F).obj X :=
  eqToHom (DGCat.Obj.comp_eta X).symm ≫ postMap X f

section

variable {K : Type*} [Category* K] {a b c : K}

lemma aligned_left (e : a = b) (f : b ⟶ c) : Aligned (eqToHom e ≫ f) f := by
  subst b
  exact .of_eq (Category.id_comp f)

lemma aligned_right (f : a ⟶ b) (e : b = c) : Aligned (f ≫ eqToHom e) f := by
  subst c
  exact .of_eq (Category.comp_id f)

end

lemma ray_post {F : Enh A A} (f : A.eta ⟶ F) (X : Enh A C) :
    Aligned (ray f X) (postMap X f) :=
  aligned_left _ _

lemma ray_natural {F : Enh A A} (f : A.eta ⟶ F)
    {X Y : Enh A C} (g : X ⟶ Y) :
    ray f X ≫ (spin C F).map g = g ≫ ray f Y :=
  Aligned.eq <| ((ray_post f X).comp (Aligned.refl (f := preMap _ g))).trans <|
    (Aligned.of_eq (post_pre_comm g f)).trans <|
    (preMap_eta g).comp (ray_post f Y).symm

variable (i : Enh A B) {F : Enh A A} {G : Enh B B}
    (α : G.comp i ≅ i.comp F)


section
variable {A' B' : Type*} [Category* A'] [Category* B'] {F G H I : A' ⥤ B'}

/-- Cadence. -/
def rotate (e : F = H) (e' : G = I) (i : F ≅ G) : H ≅ I :=
  e ▸ e' ▸ i

lemma rotate_hom (e : F = H) (e' : G = I) (i : F ≅ G) (x) :
    Aligned ((rotate e e' i).hom.app x) (i.hom.app x) := by
  subst H I
  exact .refl
end

def whirlIso : spin C G ⋙ spin C i ≅ spin C i ⋙ spin C F :=
  rotate (spin_comp G i) (spin_comp i F) ((Whirl A B C).mapIso α)

lemma whirlIso_postMap (X : Enh B C) :
    Aligned ((whirlIso i α).hom.app X) (postMap X α.hom) :=
  rotate_hom (spin_comp G i) (spin_comp i F) ((Whirl A B C).mapIso α) X

lemma whirlIso_back {f : A.eta ⟶ F} {g : B.eta ⟶ G}
    (h : Aligned (preMap i g ≫ α.hom) (postMap i f)) (X : Enh B C) :
    (spin C i).map (ray g X) ≫ (whirlIso i α).hom.app X =
      ray f ((spin C i).obj X) :=
  Aligned.eq <|
    ((((preMap_aligned i (ray g X)).symm.trans ((ray_post g X).pre i)).trans
        (preMap_postMap X i g)).comp (whirlIso_postMap i α X)).trans <|
    (Aligned.of_eq (postMap_comp X (preMap i g) α.hom).symm).trans <|
    (h.post X).trans <|
    (postMap_postMap X i f).symm.trans (ray_post f (X.comp i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
