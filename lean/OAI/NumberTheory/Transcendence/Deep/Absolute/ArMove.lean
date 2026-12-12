module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArSpace
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ValBase
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-!
# The structure pair under base change
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.arSpace

variable {A B k k' : Type} [CommRing A] [CommRing B] [Field k] [Field k']

def over (ι : B →+* k) (b : A →+* B) : ValBase (arSpace ι) A :=
  .mk (fun _ => Sp.map b) (fun _ => Category.id_comp _)

@[simp] lemma over_π (ι : B →+* k) (b : A →+* B) (X : SchFT k) :
    (over ι b).π X = Sp.map b := rfl

variable {ι : A →+* k} {ι' : B →+* k'}

@[implicit_reducible]
def generic (ι : A →+* k) : arSpace (RingHom.id k) ⟶ arSpace ι where
  app X := Arrow.homMk (𝟙 _) (Sp.map ι) (by simp [hom])
  naturality _ _ f := Arrow.hom_ext _ _
    ((Category.comp_id f.hom).trans (Category.id_comp _).symm)
    ((Category.id_comp (Sp.map ι)).trans (Category.comp_id _).symm)

@[simp] lemma generic_left (X : SchFT k) : ((generic ι).app X).left = 𝟙 _ := rfl
@[simp] lemma generic_right (X : SchFT k) : ((generic ι).app X).right = Sp.map ι := rfl

variable (σ : k →+* k') (ρ : A →+* B) (h : σ.comp ι = ι'.comp ρ)

include h in
@[implicit_reducible]
def baseChange : SFT.baseChangeFunctor (Sp.map σ) ⋙ arSpace ι' ⟶ arSpace ι where
  app X := Arrow.homMk (X.cart (Sp.map σ)).hom (Sp.map ρ) (by
    change _ ≫ X.π ≫ Sp.map ι =
      ((X.baseChange (Sp.map σ)).π ≫ Sp.map ι') ≫ _
    rw [SFT.Cart.over_assoc, Category.assoc, ← Sp.map_comp, h, Sp.map_comp])
  naturality _ _ f := Arrow.hom_ext _ _ (SFT.baseChange_cart f (Sp.map σ))
    ((Category.id_comp (Sp.map ρ)).trans (Category.comp_id _).symm)

@[simp] lemma baseChange_left (X) :
    ((baseChange σ ρ h).app X).left = (X.cart (Sp.map σ)).hom := rfl

@[simp] lemma baseChange_right (X) :
    ((baseChange σ ρ h).app X).right = Sp.map ρ := rfl

lemma generic_baseChange (X : SchFT k) :
    (generic ι').app (X.baseChange (Sp.map σ)) ≫ (baseChange σ ρ h).app X =
      (baseChange σ σ (ι := .id k) (ι' := .id k') (by simp)).app X ≫ (generic ι).app X :=
  Arrow.hom_ext _ _
    ((Category.id_comp (X.cart (Sp.map σ)).hom).trans (Category.comp_id _).symm)
    (show Sp.map ι' ≫ Sp.map ρ = Sp.map σ ≫ Sp.map ι from by
      rw [← Sp.map_comp, ← h, Sp.map_comp])

end OAI.NumberTheory.Transcendence.Deep.arSpace
