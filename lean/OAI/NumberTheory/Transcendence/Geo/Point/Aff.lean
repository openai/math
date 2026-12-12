module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Affine SFT schemes -/

@[expose] public section
noncomputable section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SFT

variable (R A B C : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra.FiniteType R A] [Algebra.FiniteType R B]
  [Algebra.FiniteType R C]

/-- Affine SFT scheme of a finite type algebra. -/
abbrev aff : SchFT R where
  X := Sp A
  π := Sp.map (algebraMap R A)
  sft := {
    toIsSeparated := by infer_instance
    toQuasiCompact := by infer_instance
    toLocallyOfFiniteType := by
      rw [Sp.map, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  }

variable {R A B C}

def affMap (f : A →ₐ[R] B) : aff R B ⟶ aff R A where
  hom := Sp.map f.toRingHom
  over := by
    change Sp.map _ ≫ Sp.map _ = Sp.map _
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)

lemma affMap_hom (f : A →ₐ[R] B) : (affMap f).hom = Sp.map f.toRingHom := rfl

@[simp] lemma affMap_id : affMap (AlgHom.id R A) = 𝟙 _ :=
  Hom.ext Sp.map_id

lemma affMap_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    affMap (g.comp f) = affMap g ≫ affMap f :=
  Hom.ext (Sp.map_comp g.toRingHom f.toRingHom)

def affPre (f : aff R B ⟶ aff R A) : A →ₐ[R] B where
  toRingHom := Sp.pre f.hom
  commutes' r := by
    have : (Sp.pre f.hom).comp (algebraMap R A) = algebraMap R B := by
      rw [← Sp.pre_map ((Sp.pre _).comp _), Sp.map_comp, Sp.map_pre]
      change Sp.pre (f.hom ≫ (aff R A).π) = _
      rw [f.over]
      exact Sp.pre_map _
    exact DFunLike.congr_fun this r

@[simp] lemma affMap_pre (f : aff R B ⟶ aff R A) : affMap (affPre f) = f :=
  Hom.ext (Sp.map_pre _)

@[simp] lemma affPre_map (f : A →ₐ[R] B) : affPre (affMap f) = f :=
  AlgHom.coe_ringHom_injective (Sp.pre_map _)

def affHomEquiv : (A →ₐ[R] B) ≃ (aff R B ⟶ aff R A) :=
  ⟨affMap, affPre, affPre_map, affMap_pre⟩

lemma affMap_injective : Function.Injective (affMap : (A →ₐ[R] B) → _) :=
  affHomEquiv.injective

@[simps] def affIso (e : A ≃ₐ[R] B) : aff R B ≅ aff R A where
  hom := affMap e.toAlgHom
  inv := affMap e.symm.toAlgHom
  hom_inv_id := by
    rw [← affMap_comp, ← affMap_id]
    exact congrArg affMap (AlgHom.ext e.apply_symm_apply)
  inv_hom_id := by
    rw [← affMap_comp, ← affMap_id]
    exact congrArg affMap (AlgHom.ext e.symm_apply_apply)

/-- Affine SFT schemes come from finite-type algebras. -/
lemma exists_aff (X : SchFT R) [IsAffine X.X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A),
      Nonempty (X ≅ aff R A) := by
  let e := X.X.isoSpec
  let f := Sp.pre (e.inv ≫ X.π)
  have hf : Sp.map f = _ := Sp.map_pre (e.inv ≫ X.π)
  have : LocallyOfFiniteType (Sp.map f) := by rw [hf]; infer_instance
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
  refine ⟨_, _, f.toAlgebra, this, ⟨isoMk e ?_⟩⟩
  change e.hom ≫ Sp.map f = _
  rw [hf, e.hom_inv_id_assoc]

open scoped TensorProduct

lemma _root_.AlgebraicGeometry.Sp.pb_tensor (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] :
    IsPullback (Sp.map (algebraMap S (S ⊗[R] T)))
      (Sp.map Algebra.TensorProduct.includeRight.toRingHom)
      (Sp.map (algebraMap R S)) (Sp.map (algebraMap R T)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S T)

/-- Tensor product as base change. -/
def affCart (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra.FiniteType R A] :
    Cart (Sp.map (algebraMap R S)) (aff S (S ⊗[R] A)) (aff R A) :=
  ⟨Sp.map Algebra.TensorProduct.includeRight.toRingHom, (Sp.pb_tensor _ _ _).flip⟩

variable (S : Type u) [CommRing S] [Algebra R S]

lemma affCart_hom :
    (affCart R S A).hom = Sp.map Algebra.TensorProduct.includeRight.toRingHom := rfl

lemma affCart_comm (f : A →ₐ[R] B) :
    (affCart R S B).Comm (affCart R S A)
      (affMap (Algebra.TensorProduct.map (AlgHom.id S S) f)) (affMap f) := by
  rw [Cart.Comm, affMap_hom, affMap_hom, affCart_hom, affCart_hom, ← Sp.map_comp, ← Sp.map_comp]
  refine congrArg Sp.map (RingHom.ext fun x => ?_)
  exact Algebra.TensorProduct.map_tmul ..

end AlgebraicGeometry.SFT
