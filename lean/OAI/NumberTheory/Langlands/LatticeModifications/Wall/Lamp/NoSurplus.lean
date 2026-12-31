module

public import OAI.NumberTheory.Langlands.AG.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A finite fibre over an algebraically closed field acquires no new geometric points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Lamp

open Langlands

variable {k : Type} [Field k] [IsAlgClosed k]

private lemma factor {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Module.Finite k A] [IsDomain B] (f : A →ₐ[k] B) :
    ∃ g : A →ₐ[k] k, ∀ x, algebraMap k B (g x) = f x := by
  have : Module.Finite k f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let e : k ≃ₐ[k] f.range := AlgEquiv.ofBijective (Algebra.ofId _ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp f.rangeRestrict, fun x =>
    congrArg Subtype.val (e.apply_symm_apply (f.rangeRestrict x))⟩

omit [IsAlgClosed k] in
lemma no_surplus {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
    {X Y : Space k} {f : X ⟶ Y} (hf : FiniteMap f)
    {B : CommAlgCat.{0} k} [IsDomain B] (φ : CommAlgCat.of k K ⟶ B)
    {x : X B} {y : Y (CommAlgCat.of k K)}
    (e : f.app x = Y.map φ y) :
    ∃ z, f.app z = y ∧ X.map φ z = x := by
  obtain ⟨A,u,i,h⟩ := hf.affine.exists_sq (ofPoint y)
  let : Algebra K A := u.hom.toRingHom.toAlgebra
  let : Algebra K B := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r =>
    (u.hom.commutes r).symm)
  have : Module.Finite K A := by
    rw [← RingHom.finite_algebraMap]
    exact hf.ring h
  obtain ⟨t,ht,eq⟩ := h.exists_app x φ e
  let s : A →ₐ[K] B :=
    { t.hom.toRingHom with
      commutes' := fun c => congrArg (fun z => z.hom c) eq }
  obtain ⟨g,hg⟩ := factor s
  let v : A ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (g.restrictScalars k)
  have hv : u ≫ v = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext fun a => g.commutes a)
  refine ⟨i.app v, ?_, ?_⟩
  · erw [← comp_app,h.w,comp_app]
    change Y.map (u ≫ v) y = _
    rw [hv, Y.map_id]
  · erw [← i.naturality]
    exact (congrArg i.app (CommAlgCat.hom_ext (AlgHom.ext hg))).trans ht

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
