module

public import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Open affine patches

Full faithfulness of `specMap` as used here, and basic lemmas for working
with maps into schemes over a field chart-by-chart.
-/

public section
noncomputable section
namespace SAV

open AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k]
variable {R S : Type} [CommRing R] [CommRing S]
variable [Algebra k R] [Algebra k S]

lemma specMap_injective :
    Function.Injective (specMap : (R →ₐ[k] S) → _) := by
  intro f g h
  have he : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
    Spec.map_injective (congrArg (fun h => h.left) h)
  ext x
  exact congrArg (fun h => CommRingCat.Hom.hom h x) he

lemma specMap_surjective :
    Function.Surjective (specMap : (R →ₐ[k] S) → _) := by
  intro f
  let g : CommRingCat.of R ⟶ CommRingCat.of S := Spec.preimage f.left
  have hg : Spec.map g = f.left := Spec.map_preimage _
  have hc : CommRingCat.ofHom (algebraMap k R) ≫ g =
      CommRingCat.ofHom (algebraMap k S) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hg]
    exact f.w
  refine ⟨⟨g.hom, fun x => congrArg (fun h => CommRingCat.Hom.hom h x) hc⟩, ?_⟩
  ext1
  exact hg

variable {X : Over (Spec (.of k))}

/-- Cover a point by an affine open over the ground field. -/
lemma exists_spec_patch (x : X.left) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (i : spec k R ⟶ X),
      IsOpenImmersion i.left ∧ x ∈ Set.range i.left := by
  obtain ⟨R, f, hf, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show x ∈ (⊤ : X.left.Opens) from trivial)
  letI : Algebra k R := (Spec.preimage (f ≫ X.hom)).hom.toAlgebra
  have h : f ≫ X.hom = (spec k R).hom := (Spec.map_preimage _).symm
  exact ⟨R, inferInstance, inferInstance, Over.homMk f h, hf, hx⟩

lemma finiteType_patch [LocallyOfFiniteType X.hom]
    (i : spec k R ⟶ X) [IsOpenImmersion i.left] : Algebra.FiniteType k R := by
  have h : LocallyOfFiniteType (spec k R).hom := by rw [← i.w]; infer_instance
  exact RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h)

/-- Lift a plot through an open patch. -/
lemma lift_spec_patch (i : spec k R ⟶ X) [IsOpenImmersion i.left]
    (p : spec k S ⟶ X) (h : Set.range p.left ⊆ Set.range i.left) :
    ∃ f : R →ₐ[k] S, specMap f ≫ i = p := by
  let m : spec k S ⟶ spec k R := Over.homMk (IsOpenImmersion.lift _ _ h)
    (by rw [← i.w, ← Category.assoc, IsOpenImmersion.lift_fac, p.w])
  obtain ⟨f, hf⟩ := specMap_surjective m
  refine ⟨f, ?_⟩
  rw [hf]
  ext1
  exact IsOpenImmersion.lift_fac _ _ h

lemma specMap_patch_injective (i : spec k R ⟶ X) [IsOpenImmersion i.left] :
    Function.Injective (fun f : R →ₐ[k] S => specMap f ≫ i) := by
  have := Over.mono_of_mono_left i
  exact fun _ _ h => specMap_injective ((cancel_mono i).mp h)

end SAV
