module

import Mathlib.AlgebraicGeometry.Morphisms.Finite

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Proper universally bijective over smooth

A proper universally bijective morphism from a reduced scheme to a scheme
smooth over a field of characteristic zero is an isomorphism. On integral
affine opens we apply finite Galois closure and normality.
-/

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k]
variable {X Y : Scheme.{0}}

private lemma domain_lemma {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [IsIntegrallyClosed A] [CharZero A]
    (f : A →+* B) (hi : Function.Injective f) (hf : f.Finite)
    [UniversallyInjective (Sp.map f)] :
    Function.Bijective f := by
  let := f.toAlgebra
  have : Module.Finite A B := hf
  have : Algebra.FiniteType A B := hf.to_finiteType
  obtain ⟨T, _, _, i, _, _, _, _, hinv, hinj, _⟩ := hasInvariantCover A B hi
  have eq (j : B →ₐ[A] T) : i = j := by
    let K := FractionRing T
    let m := algebraMap T K
    have he : Sp.map (m.comp i.toRingHom) = Sp.map (m.comp j.toRingHom) := by
      have e := (tfae_universallyInjective (Sp.map f)).out 1 2
      apply e.mp inferInstance K
      beta_reduce
      rw [← Sp.map_comp, ← Sp.map_comp]
      apply congrArg Sp.map
      apply RingHom.ext
      intro a
      change m (i ((algebraMap A B) a)) = m (j ((algebraMap A B) a))
      rw [i.commutes, j.commutes]
    have he' := congrArg Sp.pre he
    rw [Sp.pre_map, Sp.pre_map] at he'
    exact AlgHom.ext (fun b => IsFractionRing.injective T K (DFunLike.congr_fun he' b))
  refine ⟨hi, fun b => ?_⟩
  obtain ⟨a, ha⟩ := (Algebra.isInvariant_iff A T _).mp hinv (i b)
    (fun g => (DFunLike.congr_fun (eq (g.toAlgHom.comp i)) b).symm)
  exact ⟨a, hinj ((i.commutes _).trans ha)⟩

private lemma affine_aux (π : Y ⟶ Sp k) [Smooth π] [IsAffine Y] [ConnectedSpace Y]
    (f : X ⟶ Y) [IsReduced X] [IsFinite f] [Surjective f] [UniversallyInjective f] : IsIso f := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have := π.isIntegral_of_smooth
  have he : IsHomeomorph f := isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨f.continuous, f.isClosedMap, f.injective, f.surjective⟩
  have : IrreducibleSpace X := (he.homeomorph _).irreducibleSpace_iff.mpr inferInstance
  have := isIntegral_of_irreducibleSpace_of_isReduced X
  let g : k →+* Γ(Y, ⊤) := Sp.pre (Y.isoSpec.inv ≫ π)
  have : CharZero Γ(Y, ⊤) := charZero_of_injective_ringHom g.injective
  have hg : Smooth (Sp.map g) := by rw [Sp.map_pre]; infer_instance
  let := g.toAlgebra
  have : Algebra.Smooth k Γ(Y, ⊤) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hg)
  have := Shared.isIntegrallyClosed_of_smooth k Γ(Y, ⊤)
  have : UniversallyInjective (Sp.map f.appTop.hom) := by
    change UniversallyInjective (Spec.map f.appTop)
    rw [← X.isoSpec.inv_hom_id_assoc (Spec.map f.appTop), Scheme.isoSpec_hom_naturality]
    exact MorphismProperty.comp_mem _ _ _ (by infer_instance) (MorphismProperty.comp_mem _ _ _
      (by infer_instance) (by infer_instance))
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  let : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr
    (domain_lemma f.appTop.hom (f.app_injective ⊤) f.finite_appTop)
  exact IsIso.of_isIso_fac_right (Scheme.isoSpec_hom_naturality f).symm

/-- Proper universally bijective over a smooth scheme in characteristic zero. -/
public theorem iso_of_proper_uniBijective_smooth
    (π : Y ⟶ Sp k) [Smooth π] (f : X ⟶ Y) [IsReduced X]
    [IsProper f] [Surjective f] [UniversallyInjective f] : IsIso f := by
  have := IsFinite.of_isProper_of_locallyQuasiFinite f
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) (fun y => ?_)
  let C : Y.Opens :=
    ⟨irreducibleComponent y, (π.isClopen_component_of_smooth
      (irreducibleComponent_mem_irreducibleComponents _)).isOpen⟩
  obtain ⟨U, hU, hy, hs⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ C from mem_irreducibleComponent)
  refine ⟨U, hy, ?_⟩
  have : IsAffine U := hU
  have h : IsPreirreducible (C : Set Y) := isIrreducible_irreducibleComponent.2
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace
    ⟨⟨y, hy⟩, h.open_subset U.isOpen hs⟩
  have : UniversallyInjective (f ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @UniversallyInjective) inferInstance _
  have : Surjective (f ∣_ U) :=
    IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance _
  exact affine_aux (U.ι ≫ π) _

namespace Scheme.Hom

variable {K : Type} [Field K] [IsAlgClosed K]

open Scheme.pt

public theorem iso_of_geom_bijective_proper
    (π : Y ⟶ Sp k) [Smooth π] (f : X ⟶ Y) [IsReduced X] [IsProper f]
    (s : (Sp k).pt K)
    (hi : ∀ x x' : (f ≫ π).fiberPt s, f.pt x.1 = f.pt x'.1 → x = x')
    (hs : ∀ y : π.fiberPt s, ∃ x : X.pt K, f.pt x = y.1) : IsIso f := by
  have : Surjective f := by
    rw [surjective_iff, ← Set.range_eq_univ]
    rw [← f.isClosedMap.isClosed_range.closure_eq]
    refine ((π.denseRange_geom s).mono ?_).closure_eq
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hs y
    beta_reduce
    rw [← hx, support_pt]
    exact Set.mem_range_self _
  suffices UniversallyInjective f from iso_of_proper_uniBijective_smooth π f
  rw [UniversallyInjective.iff_diagonal, surjective_iff, ← Set.range_eq_univ]
  rw [← (pullback.diagonal f).isClosedMap.isClosed_range.closure_eq]
  refine (((pullback.fst f f ≫ f ≫ π).denseRange_geom s).mono ?_).closure_eq
  rintro _ ⟨y, rfl⟩
  have e : (pullback.fst f f).pt y.1 = (pullback.snd f f).pt y.1 := by
    refine congrArg Subtype.val (hi ⟨(pullback.fst f f).pt _, ?_⟩ ⟨(pullback.snd f f).pt _, ?_⟩ ?_)
    · rw [← pt_comp]; exact y.2
    · rw [← pt_comp, ← pullback.condition_assoc]; exact y.2
    · simp only
      rw [← pt_comp, ← pt_comp, pullback.condition]
  have e' : (pullback.diagonal f).pt ((pullback.fst f f).pt y.1) = y.1 := by
    apply Scheme.pt.ext
    apply pullback.hom_ext <;> simp [hom_pt]
    exact congrArg Scheme.pt.hom e
  beta_reduce
  rw [← e', support_pt]
  exact Set.mem_range_self _

end Scheme.Hom

end AlgebraicGeometry
