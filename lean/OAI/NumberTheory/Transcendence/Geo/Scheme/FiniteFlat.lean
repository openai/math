module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.RingTheory.PrincipalIdealDomain
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Flat extension of a finite morphism near codimension one -/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

variable {A R S B : Type u} [CommRing A] [CommRing R] [CommRing S] [CommRing B]

open IsLocalRing in
private lemma free_over_pid [IsDomain A] [IsLocalRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra R S] [Module.Finite R S]
    (g : A →+* R) (flat : ((algebraMap R S).comp g).Flat)
    {a : A} (ha : a ≠ 0) (hm : g a ∈ maximalIdeal R) :
    Module.Free R S := by
  let := ((algebraMap R S).comp g).toAlgebra
  have : Module.Flat A S := flat
  have : Module.IsTorsionFree R S := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro x y h
    refine or_iff_not_imp_left.mpr fun hx => ?_
    have hle : maximalIdeal R ≤ (Ideal.span {x}).radical := by
      rw [Ideal.radical_eq_sInf]
      apply le_sInf
      rintro p ⟨hp,hpr⟩
      have hne : p ≠ ⊥ := ne_bot_of_le_ne_bot
        (Ideal.span_singleton_eq_bot.not.mpr hx) hp
      exact (eq_maximalIdeal (hpr.isMaximal hne)).ge
    obtain ⟨n,hn⟩ := hle hm
    obtain ⟨z,e⟩ := Ideal.mem_span_singleton.mp hn
    have h0 : a ^ n • y = 0 := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, map_pow g, e,
          ← Algebra.smul_def, mul_comm x, mul_smul, h, smul_zero]
    exact (smul_eq_zero.mp h0).resolve_left (pow_ne_zero _ ha)
  exact Module.free_of_flat_of_isLocalRing

set_option backward.isDefEq.respectTransparency false in
private lemma flat_baseChange [Algebra R S] [Module.FinitePresentation R S] [Algebra R B]
    (h : ∀ b, Sp.map (algebraMap R B) b ∈ Module.freeLocus R S) :
    Flat (pullback.fst (Sp.map (algebraMap R B)) (Sp.map (algebraMap R S))) := by
  have : Module.Projective B (B ⊗[R] S) := by
    rw [← Module.freeLocus_eq_univ_iff]
    exact Set.eq_univ_of_forall fun b => Module.comap_freeLocus_le (h b)
  rw [Sp.map, Sp.map, ← pullbackSpecIso_hom_fst',
      MorphismProperty.cancel_left_of_respectsIso @Flat, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

private lemma tensor_flat [Algebra R S] [Algebra R B] [Module.Flat R B]
    (g : A →+* R) [Flat (Sp.map (algebraMap R S) ≫ Sp.map g)] :
    ((algebraMap B (B ⊗[R] S)).comp ((algebraMap R B).comp g)).Flat := by
  have : Flat (Sp.map (algebraMap R B)) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  apply (Flat.SpecMap_iff (f := CommRingCat.ofHom
    ((algebraMap B (B ⊗[R] S)).comp ((algebraMap R B).comp g)))).mp
  rw [← Sp.map, Sp.map_comp, Sp.map_comp]
  unfold Sp.map at *
  rw [← pullbackSpecIso_inv_fst', Category.assoc, pullback.condition_assoc]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma mem_freeLocus_of_pid [IsDomain A] [Algebra R S] [Module.Finite R S]
    (g : A →+* R) [Flat (Sp.map (algebraMap R S) ≫ Sp.map g)]
    (y : Sp R) [IsDomain ((Sp R).Os y)] [IsPrincipalIdealRing ((Sp R).Os y)]
    (h : ¬ IsMax (Sp.map g y)) :
    y ∈ Module.freeLocus R S := by
  let B := Localization.AtPrime y.asIdeal
  have : IsDomain B := (Sp.osEquiv y).symm.injective.isDomain _
  have : IsPrincipalIdealRing B := .of_surjective _ (Sp.osEquiv y).surjective
  have hn : (Sp.map g y).asIdeal ≠ ⊥ := by
    intro e
    exact h (fun z _ => (PrimeSpectrum.le_iff_specializes (Sp.map g y) z).mp
      (show (Sp.map g y).asIdeal ≤ z.asIdeal by rw [e]; exact bot_le))
  obtain ⟨a,ha,ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  apply (Module.mem_freeLocus_iff_tensor (R := R) y B).mpr
  exact free_over_pid _ (tensor_flat g) ha'
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff B y.asIdeal (g a)).mpr ha)

private def HasFlatOpen {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :=
  ∃ (X' Y' : Scheme) (i : X' ⟶ X) (f' : X' ⟶ Y') (j : Y' ⟶ Y),
    IsPullback i f' f j ∧ IsOpenImmersion j ∧ y ∈ Set.range j ∧ IsAffine Y' ∧ Flat f'

private lemma hasFlatOpen_spec [IsDomain A] [IsNoetherianRing R]
    [Algebra R S] [Module.Finite R S]
    (g : A →+* R) [Flat (Sp.map (algebraMap R S) ≫ Sp.map g)]
    (y : Sp R) [IsDomain ((Sp R).Os y)] [IsPrincipalIdealRing ((Sp R).Os y)]
    (h : ¬ IsMax (Sp.map g y)) :
    HasFlatOpen (Sp.map (algebraMap R S)) y := by
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite _ _
  let U : (Sp R).Opens := ⟨Module.freeLocus R S, Module.isOpen_freeLocus⟩
  obtain ⟨B,j,_,z,hz⟩ := Scheme.exists_Spec_apply_eq (X := U)
    ⟨y,mem_freeLocus_of_pid (S := S) g y h⟩
  refine ⟨_, _, _, _, j ≫ U.ι, (IsPullback.of_hasPullback _ _).flip,
    inferInstance, ⟨z,congrArg Subtype.val hz⟩, inferInstance, ?_⟩
  let := (Sp.pre (j ≫ U.ι)).toAlgebra
  have e : Sp.map (algebraMap R B) = j ≫ U.ι := Sp.map_pre _
  rw [← e]
  apply flat_baseChange
  rw [e]
  exact fun b => (j b).property

variable {X Y T : Scheme.{u}}

private lemma HasFlatOpen.of_baseChange {X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {i : X' ⟶ X} {f' : X' ⟶ Y'} {j : Y' ⟶ Y} [IsOpenImmersion j]
    (sq : IsPullback i f' f j) {z : Y'} (h : HasFlatOpen f' z) :
    HasFlatOpen f (j z) := by
  obtain ⟨_,_,_,_,_,sq',_,⟨t,rfl⟩,a,b⟩ := h
  exact ⟨_,_,_,_,_, sq'.paste_horiz sq, inferInstance, ⟨t,rfl⟩, a,b⟩

private lemma hasFlatOpen_aff [IsDomain A] [IsNoetherianRing R]
    (f : X ⟶ Sp R) (g : Sp R ⟶ Sp A) [IsFinite f] [Flat (f ≫ g)]
    (y : Sp R) [IsDomain ((Sp R).Os y)] [IsPrincipalIdealRing ((Sp R).Os y)]
    (h : ¬ IsMax (g y)) : HasFlatOpen f y := by
  have := isAffine_of_isAffineHom f
  let i := X.isoSpec.inv
  let := (Sp.pre (i ≫ f)).toAlgebra
  have e : Sp.map (algebraMap R Γ(X, ⊤)) = i ≫ f := Sp.map_pre _
  have : Module.Finite R Γ(X, ⊤) := by
    rw [← RingHom.finite_algebraMap]
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom _)).mp
    change IsFinite (Sp.map (algebraMap R Γ(X, ⊤)))
    rw [e]
    infer_instance
  have : Flat (Sp.map (algebraMap R Γ(X, ⊤)) ≫ Sp.map (Sp.pre g)) := by
    rw [e, Sp.map_pre, Category.assoc]
    infer_instance
  apply HasFlatOpen.of_baseChange (i := i) (j := 𝟙 _) (z := y)
    (.of_horiz_isIso ⟨((Category.comp_id _).trans e).symm⟩)
  exact hasFlatOpen_spec (Sp.pre g) y (by rwa [Sp.map_pre])

/-- Flat near a PID stalk. If `f : X → Y` finite, `X` flat over an integral
affine base, and `y : Y` with PID stalk over a non-generic point of
that base, then `f` is flat after shrinking around `y`.
Indeed any nonzero parameter vanishing at the base point acts regularly,
so over the local ring at `y`, `f` becomes free. -/
lemma Scheme.Hom.exists_flat_open_of_pid [IsIntegral T] [IsAffine T]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) (g : Y ⟶ T) [IsFinite f] [Flat (f ≫ g)]
    (y : Y) [IsDomain (Y.Os y)] [IsPrincipalIdealRing (Y.Os y)] (h : ¬ IsMax (g y)) :
    ∃ (X' Y' : Scheme) (i : X' ⟶ X) (f' : X' ⟶ Y') (j : Y' ⟶ Y),
      IsPullback i f' f j ∧ IsOpenImmersion j ∧ y ∈ Set.range j ∧ IsAffine Y' ∧ Flat f' := by
  obtain ⟨R,j,_,z,rfl⟩ := Scheme.exists_Spec_apply_eq y
  have := isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion j)
  let e : Y.Os (j z) ≃+* (Sp R).Os z := RingEquiv.ofBijective (j.mapOs z)
    (ConcreteCategory.bijective_of_isIso (j.stalkMap z))
  have := e.symm.injective.isDomain _
  have := IsPrincipalIdealRing.of_surjective _ e.surjective
  let i := T.isoSpec.hom
  have : Flat (pullback.snd f j ≫ j ≫ g ≫ i) := by
    rw [← pullback.condition_assoc, ← Category.assoc f]
    infer_instance
  apply HasFlatOpen.of_baseChange (IsPullback.of_hasPullback f j)
  apply hasFlatOpen_aff (R := R) (A := Γ(T, ⊤)) _ (j ≫ g ≫ i)
  intro hm
  exact h (fun t ht => i.homeomorph.isInducing.specializes_iff.mp
    (hm (i.homeomorph.isInducing.specializes_iff.mpr ht)))

end AlgebraicGeometry
