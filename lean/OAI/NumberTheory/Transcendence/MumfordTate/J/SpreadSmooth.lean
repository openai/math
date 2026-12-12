module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadCoord
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff

import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Model
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Etale.Descent

import OAI.NumberTheory.Transcendence.Eff.Localization
import OAI.NumberTheory.Transcendence.Eff.MvRelations

/-!
# Smoothness of matrix models, effectively

Smooth over ℚ (correct coordinate algebra of a linear algebraic group).
Use openness of the smooth locus; semidecide smoothness over
localized integers by infinitesimal lifting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Model
open Groups Matrix MvPolynomial TensorProduct

variable {n : Type} {G : Model n}

section scalar

variable (G) (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

private lemma into {A : Type} [CommRing A] [Algebra R A]
    {w} (hw : ∀ p ∈ G.eqns, aeval w p = (0 : A)) :
    ∃ g : G.Coord R →ₐ[R] A, ∀ i, g (G.coord R i) = w i :=
  ⟨Ideal.Quotient.liftₐ _ (aeval w)
    (fun _ hp => (ideal_le_ker (R := R) (G := G) w).mpr hw hp), aeval_X w⟩

private lemma into_map {A : Type} [CommRing A] (f : G.Coord R →+* A) :
    ∀ p ∈ G.eqns, aeval (fun i => f (G.coord R i)) p = (0 : A) := by
  intro p hp
  let j := f.toIntAlgHom
  change aeval (fun i => j (G.coord R i)) p = _
  rw [← comp_aeval, AlgHom.comp_apply]
  have e := coord_eqns (R := R) (G := G) p hp
  exact (congrArg j e).trans (map_zero _)

theorem exists_scalarEquiv :
    ∃ e : S ⊗[R] G.Coord R ≃ₐ[S] G.Coord S, ∀ i, e (1 ⊗ₜ[R] G.coord R i) = G.coord S i := by
  obtain ⟨g,eg⟩ := into G R (w := G.coord S) coord_eqns
  let f : S ⊗[R] G.Coord R →ₐ[S] G.Coord S :=
    Algebra.TensorProduct.lift (Algebra.ofId S _) g (fun _ _ => .all ..)
  have ef (i) : f (1 ⊗ₜ[R] G.coord R i) = G.coord S i := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    exact eg i
  let j : G.Coord R →ₐ[R] (S ⊗[R] G.Coord R) := Algebra.TensorProduct.includeRight
  obtain ⟨k,ek⟩ := into G S (into_map G R (A := S ⊗[R] G.Coord R) j.toRingHom)
  change ∀ i, k (G.coord S i) = 1 ⊗ₜ[R] G.coord R i at ek
  refine ⟨.ofAlgHom f k (coord_ext fun i => ?_) (Algebra.TensorProduct.ext
    (Subsingleton.elim ..) (coord_ext (S := S ⊗[R] G.Coord R) fun i => ?_)), ef⟩
  · exact (congrArg f (ek i)).trans (ef i)
  · exact (congrArg k (ef i)).trans (ek i)

lemma smooth_base [Algebra.Smooth R (G.Coord R)] : Algebra.Smooth S (G.Coord S) :=
  .of_equiv (A := S ⊗[R] G.Coord R) (G.exists_scalarEquiv R S).choose

end scalar

section generic
variable [Fintype n] [DecidableEq n]

private lemma smooth_modelCoords (h : G.IsGroup ℂ) : Algebra.Smooth ℂ (modelCoords ℂ (G.pts ℂ)) := by
  rw [(definedOver_complex _).modelCoords_eq_rcoords, rcoords_complex, ← h.coe]
  have : Affine (G.group ℂ) := h.closed.affine
  exact smooth_group (G.group ℂ)

lemma smooth_complex (h : G.IsGroup ℂ) (hr : G.Reduced) : Algebra.Smooth ℂ (G.Coord ℂ) := by
  change G.ideal ℚ = _ at hr
  unfold Coord
  rw [← map_ideal (algebraMap ℚ ℂ), hr, G.definedOver.map_GLRelations ℂ,
    ← modelCoords.ker_subst]
  have := smooth_modelCoords h
  exact .of_equiv (Ideal.quotientKerAlgEquivOfSurjective (modelCoords.surjective_subst ℂ (G.pts ℂ))).symm

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
lemma smooth_rat (h : G.IsGroup ℂ) (hr : G.Reduced) : Algebra.Smooth ℚ (G.Coord ℚ) := by
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.codescendsAlong_faithfullyFlat (R' := ℂ)
    (S' := ℂ ⊗[ℚ] G.Coord ℚ) ?_ (RingHom.smooth_algebraMap.mpr ?_)
  · exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  · have := smooth_complex h hr
    exact .of_equiv (G.exists_scalarEquiv ℚ ℂ).choose.symm

end generic

section locus

open PrimeSpectrum

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private lemma disjoint_smooth {M : Submonoid A} (B : Type) [CommRing B]
    [Algebra A B] [IsLocalization M B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FormallySmooth R B] (p : PrimeSpectrum A)
    (h : Disjoint (p.asIdeal : Set A) M) :
    p ∈ Algebra.smoothLocus R A := by
  let P := p.asIdeal.primeCompl
  have hMP : M ≤ P := fun _ hx hp => Set.disjoint_left.mp h hp hx
  let T := Localization.AtPrime p.asIdeal
  have hT (x : M) : IsUnit (algebraMap A T x.val) :=
    IsLocalization.map_units T (⟨x.val, hMP x.property⟩ : P)
  let := (IsLocalization.lift (S := B) hT).toAlgebra
  have : IsScalarTower A B T := .of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (S := B) hT x).symm
  have : IsScalarTower R B T := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R A T, IsScalarTower.algebraMap_apply R A B,
      ← IsScalarTower.algebraMap_apply A B]
  have := IsLocalization.isLocalization_of_submonoid_le B T M P hMP
  have : Algebra.FormallySmooth B T := .of_isLocalization (P.map (algebraMap A B))
  exact Algebra.FormallySmooth.comp R B T

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private lemma spread_formallySmooth [Algebra.FinitePresentation R A] (M : Submonoid R)
    (K : Type) [CommRing K] [Algebra R K] [IsLocalization M K]
    [Algebra.FormallySmooth K (K ⊗[R] A)] :
    ∃ f ∈ M, Algebra.FormallySmooth (Localization.Away f) (Localization.Away f ⊗[R] A) := by
  let B := K ⊗[R] A
  let N := Algebra.algebraMapSubmonoid A M
  have : IsLocalization N B := (Algebra.isLocalization_iff_isPushout M K).mpr inferInstance
  have : Algebra.FormallySmooth R K := .of_isLocalization M
  have : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R K _
  let Z := (Algebra.smoothLocus R A)ᶜ
  let I := vanishingIdeal Z
  have hZI : zeroLocus (I : Set A) = Z := (zeroLocus_vanishingIdeal_eq_closure Z).trans
    Algebra.isOpen_smoothLocus.isClosed_compl.closure_eq
  have hmeet : ¬ Disjoint (I : Set A) N := by
    intro he
    obtain ⟨p,hp,hle,hd⟩ := I.exists_le_prime_disjoint N he
    let x : PrimeSpectrum A := ⟨p,hp⟩
    have hx : x ∈ Z := hZI ▸ (show x ∈ zeroLocus (I : Set A) from hle)
    exact hx (disjoint_smooth B x hd)
  obtain ⟨_, hfI,f,hf,rfl⟩ := Set.not_disjoint_iff.mp hmeet
  refine ⟨f,hf,?_⟩
  have hs : Algebra.FormallySmooth R (Localization.Away (algebraMap R A f)) :=
    Algebra.basicOpen_subset_smoothLocus_iff.mp fun p hp => by
      by_contra hn
      exact hp ((mem_vanishingIdeal Z _).mp hfI p hn)
  let S := Localization.Away f
  have : IsLocalization (Submonoid.powers (algebraMap R A f)) (S ⊗[R] A) := by
    rw [← Algebra.algebraMapSubmonoid_powers]
    exact (Algebra.isLocalization_iff_isPushout _ S).mpr inferInstance
  have : Algebra.FormallySmooth R (S ⊗[R] A) :=
    (Algebra.FormallySmooth.iff_of_equiv
      ((IsLocalization.algEquiv (Submonoid.powers (algebraMap R A f)) _ _).restrictScalars R)).mp hs
  have : Algebra.FormallyUnramified R S := .of_isLocalization (.powers f)
  exact .of_restrictScalars R S _

end locus

variable (G) in
lemma coord_fp (R : Type) [CommRing R] [Finite n] : Algebra.FinitePresentation R (G.Coord R) :=
  .quotient (Submodule.fg_span ((List.finite_toSet G.eqns).image _))

open scoped nonZeroDivisors

private lemma spread_coord [Finite n] {R : Type} [CommRing R] (M : Submonoid R)
    (K : Type) [CommRing K] [Algebra R K] [IsLocalization M K]
    (hs : Algebra.Smooth K (G.Coord K)) :
    ∃ f ∈ M, Algebra.Smooth (Localization.Away f) (G.Coord (Localization.Away f)) := by
  have : Algebra.Smooth K (K ⊗[R] G.Coord R) :=
    .of_equiv (G.exists_scalarEquiv R K).choose.symm
  have := G.coord_fp R
  obtain ⟨f,hf,hf'⟩ := spread_formallySmooth (A := G.Coord R) M K
  refine ⟨f,hf,⟨?_, G.coord_fp _⟩⟩
  exact (Algebra.FormallySmooth.iff_of_equiv (G.exists_scalarEquiv R _).choose).mp hf'

theorem exists_smooth [Fintype n] [DecidableEq n] (h : G.IsGroup ℂ) (hr : G.Reduced) :
    ∃ f : ℤ, f ≠ 0 ∧ Algebra.Smooth (Localization.Away f) (G.Coord (Localization.Away f)) := by
  obtain ⟨f,hf,hs⟩ := spread_coord ℤ⁰ ℚ (smooth_rat h hr)
  exact ⟨f, nonZeroDivisors.ne_zero hf, hs⟩

section closure

variable [Fintype n] [DecidableEq n]

lemma Reduced.closureIdeal (hr : G.Reduced) : G.ClosureIdeal ℚ := by
  rw [ClosureIdeal, Subsingleton.elim (Int.castRingHom ℚ) (algebraMap ℤ ℚ), map_GLRelations_int]
  exact hr

omit [Fintype n] [DecidableEq n] in
lemma exists_inj {R S : Type} [CommRing R] [CommRing S]
    [Module.Flat R (G.Coord R)]
    (φ : R →+* S) (hi : Function.Injective φ) :
    ∃ j : G.Coord R →ₐ[ℤ] G.Coord S, Function.Injective j ∧ (fun i => j (G.coord R i)) = G.coord S := by
  let := φ.toAlgebra
  obtain ⟨e,he⟩ := G.exists_scalarEquiv R S
  let ψ : G.Coord R →ₐ[R] G.Coord S :=
    (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  have hψ : Function.Injective ψ := e.injective.comp (Algebra.TensorProduct.includeRight_injective hi)
  exact ⟨ψ.restrictScalars ℤ,hψ,funext he⟩

omit [Fintype n] [DecidableEq n] in
private lemma mem_comap_iff {R : Type} [CommRing R] (p) :
    p ∈ (G.ideal R).comap (MvPolynomial.map (Int.castRingHom R)) ↔
      aeval (G.coord R) p = 0 := by
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mkₐ R (G.ideal R) (MvPolynomial.map (algebraMap ℤ R) p) = 0 ↔ _
  rw [← aeval_coord, aeval_map_algebraMap]

lemma ClosureIdeal.of_flat {R S : Type} [CommRing R] [CommRing S]
    [Module.Flat R (G.Coord R)]
    (h : G.ClosureIdeal S) (φ : R →+* S) (hi : Function.Injective φ) :
    G.ClosureIdeal R := by
  obtain ⟨j,hj,ej⟩ := exists_inj (G := G) φ hi
  refine le_antisymm closureIdeal_le (Ideal.map_le_iff_le_comap.mpr fun p hp => ?_)
  have hps := (mem_comap_iff (G := G) (R := S) p).mp ((Ideal.map_le_iff_le_comap.mp h.ge) hp)
  rw [mem_comap_iff, ← hj.eq_iff, map_zero, ← AlgHom.comp_apply, comp_aeval, ej]
  exact hps

lemma _root_.OAI.NumberTheory.Transcendence.MumfordTate.J.Inverted.int {R : Type} [CommRing R] {b : ℕ}
    (h : Inverted b R) {f : ℤ} (hf : f ≠ 0) (hf' : f.natAbs ≤ b) : IsUnit (f : R) := by
  have := h _ (Int.natAbs_pos.mpr hf) hf'
  rcases Int.natAbs_eq f with e|e
  · rwa [e,Int.cast_natCast]
  · rw [e,Int.cast_neg,Int.cast_natCast]; exact this.neg

def SmoothAways (G : Model n) (b : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R], Inverted b R → G.ClosureIdeal R ∧ Algebra.Smooth R (G.Coord R)

private lemma away (hr : G.Reduced) {f : ℤ} (hf : f ≠ 0)
    (hs : Algebra.Smooth (Localization.Away f) (G.Coord (Localization.Away f))) :
    G.SmoothAways f.natAbs := by
  let φ := Localization.awayLift (Int.castRingHom ℚ) f
    (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hf))
  have hi : Function.Injective φ := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (.powers f) φ).mpr fun x y =>
      ⟨fun h => congrArg _ h, fun e => congrArg _ (Int.cast_injective (α := ℚ) ?_)⟩
    simpa using e
  intro R _ hb
  let ψ := Localization.awayLift (Int.castRingHom R) f (hb.int hf le_rfl)
  have := Algebra.Smooth.flat (Localization.Away f) (G.Coord (Localization.Away f))
  let := ψ.toAlgebra
  exact ⟨(hr.closureIdeal.of_flat φ hi).map ψ, G.smooth_base (Localization.Away f) R⟩

end closure

open Effective

theorem can_smoothAways :
    Can (ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n],
      finData n ⟶ₑ INPUT G : Model n, ALL (_ : G.IsGroup ℂ) (_ : G.Reduced),
      FIND b : ℕ, G.SmoothAways b) := by
  eff_intro' n G h hr
  eff_obtain f hf : FIND f : ℤ, f ≠ 0 ∧
      Algebra.FormallySmooth (Localization.Away f) (G.Coord (Localization.Away f))
  · eff_search
    · obtain ⟨f,hf,hs⟩ := exists_smooth h hr
      exact ⟨f,hf,hs.1⟩
    · eff
    · unfold Coord ideal
      eff
  eff_use f.natAbs
  · eff
  · exact away hr hf.1 ⟨hf.2,G.coord_fp _⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Model
