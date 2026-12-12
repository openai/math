module

public import OAI.NumberTheory.Transcendence.Geo.Log.Uniform
public import OAI.NumberTheory.Transcendence.Geo.QC.SpreadBasis

/-!
# Spreading uniform cohomology

A basis of de Rham cohomology over ℚ[t] spreads at almost all
primes, compatibly with arbitrary base change — provided cohomology
in *all* degrees is free, for a solid diagram over ℤ[1/N][t].

More generally we can spread from an arbitrary localization where
cohomology is free. Since the complex has only finitely many nonzero
cohomology groups, we can just intersect the finitely many conditions
(one per group) on denominators.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar

variable [CohFacts] {J : Type} [SmallCategory J] {W : Cell J}
variable {S T : LogSch} {F : J ⥤ LogFam S} {G : J ⥤ LogFam T}
  {u : T ⟶ S} {f : DMap G F u} {I : Type} [Finite I] {i : ℤ}

section General

variable {R K : Type} [CommRing R] [CommRing K] [IsNoetherianRing R] [Nontrivial K]

lemma Solid.spread (hF : Solid F)
    (s : S.X ⟶ Sp R) [IsIso s] (t : T.X ⟶ Sp K) [IsIso t]
    (σ : R →+* K) {A : Submonoid R} (ha : Localizes σ A)
    (hf : f.IsBC) (sq : u.hom ≫ s = t ≫ Sp.map σ) (hG : Uniform G t W) :
    letI := drScalar G t.spSections
    ∀ b : Module.Basis I K (hcell G W i),
    ∃ d ∈ A, ∀ {L : Type} [CommRing L] [IsNoetherianRing L]
      (τ : R →+* L), τ.Flat → IsUnit (τ d) →
    ∀ {U : LogSch} (r : U.X ⟶ Sp L) [IsIso r] {H : J ⥤ LogFam U}, Solid H →
    ∀ {v : U ⟶ S} {g : DMap H F v}, g.IsBC → v.hom ≫ s = r ≫ Sp.map τ →
    letI := drScalar H r.spSections
    Uniform H r W ∧
      ∃ c : Module.Basis I L (hcell H W i), ∀ j, ∃ z ∈ A, IsUnit (τ z) ∧
        ∃ x, f.hcell W i x = σ z • b j ∧ g.hcell W i x = τ z • c j := by
  let := drScalar F s.spSections
  let := drScalar G t.spSections
  intro b
  have hσ : σ.Flat := by
    let := σ.toAlgebra
    have : IsLocalization A K := ha
    exact IsLocalization.flat _ A
  have hf' := hF.bc s W t σ hf sq (.inl hσ)
  have fin : ∀ k, Module.Finite R (hcell F W k) := hF.finite s W
  have fp (k) := Module.finitePresentation_of_finite R (hcell F W k)
  have fr : ∀ k, Module.Free K (hcell G W k) := hG.free
  obtain ⟨⟨m,hm⟩,n,hn⟩ := hF.bounded s W
  choose e he hfree using fun k => (hf' k).spread_free ha
  obtain ⟨d,hd,hd'⟩ := (hf' i).spread_basis ha b
  refine ⟨d * ∏ k ∈ Finset.Icc m n, e k, mul_mem hd (prod_mem fun k _ => he k), ?_⟩
  intro L _ _ τ hτ hu U r _ H hH v g hg sq'
  let := drScalar H r.spSections
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_iff] at hu
  have hg' := hF.bc s W r τ hg sq' (.inl hτ)
  refine ⟨hH.uniform r W ?_, hd' τ hu.1 _ (hg' i)⟩
  intro k
  by_cases hk : k ∈ Finset.Icc m n
  · exact hfree k τ (hu.2 _ hk) _ (hg' k)
  · have : Subsingleton (hcell F W k) := by
      rw [Finset.mem_Icc] at hk
      rcases show k < m ∨ n < k by omega with h | h
      · exact hm k h
      · exact hn k h
    exact Module.Free.of_basis ((hg' k).basis (Module.Free.chooseBasis R _))

end General

open Polynomial

variable {R : Type} [CommRing R]

omit [CohFacts] in
private lemma poly_flat (N : ℤ) [IsLocalization.Away N R]
    {B : Type} [CommRing B] [Module.Flat ℤ B] (τ : R →+* B) :
    (mapRingHom τ).Flat := by
  let := τ.toAlgebra
  have : Module.Flat R B :=
    (Module.flat_iff_of_isLocalization R (.powers N) B).mpr inferInstance
  let := Polynomial.algebra R B
  exact Module.Flat.of_linearEquiv
    (Algebra.IsPushout.equiv R R[X] B B[X]).symm.toLinearEquiv

omit [CohFacts] in
private lemma poly_rat (N : ℤ) (hN : N ≠ 0) [IsLocalization.Away N R]
    (σ : R →+* ℚ) :
    Localizes (mapRingHom σ) ((nonZeroDivisors ℤ).map (Int.castRingHom R[X])) := by
  let := σ.toAlgebra
  have := IsLocalization.isLocalization_of_submonoid_le R ℚ (.powers N)
    (nonZeroDivisors ℤ) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hN))
  rw [Subsingleton.elim (Int.castRingHom _) (C.comp (algebraMap ℤ R))]
  change Localizes _ ((nonZeroDivisors ℤ).map
    (C.toMonoidHom.comp (algebraMap ℤ R).toMonoidHom))
  rw [← Submonoid.map_map]
  exact Polynomial.isLocalization ((nonZeroDivisors ℤ).map (algebraMap ℤ R)) _

/-- Spread a rational frame compatible with base change at almost all primes. -/
theorem Solid.spreadQ (hF : Solid F)
    (s : S.X ⟶ Sp R[X]) [IsIso s] (t : T.X ⟶ Sp ℚ[X]) [IsIso t]
    (N : ℤ) (hN : N ≠ 0) [IsLocalization.Away N R]
    (σ : R →+* ℚ)
    (hf : f.IsBC) (sq : u.hom ≫ s = t ≫ Sp.map (mapRingHom σ)) (hG : Uniform G t W) :
    letI := drScalar G t.spSections
    ∀ b : Module.Basis I ℚ[X] (hcell G W i),
    ∃ d : ℤ, d ≠ 0 ∧ ∀ {B : Type} [CommRing B] [IsNoetherianRing B] [Module.Flat ℤ B],
      IsUnit (d : B) → ∀ τ : R →+* B,
    ∀ {U : LogSch} (r : U.X ⟶ Sp B[X]) [IsIso r] {H : J ⥤ LogFam U}, Solid H →
    ∀ {v : U ⟶ S} {g : DMap H F v}, g.IsBC →
      v.hom ≫ s = r ≫ Sp.map (mapRingHom τ) →
    letI := drScalar H r.spSections
    Uniform H r W ∧
      ∃ c : Module.Basis I B[X] (hcell H W i), ∀ j, ∃ z : ℤ, z ≠ 0 ∧
        ∃ x, f.hcell W i x = z • b j ∧ g.hcell W i x = z • c j := by
  have := IsLocalization.isNoetherianRing (.powers N) R inferInstance
  let := drScalar G t.spSections
  intro b
  obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := hF.spread s t _ (poly_rat N hN σ) hf sq hG b
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  intro B _ _ _ hu τ U r _ H hH v g hg sq'
  let := drScalar H r.spSections
  have hu' : IsUnit (mapRingHom τ ((Int.castRingHom R[X]) d)) := by
    rw [Int.coe_castRingHom, map_intCast, ← map_intCast (C : B →+* _)]
    exact hu.map _
  obtain ⟨a,c,hc⟩ := h _ (poly_flat N τ) hu' r hH hg sq'
  refine ⟨a,c,fun j => ?_⟩
  obtain ⟨_, ⟨z,hz,rfl⟩, _, x, h1,h2⟩ := hc j
  rw [Int.coe_castRingHom, map_intCast, Int.cast_smul_eq_zsmul] at h1 h2
  exact ⟨z,nonZeroDivisors.ne_zero hz,x,h1,h2⟩

end OAI.NumberTheory.Transcendence.LogFam
