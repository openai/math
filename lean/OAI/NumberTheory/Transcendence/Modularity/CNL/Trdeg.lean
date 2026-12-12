module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Dimension bound from transcendence degree of dense subalgebras

For a compact Hausdorff Noetherian local algebra over a DVR (flat) or a
field as here, a dense subalgebra has transcendence degree at least the
relative dimension. Apply normalization choosing the parameters in the
dense subalgebra. We state the resulting bound in a convenient form for
estimating locus dimensions. Compare `Shared.Exchange` for a similar use
of the algebraic matroid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function Cardinal IsLocalRing MvPowerSeries

lemma independent_X (σ O : Type*) [CommRing O] :
    AlgebraicIndependent O (X : σ → MvPowerSeries σ O) := by
  have e : MvPolynomial.aeval X =
      (MvPolynomial.coeToMvPowerSeries.algHom O : MvPolynomial σ O →ₐ[O] _) := by
    ext
    simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
  intro p q h
  rw [e] at h
  simpa [MvPolynomial.coeToMvPowerSeries.algHom_apply] using h

lemma algebraic_adjoin_of_field {O F : Type*} [CommRing O] [Field F] [Algebra O F]
    {s : Set F} {x : F}
    (h : IsAlgebraic (Subfield.closure (Set.range (algebraMap O F) ∪ s)) x) :
    IsAlgebraic (Algebra.adjoin O s) x := by
  let K := Subfield.closure (Set.range (algebraMap O F) ∪ s)
  let A := Algebra.adjoin O s
  have le {y} (hy : y ∈ A) : y ∈ K :=
    Algebra.adjoin_induction (p := fun y _ ↦ y ∈ K)
      (fun _ hy ↦ Subfield.subset_closure (Or.inr hy))
      (fun _ ↦ Subfield.subset_closure (Or.inl (Set.mem_range_self _)))
      (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hy
  let := ((algebraMap A F).codRestrict K (fun y ↦ le y.property)).toAlgebra
  have : IsScalarTower A K F := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic A K := by
    have alg {y} (hy : y ∈ A) : IsAlgebraic A y := isAlgebraic_algebraMap (⟨y, hy⟩ : A)
    refine ⟨fun y ↦ (isAlgebraic_algebraMap_iff (A := F) (by exact Subtype.val_injective)).mp ?_⟩
    refine Subfield.closure_induction (p := fun y _ ↦ IsAlgebraic A y)
      ?_ (alg (one_mem A)) (fun _ _ _ _ ↦ IsAlgebraic.add) (fun _ _ ↦ IsAlgebraic.neg)
      (fun _ _ ↦ IsAlgebraic.inv) (fun _ _ _ _ ↦ IsAlgebraic.mul) y.property
    rintro z (⟨r, rfl⟩|hz)
    · exact alg (A.algebraMap_mem _)
    · exact alg (Algebra.subset_adjoin hz)
  exact (show IsAlgebraic K x from h).restrictScalars A

open AlgebraicIndependent

/-- If a topological generating set maps to elements algebraic over a
`k`-generated field (over the base), the relative dimension is at most `k`. -/
theorem dim_le_of_dense_algebraic {O F ι : Type} [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    (R : CNL O) [Algebra.HasGoingDown O R] {s : Set R}
    (hs : Dense (Algebra.adjoin O s : Set R))
    [Field F] [Algebra O F] (f : R →ₐ[O] F) (hf : Injective f) [Finite ι] (u : ι → F)
    (h : ∀ y ∈ s, IsAlgebraic
      (Subfield.closure (Set.range (algebraMap O F) ∪ Set.range u)) (f y)) :
    ringKrullDim R ≤ ringKrullDim O + Nat.card ι := by
  obtain ⟨d, g, hd, hg, -, hX⟩ := normalization R hs
  let x := fun i ↦ f (g (X i))
  have hx : AlgebraicIndependent O x :=
    ((independent_X _ O).map' (f := g) hg).map' (f := f) hf
  have : FaithfulSMul O F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hx.algebraMap_injective
  let A := Algebra.adjoin O (Set.range u)
  have hle : Set.range x ⊆ (matroid O F).closure (Set.range u) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact (Algebra.adjoin_le (S := ((Subalgebra.algebraicClosure A F).restrictScalars O).comap f)
      fun y hy ↦ algebraic_adjoin_of_field (h y hy)) (hX i)
  have hc : Nat.card (Fin d) ≤ Nat.card ι := by
    refine toNat_le_toNat ?_ mk_lt_aleph0
    rw [show #(Fin d) = #(Set.range x) by simpa using (mk_range_eq_of_injective hx.injective).symm]
    apply ((matroid_indep_iff.mpr hx.to_subtype_range).cardinalMk_le_cRk_of_subset hle).trans
    rw [Matroid.cRk_closure]
    exact (Matroid.cRk_le_cardinalMk _ _).trans mk_range_le
  rw [Nat.card_fin] at hc
  rw [dim_eq, dim_eq, hd, Nat.cast_add]
  gcongr

end OAI.NumberTheory.Transcendence.Modularity.CNL
