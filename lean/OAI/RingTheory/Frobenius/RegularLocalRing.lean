module

public import OAI.RingTheory.Frobenius.Finite
public import OAI.RingTheory.LocalAlgebra.Cotangent
public import OAI.RingTheory.LocalAlgebra.RegularSmooth
public import OAI.RingTheory.Dimension.KrullDimension
public import OAI.RingTheory.Frobenius.PartialDerivative
public import OAI.RingTheory.Frobenius.SeparatingBasis

/-!
# Derivations and p-bases of regular local rings

Let `R` be an essentially finite type algebra over a perfect field `k` of positive
characteristic. When `R` is local, the space of absolute derivations into the residue
field has dimension equal to the embedding dimension plus the transcendence degree
of the residue field over `k`. It has dimension at least the transcendence degree of
`R` over `k`, with equality precisely when `R` is regular.

In a regular local ring, a finite tuple is a p-basis exactly when evaluating these
derivations on the tuple gives coordinates on the space of derivations.
This criterion allows us to select a p-basis from a p-spanning family or to
extend a given partial system of parameters to a p-basis.
-/

public section

namespace OAI.RingTheory.Frobenius

open OAI.RingTheory.Dimension OAI.RingTheory.LocalAlgebra

open Function IsLocalRing
open _root_.Module (finrank)

variable {ι R K : Type*} [CommRing R] [Field K]

section General

variable [Finite ι] {x : ι → R}

variable {p : ℕ} [Fact p.Prime] [CharP R p]

theorem IsPBasis.finrank_absoluteDerivation (hx : IsPBasis p x) (f : R →+* K) :
    finrank K (AbsoluteDerivation f) = Nat.card ι :=
  AbsoluteDerivation.finrank_of_evals_bijective (hx.evals_bijective f)

theorem IsPBasis.partialParameters [IsLocalRing R] (hx : IsPBasis p x)
    {κ : Type*} (σ : κ → ι) (hσ : Injective σ)
    (hm : ∀ i, x (σ i) ∈ maximalIdeal R) :
    PartialParameters (fun i => x (σ i)) := by
  apply partialParameters_of_surjective_evals (f := residue R) hm
  intro v
  obtain ⟨D, hD⟩ := (hx.evals_bijective (residue R)).2 (extend σ v 0)
  exact ⟨D, funext fun i => (congrFun hD (σ i)).trans (hσ.extend_apply _ _ _)⟩

end General

section

variable (k : Type*) [Field k] [PerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]

include k p

/-! ## Dimensions -/

variable (p) in
theorem finrank_absoluteDerivation {F : Type*} [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (f : F →+* K) : (finrank K (AbsoluteDerivation f) : ℕ∞) = enatTrdeg k F := by
  have := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨_, _, hx⟩ := exists_isPBasis_of_finite_pRank (pRank_lt_top p k F).ne
  rw [← pRank_eq_enatTrdeg p k F, hx.pRank_eq, hx.finrank_absoluteDerivation f]

variable [Algebra k R] [Algebra.EssFiniteType k R]

section Dimension
variable (p) [IsLocalRing R] (f : R →+* K) [IsLocalHom f]

theorem finrank_absoluteDerivation_eq_embeddingDim_add_trdeg :
    (finrank K (AbsoluteDerivation f) : ℕ∞) = embeddingDim R + enatTrdeg k (ResidueField R) := by
  have := Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom k R (ResidueField R)) residue_surjective
  rw [finrank_absoluteDerivation_eq_embeddingDim_add k p f, Nat.cast_add,
    finrank_absoluteDerivation k p]

theorem enatTrdeg_le_finrank_absoluteDerivation :
    enatTrdeg k R ≤ finrank K (AbsoluteDerivation f) := by
  rw [finrank_absoluteDerivation_eq_embeddingDim_add_trdeg k p,
    ← maximalIdeal_height_add_enatTrdeg k R]
  have := Algebra.EssFiniteType.isNoetherianRing k R
  apply add_le_add_left
  rw [← WithBot.coe_le_coe, WithBot.coe_natCast, maximalIdeal_height_eq_ringKrullDim,
    embeddingDim, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact ringKrullDim_le_spanFinrank_maximalIdeal R

theorem regular_iff_finrank_absoluteDerivation_le :
    IsRegularLocalRing R ↔ (finrank K (AbsoluteDerivation f) : ℕ∞) ≤ enatTrdeg k R := by
  rw [finrank_absoluteDerivation_eq_embeddingDim_add_trdeg k p,
    ← maximalIdeal_height_add_enatTrdeg k R]
  have := Algebra.EssFiniteType.of_surjective
    (IsScalarTower.toAlgHom k R (ResidueField R)) residue_surjective
  rw [ENat.add_le_add_iff_right (enatTrdeg_lt_top k (ResidueField R)).ne]
  refine ⟨fun h => (maximalIdeal_height_eq_embeddingDim R).ge, fun h => ?_⟩
  have := Algebra.EssFiniteType.isNoetherianRing k R
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    ← maximalIdeal_height_eq_ringKrullDim, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact h

theorem finrank_absoluteDerivation_of_regular (h : IsRegularLocalRing R) :
    (finrank K (AbsoluteDerivation f) : ℕ∞) = enatTrdeg k R :=
  le_antisymm ((regular_iff_finrank_absoluteDerivation_le k p f).mp h)
    (enatTrdeg_le_finrank_absoluteDerivation k p f)

end Dimension

/-! ## p-basis criteria -/

variable (R p) in
theorem pRank_fractionRing [IsDomain R] : pRank p (FractionRing R) = enatTrdeg k R := by
  have := Algebra.EssFiniteType.comp k R (FractionRing R)
  rw [pRank_eq_enatTrdeg p k, enatTrdeg_fractionRing]

variable [Finite ι] {x : ι → R}

theorem IsPSpanning.enatTrdeg_le_card
    [Nontrivial R] (hx : IsPSpanning p x) :
    enatTrdeg k R ≤ (Nat.card ι : ℕ∞) := by
  obtain ⟨P, _, he⟩ := exists_prime_enatTrdeg_quotient_eq (enatTrdeg_lt_top k R)
  have := Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ k P)
    Ideal.Quotient.mk_surjective
  have := charP_of_injective_algebraMap (algebraMap k (FractionRing (R ⧸ P))).injective p
  rw [← he, ← pRank_fractionRing (R ⧸ P) k p]
  exact ((hx.map (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective).localization
    (nonZeroDivisors _) _).pRank_le_card

omit [Algebra.EssFiniteType k R] in
theorem IsPIndependent.card_le_enatTrdeg
    [Nontrivial R] (hx : IsPIndependent p x) :
    (Nat.card ι : ℕ∞) ≤ enatTrdeg k R := by
  rw [← ENat.card_eq_coe_natCard]
  exact Dimension.card_le_enatTrdeg (hx.algebraicIndependent k)

theorem IsPBasis.enatTrdeg_eq
    [Nontrivial R] (hx : IsPBasis p x) :
    enatTrdeg k R = (Nat.card ι : ℕ∞) :=
  le_antisymm (hx.spanning.enatTrdeg_le_card k) (hx.independent.card_le_enatTrdeg k)

/-- In a domain, a p-spanning family of small enough cardinality is a p-basis. -/
theorem isPBasis_of_isPSpanning [IsDomain R] (hx : IsPSpanning p x)
    (h : (Nat.card ι : ℕ∞) ≤ enatTrdeg k R) : IsPBasis p x := by
  have := charP_of_injective_algebraMap (algebraMap k (FractionRing R)).injective p
  rw [← pRank_fractionRing R k p] at h
  have hb := (hx.localization (nonZeroDivisors R) (FractionRing R)).isPBasis h
  exact ⟨hb.independent.of_map _ (IsFractionRing.injective R (FractionRing R)), hx⟩

variable [IsLocalRing R]

theorem regular_of_isPSpanning (hx : IsPSpanning p x)
    (h : (Nat.card ι : ℕ∞) ≤ enatTrdeg k R) : IsRegularLocalRing R := by
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  rw [regular_iff_finrank_absoluteDerivation_le k p (residue R)]
  apply le_trans _ h
  exact_mod_cast AbsoluteDerivation.finrank_le_of_evals_injective (hx.evals_injective (residue R))

/-- In a local ring, a p-spanning family of small enough cardinality is a p-basis. -/
theorem isPBasis_of_isPSpanning_local (hx : IsPSpanning p x)
    (h : (Nat.card ι : ℕ∞) ≤ enatTrdeg k R) : IsPBasis p x := by
  have := regular_of_isPSpanning k hx h
  have := regular_isDomain R
  exact isPBasis_of_isPSpanning k hx h

theorem isPSpanning_iff_injective_evals (f : R →+* K) [IsLocalHom f] :
    IsPSpanning p x ↔ Injective (AbsoluteDerivation.evals f x) := by
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  exact ⟨fun h => h.evals_injective f,
    isPSpanning_of_injective_evals (finite_frobenius_of_perfect k R p) f x⟩

theorem isPBasis_of_injective_evals (f : R →+* K) [IsLocalHom f]
    (hx : Injective (AbsoluteDerivation.evals f x))
    (h : (Nat.card ι : ℕ∞) ≤ enatTrdeg k R) : IsPBasis p x :=
  isPBasis_of_isPSpanning_local k ((isPSpanning_iff_injective_evals k f).mpr hx) h

section Smooth

variable [Algebra.FormallySmooth k R]

/-- In a regular local ring, a tuple is a p-basis iff it gives coordinates
on the space of derivations to the residue field (or a larger field). -/
theorem isPBasis_iff_bijective_evals (f : R →+* K) [IsLocalHom f] :
    IsPBasis p x ↔ Bijective (AbsoluteDerivation.evals f x) := by
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  refine ⟨fun h => h.evals_bijective f, fun h => isPBasis_of_injective_evals k f h.1 ?_⟩
  rw [← AbsoluteDerivation.finrank_of_evals_bijective h]
  exact (regular_iff_finrank_absoluteDerivation_le k p f).mp
    ((regular_iff_formallySmooth k R).mpr inferInstance)

/-! ## Finding p-bases -/

variable (p) in
omit [Finite ι] in
theorem exists_isPBasis_of_injective_evals {f : R →+* K} [IsLocalHom f]
    (hx : Injective (AbsoluteDerivation.evals f x)) :
    ∃ (n : ℕ) (g : Fin n → ι), IsPBasis p (fun i => x (g i)) := by
  have := AbsoluteDerivation.finite_of_essFiniteType f k p
  obtain ⟨t, ht⟩ := AbsoluteDerivation.exists_evals_subtype f x hx
  have := ((AbsoluteDerivation.evals_surjective_iff_linearIndependent _ _).mp ht.2).finite
  let e := (Finite.equivFin t).symm
  exact ⟨_, fun i => e i, ((isPBasis_iff_bijective_evals k f).mpr ht).reindex e⟩

/-- One can select a p-basis within any p-spanning family. -/
theorem exists_isPBasis_of_formallySmooth (hx : IsPSpanning p x) :
    ∃ (n : ℕ) (g : Fin n → ι), IsPBasis p (fun i => x (g i)) :=
  exists_isPBasis_of_injective_evals k p
    ((isPSpanning_iff_injective_evals k (residue R)).mp hx)

variable (R p) in
theorem exists_isPBasis_fin : ∃ (n : ℕ) (x : Fin n → R), IsPBasis p x :=
  exists_isPBasis_of_injective_evals k p (f := residue R) (x := id)
    (fun _ _ h => AbsoluteDerivation.ext (congrFun h))

variable (p) in
theorem extend_isPBasis_of_surjective_evals {κ : Type*}
    {f : R →+* K} [IsLocalHom f] {y : κ → R}
    (hx : Surjective (AbsoluteDerivation.evals f x))
    (hy : Injective (AbsoluteDerivation.evals f (Sum.elim x y))) :
    ∃ (n : ℕ) (g : Fin n → κ), IsPBasis p (Sum.elim x (fun i => y (g i))) := by
  have := AbsoluteDerivation.finite_of_essFiniteType f k p
  obtain ⟨s, hs⟩ := AbsoluteDerivation.extend_evals f x y hx hy
  have := ((AbsoluteDerivation.evals_surjective_iff_linearIndependent _ _).mp hs.2).finite
  have := Finite.of_injective (Sum.inr : s → ι ⊕ s) Sum.inr_injective
  let e := (Finite.equivFin s).symm
  refine ⟨_, fun i => e i, ?_⟩
  have he : Sum.elim x (fun i => y (e i)) =
      Sum.elim x (fun i : s => y i) ∘ Equiv.sumCongr (Equiv.refl ι) e := by
    funext i; cases i <;> rfl
  rw [he]
  exact ((isPBasis_iff_bijective_evals k f).mpr hs).reindex _

variable (p) in
theorem exists_isPBasis_of_partialParameters (hx : PartialParameters x) :
    ∃ (n : ℕ) (y : Fin n → R), IsPBasis p (Sum.elim x y) :=
  extend_isPBasis_of_surjective_evals k p (y := id)
    ((partialParameters_iff_surjective_evals k (residue R) hx.mem).mp hx)
    (fun _ _ h => AbsoluteDerivation.ext fun r => congrFun h (.inr r))

theorem exists_isPBasis_sub_of_partialParameters
    {κ : Type*} [Finite κ] {y : κ → R} (hx : PartialParameters x) (hy : IsPSpanning p y) :
    ∃ (n : ℕ) (g : Fin n → κ), IsPBasis p (Sum.elim x (fun i => y (g i))) :=
  extend_isPBasis_of_surjective_evals k p
    ((partialParameters_iff_surjective_evals k (residue R) hx.mem).mp hx)
    (fun _ _ h => ((isPSpanning_iff_injective_evals k (residue R)).mp hy)
      (funext fun i => congrFun h (.inr i)))

end Smooth
end
end OAI.RingTheory.Frobenius
