module

public import OAI.RingTheory.LogValuation.GradedPRank
public import OAI.RingTheory.LogValuation.FiniteGeneration
public import OAI.RingTheory.Frobenius.SeparatingBasis

/-!
# Orthogonal p-bases at Abhyankar valuations

For a function field over a perfect field, the Abhyankar condition
is equivalent to admitting an orthogonal p-basis:
an orthogonal p-basis gives a transcendence basis of symbols;
conversely, in the Abhyankar case the graded-fractions field has
full p-rank, yielding such a p-basis even in a given model.
-/

public section

open OAI.RingTheory.Dimension OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

variable {K Γ k : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] [Field k] [Algebra k K]
  {v : LogValuation K Γ} [v.Trivial k]
  (p : ℕ) [Fact p.Prime] [CharP k p]

section

variable [Algebra.EssFiniteType k K]

theorem IsAbhyankar.pRank_graded_eq (hv : v.IsAbhyankar k) :
    pRank p (FractionRing v.AssociatedGraded) = pRank p K := by
  have := hv.essFiniteType_fractionRing_graded
  rw [pRank_eq_add_enatTrdeg p k, pRank_eq_add_enatTrdeg p k K, enatTrdeg_fractionRing, hv.enatTrdeg_graded]

variable [PerfectRing k p]

variable {p} (k) in
theorem OrthogonalPMonomials.isAbhyankar {ι : Type*} [Finite ι] {x : ι → K}
    (h : v.OrthogonalPMonomials p x) (hx : IsPBasis p x) : v.IsAbhyankar k := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  exact v.isAbhyankar_of_isTranscendenceBasis (hx.isTranscendenceBasis k)
    (h.algebraicIndependent k hx.ne_zero)

theorem IsAbhyankar.exists_orthogonal_pBasis_of_essFiniteType (hv : v.IsAbhyankar k)
    (A : Subalgebra k K) [IsFractionRing A K] :
    ∃ x : Fin (enatTrdeg k K).toNat → K, IsPBasis p x ∧ v.OrthogonalPMonomials p x ∧ ∀ i, x i ∈ A := by
  have := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hn : ((enatTrdeg k K).toNat : ℕ∞) = pRank p K := by
    rw [ENat.natCast_toNat (enatTrdeg_lt_top k K).ne, pRank_eq_enatTrdeg p k]
  obtain ⟨x, hx, ho, hm⟩ := exists_independent_orthogonalPMonomials_mem A
    (hn.trans (hv.pRank_graded_eq p).symm).le
  refine ⟨x, hx.isPBasis (by rw [Nat.card_fin, hn]), ho, fun i => ?_⟩
  obtain ⟨z, hz⟩ := hm i
  exact hz ▸ z.property

end

/-- An Abhyankar valuation admits an orthogonal p-basis with entries in any
finitely generated model of the function field. -/
theorem IsAbhyankar.exists_orthogonal_pBasis [PerfectRing k p] (hv : v.IsAbhyankar k)
    (A : Subalgebra k K) [IsFractionRing A K] [Algebra.FiniteType k A] :
    ∃ x : Fin (enatTrdeg k K).toNat → K, IsPBasis p x ∧ v.OrthogonalPMonomials p x ∧ ∀ i, x i ∈ A := by
  have := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have := Algebra.EssFiniteType.comp k A K
  exact IsAbhyankar.exists_orthogonal_pBasis_of_essFiniteType p hv A

end OAI.RingTheory.LogValuation
