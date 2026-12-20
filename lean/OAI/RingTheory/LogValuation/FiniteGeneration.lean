module

public import OAI.RingTheory.Dimension.FiniteType
public import OAI.RingTheory.LogValuation.RelativeRank
public import OAI.RingTheory.Grading.Regrading
public import OAI.RingTheory.LogValuation.Abhyankar

/-!
# Finite generation at equality

For a valuation on a domain whose field of fractions is a finitely generated
extension of the ground field, equality in the transcendence-degree inequality
implies the same finite-generation property on the graded side.
Consequently, the value group is finitely generated as well.

Indeed, for a transcendence basis that is also one upon taking symbols,
the generic degree of the graded ring over the polynomial ring on these symbols
is bounded by the generic degree of the original ring over the polynomial ring
on these elements. This is another application of lifting linear independence,
now for the monomial families multiplied by other symbols.
-/

@[expose] public section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

variable {A Γ k ι : Type*} [CommRing A] [Field k] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation A Γ) [v.Trivial k] {x : ι → A}

lemma linearIndependent_adjoin_of_principalSymbol (hx : AlgebraicIndependent k (v.principalSymbol ∘ x))
    {κ : Type*} {y : κ → A}
    (hy : LinearIndependent (Algebra.adjoin k (range (v.principalSymbol ∘ x))) (v.principalSymbol ∘ y)) :
    LinearIndependent (Algebra.adjoin k (range x)) y := by
  rw [AlgebraicIndependent.linearIndependent_adjoin_iff (v.algebraicIndependent_of_principalSymbol hx)]
  apply v.linearIndependent_of_principalSymbol
  simpa only [comp_def, map_mul, map_monomialProduct] using
    (AlgebraicIndependent.linearIndependent_adjoin_iff hx _).mp hy

lemma enatRank_graded_adjoin_le (hx : AlgebraicIndependent k (v.principalSymbol ∘ x)) :
    enatRank (Algebra.adjoin k (range (v.principalSymbol ∘ x))) v.AssociatedGraded ≤
      enatRank (Algebra.adjoin k (range x)) A := by
  obtain ⟨s, hs, hc⟩ := exists_linearIndependent_enatRank_span_range
    (Algebra.adjoin k (range (v.principalSymbol ∘ x))) v.principalSymbol
  rw [v.span_range_principalSymbol, enatRank_top] at hc
  rw [← hc]
  have : Nontrivial A := ⟨0, 1, fun e => by simpa using congrArg v e⟩
  exact LinearIndependent.card_le_enatRank (v.linearIndependent_adjoin_of_principalSymbol hx hs)

lemma fg_valueGroup_of_adjoin [Finite ι]
    (h : enatRank (Algebra.adjoin k (range (v.principalSymbol ∘ x))) v.AssociatedGraded < ⊤) :
      v.valueGroup.FG := by
  let H := Submodule.span ℤ (range (v.value ∘ x))
  have hH : H ≤ v.valueGroup := Submodule.span_mono (range_comp_subset_range _ _)
  let G := v.grading.regrade H.mkQ.toAddMonoidHom
  have hdeg (a : A) : G.HasDegree (H.mkQ (v.value a)) (v.principalSymbol a) :=
    (v.hasDegree_principalSymbol a).regrade _
  have : G.DegreeZeroScalars (Algebra.adjoin k (range (v.principalSymbol ∘ x))) := by
    refine G.degreeZeroScalars_adjoin k ?_
    rintro _ ⟨i, rfl⟩
    have e : H.mkQ (v.value (x i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (mem_range_self i))
    rw [← e]
    exact hdeg _
  exact v.fg_valueGroup_of_enatRank_lt_top H _ G hdeg h (Submodule.fg_span (finite_range _)) hH

lemma fg_valueGroup_of_essFiniteType (h : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded)) :
    v.valueGroup.FG := by
  have hfin : enatTrdeg k v.AssociatedGraded < ⊤ := by
    rw [← enatTrdeg_fractionRing]
    exact enatTrdeg_lt_top _ _
  obtain ⟨_x, hx⟩ := v.enatTrdeg_graded_eq_natCast_iff.mp (ENat.natCast_toNat hfin.ne).symm
  exact v.fg_valueGroup_of_adjoin ((essFiniteType_fractionRing_iff_of_isTranscendenceBasis hx).mp h)

variable (k) in
lemma finite_rationalSpan [Algebra.EssFiniteType k A] [Module ℚ Γ] : Module.Finite ℚ v.rationalSpan :=
  v.rationalRank_lt_top_iff.mp (v.rationalRank_lt_top (enatTrdeg_lt_top k A))

namespace IsAbhyankar

variable {v} [IsDomain A] (hv : v.IsAbhyankar k)
include hv

lemma essFiniteType_fractionRing_graded_of_fractionRing (h : Algebra.EssFiniteType k (FractionRing A)) :
    Algebra.EssFiniteType k (FractionRing v.AssociatedGraded) := by
  have hfin : enatTrdeg k A < ⊤ := by
    rw [← enatTrdeg_fractionRing]
    exact enatTrdeg_lt_top _ _
  obtain ⟨_n, _x, hx, hy⟩ := hv.exists_basis hfin
  exact (essFiniteType_fractionRing_iff_of_isTranscendenceBasis hy).mpr
    ((v.enatRank_graded_adjoin_le hy.1).trans_lt
      ((essFiniteType_fractionRing_iff_of_isTranscendenceBasis hx).mp h))

variable [Algebra.EssFiniteType k A]

lemma essFiniteType_fractionRing_graded : Algebra.EssFiniteType k (FractionRing v.AssociatedGraded) :=
  have := Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
  hv.essFiniteType_fractionRing_graded_of_fractionRing (.comp k A _)

lemma fg_valueGroup : v.valueGroup.FG :=
  v.fg_valueGroup_of_essFiniteType hv.essFiniteType_fractionRing_graded

end IsAbhyankar

end OAI.RingTheory.LogValuation
