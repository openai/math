module

public import OAI.RingTheory.LogValuation.RationalRank
public import OAI.RingTheory.LogValuation.GradedIndependence
public import OAI.RingTheory.Dimension.TranscendenceDegree

/-!
# Rational rank modulo a subgroup

Project the value group to the quotient of the ambient group by a subgroup
`H`. Its rank there is bounded by the transcendence degree of the associated
graded algebra over any ground ring of degree zero for the quotient grading.
When that algebra is algebraic, every value has a positive multiple in `H`.
-/

@[expose] public section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.LogValuation

attribute [local instance high] Submodule.Quotient.module

variable {A Γ : Type*} [CommRing A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : LogValuation A Γ) (H : Submodule ℤ Γ)

/-- Rational rank modulo a subgroup. -/
noncomputable def relativeRationalRank : ℕ∞ := enatRank ℤ (v.valueGroup.map H.mkQ)

lemma relativeRationalRank_add_enatRank (h : H ≤ v.valueGroup) :
    v.relativeRationalRank H + enatRank ℤ H = v.rationalRank :=
  Submodule.enatRank_map_mkQ_add_enatRank h

lemma relativeRationalRank_le : v.relativeRationalRank H ≤ v.rationalRank :=
  Submodule.enatRank_map_le v.valueGroup H.mkQ

lemma valueGroup_map_mkQ : v.valueGroup.map H.mkQ =
    Submodule.span ℤ (range (H.mkQ ∘ v.value)) := by
  rw [valueGroup, Submodule.map_span, range_comp]

variable (R : Type*) [CommRing R] [Nontrivial R] [Algebra R v.AssociatedGraded]
    [FaithfulSMul R v.AssociatedGraded]
  (G : Grading (Γ ⧸ H) v.AssociatedGraded) [G.DegreeZeroScalars R]
  (h : ∀ x, G.HasDegree (H.mkQ (v.value x)) (v.principalSymbol x))
include h

lemma relativeRationalRank_le_enatTrdeg_graded :
    v.relativeRationalRank H ≤ enatTrdeg R v.AssociatedGraded := by
  rw [relativeRationalRank, v.valueGroup_map_mkQ]
  obtain ⟨s, hs, hc⟩ := exists_linearIndependent_enatRank_span_range ℤ (H.mkQ ∘ v.value)
  refine hc.ge.trans ?_
  have hai : AlgebraicIndependent R (v.principalSymbol ∘ ((↑) : s → A)) := by
    refine G.algebraicIndependent R (fun i => h _) ?_ hs
    intro i hi
    apply hs.ne_zero i
    simp [value, v.principalSymbol_eq_zero.mp hi]
  exact card_le_enatTrdeg hai

lemma encard_mkQ_value_le :
    (range (H.mkQ ∘ v.value)).encard ≤ enatRank R v.AssociatedGraded := by
  let s := range (H.mkQ ∘ v.value)
  have he (d : s) : ∃ z, G.HasDegree d.val z ∧ z ≠ 0 := by
    obtain ⟨a, ha⟩ := d.property
    obtain ⟨b, hb⟩ := v.mem_range_value_iff.mp (mem_range_self a)
    rw [← ha, comp_apply, ← v.value_eq hb]
    exact ⟨_, h b, v.principalSymbol_eq_zero.not.mpr (by rw [hb]; exact WithBot.coe_ne_bot)⟩
  choose z hz hn using he
  exact LinearIndependent.card_le_enatRank (G.linearIndependent_of_injective R hz hn Subtype.val_injective)

lemma fg_valueGroup_of_enatRank_lt_top (hfin : enatRank R v.AssociatedGraded < ⊤)
    (hfg : H.FG) (hle : H ≤ v.valueGroup) :
    v.valueGroup.FG := by
  apply Submodule.fg_of_fg_map_of_fg_inf_ker H.mkQ
  · rw [v.valueGroup_map_mkQ]
    exact Submodule.fg_span (encard_lt_top_iff.mp ((v.encard_mkQ_value_le H R G h).trans_lt hfin))
  · rwa [Submodule.ker_mkQ, inf_eq_right.mpr hle]

variable [Algebra.IsAlgebraic R v.AssociatedGraded]
include R

omit [Nontrivial R] in
lemma exists_nsmul_value_mem (x : A) : ∃ n : ℕ, 0 < n ∧ n • v.value x ∈ H := by
  by_cases hx : v x = ⊥
  · exact ⟨1, by simp, by simp [value, hx]⟩
  obtain ⟨n, hn, e⟩ := G.exists_nsmul_eq_zero (h x) (v.principalSymbol_eq_zero.not.mpr hx)
    (Algebra.IsAlgebraic.isAlgebraic (R := R) _)
  rw [← map_nsmul] at e
  exact ⟨n, hn, (Submodule.Quotient.mk_eq_zero _).mp e⟩

omit [Nontrivial R] in
lemma rationalSpan_le_of_graded_isAlgebraic [Module ℚ Γ] :
    v.rationalSpan ≤ Submodule.span ℚ (H : Set Γ) := by
  rw [v.rationalSpan_le_iff]
  intro x
  rw [mem_span_rat_iff, Submodule.span_eq]
  exact v.exists_nsmul_value_mem H R G h x

end OAI.RingTheory.LogValuation
