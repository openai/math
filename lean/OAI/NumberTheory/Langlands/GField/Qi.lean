module

public import OAI.NumberTheory.Langlands.GField
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The located field ℚ(i)

`GField.qi`. Used in particular for Paper 2 O10.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
namespace GField
open Polynomial IntermediateField
attribute [local instance high] IntermediateField.algebra'
lemma exists_qi :
    ∃ F : GField, F.d = 2 ∧
      ∀ E : LField, F.toLField ≤ E ↔ ∃ x : E, x^2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgClosure ℚ) (n := 2) (by decide)
  let P : ℚ[X] := X^2 - C (-1)
  have hP : P.Monic := monic_X_pow_sub_C _ (by decide)
  have dP : P.natDegree = 2 := natDegree_X_pow_sub_C
  have irr : Irreducible P := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [dP]; decide) ?_
    intro x
    simp only [IsRoot, P, eval_sub, eval_pow, eval_X, eval_C]
    linarith [sq_nonneg x]
  have eq : aeval i P = 0 := by
    simp only [P, map_sub, map_pow, aeval_X, hi, map_neg, map_one, sub_self]
  have pq := minpoly.eq_of_irreducible irr eq
  rw [hP.leadingCoeff, inv_one, map_one, mul_one] at pq
  have ii : IsIntegral ℚ i := ⟨P,hP,eq⟩
  let K : LField := ⟨ℚ⟮i⟯, adjoin.finiteDimensional ii⟩
  have d : K.d = 2 := K.isoSubfieldAlg.toLinearEquiv.finrank_eq.trans
    ((adjoin.finrank ii).trans (pq ▸ dP))
  have : Algebra.IsQuadraticExtension ℚ K := ⟨d⟩
  refine ⟨⟨K, Algebra.IsQuadraticExtension.isGalois ℚ K⟩,d,fun E => ?_⟩
  rw [← LField.subfield_le]
  change ℚ⟮i⟯ ≤ E.subfield ↔ _
  rw [adjoin_simple_le_iff, LField.mem_subfield]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, E.emb.injective (by rw [map_pow, hx, hi, map_neg, map_one])⟩
  · rintro ⟨x, hx⟩
    have e : i^2 = (E.emb x)^2 := by rw [hi, ← map_pow, hx, map_neg, map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
    · exact ⟨x,h.symm⟩
    · exact ⟨-x,(map_neg _ _).trans h.symm⟩

/-- The Gaussian rational field in the fixed algebraic closure. -/
@[no_expose] def qi : GField := exists_qi.choose

lemma d_qi : qi.d = 2 := exists_qi.choose_spec.1

lemma qi_le_iff (E : LField) : qi.toLField ≤ E ↔ ∃ x : E, x^2 = -1 :=
  exists_qi.choose_spec.2 E

lemma exists_i : ∃ x : qi, x^2 = -1 := (qi_le_iff _).mp le_rfl

end GField
end OAI.NumberTheory.Langlands
