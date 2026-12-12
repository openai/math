module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
public import Mathlib.FieldTheory.Relrank
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Small equations in elementary form

Helpers for low-bit-size polynomials and root bounds, in particular
the resulting field degree bound for the sheets. Use
`OAI.NumberTheory.Transcendence.Arith.Elim` Option calculus throughout.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open Arith.Elim MvPolynomial IntermediateField

variable {ι : Type}

lemma atTuple_ne {A : ι → ℂ} (ai : AlgebraicIndependent ℚ A)
    {P : MvPolynomial (Option ι) ℤ} (hp : P ≠ 0) : atTuple A P ≠ 0 := by
  have hai : AlgebraicIndependent ℤ A := ai.restrictScalars (Int.cast_injective (α := ℚ))
  rw [atTuple_eq_map]
  have np : optionEquivLeft ℤ ι P ≠ 0 := by simpa using hp
  rw [Ne, ← Polynomial.map_zero ((aeval (R := ℤ) A).toRingHom)]
  exact fun e => np (Polynomial.map_injective _ hai e)

variable {m H : ℕ} {A : Fin m → ℂ} {z : ℂ}

lemma SizedRoot.rank (hz : SizedRoot A H z) (ai : AlgebraicIndependent ℚ A)
    (K : IntermediateField ℚ ℂ) (le : adjoin ℚ (Set.range A) ≤ K) :
    Module.rank K K⟮z⟯ ≤ H := by
  obtain ⟨P,d,_,n,e⟩ := hz
  let a : Fin m → K := fun i => ⟨A i, le (subset_adjoin _ _ ⟨i,rfl⟩)⟩
  have ep : (atTuple a P).map (algebraMap K ℂ) = atTuple A P := by
    ext j
    rw [Polynomial.coeff_map, coeff_atTuple, coeff_atTuple]
    exact (aeval_algebraMap_apply _ _ _).symm
  have np : atTuple a P ≠ 0 := fun hn => atTuple_ne ai n (by rw [← ep, hn, Polynomial.map_zero])
  have ev : Polynomial.aeval z (atTuple a P) = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ep, eval_atTuple]
  have hi : IsIntegral K z := isAlgebraic_iff_isIntegral.mp ⟨_,np,ev⟩
  have := adjoin.finiteDimensional hi
  rw [← Module.finrank_eq_rank, adjoin.finrank hi]
  exact Nat.cast_le.mpr ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ev) np).trans
    ((natDegree_atTuple ..).trans d))

private lemma insert_field {k L : Type} [Field k] [Field L] [Algebra k L] (S : Set L)
    (z : L) (sub : adjoin k S ≤ adjoin k (insert z S)) :
    extendScalars sub = (adjoin k S)⟮z⟯ := by
  apply restrictScalars_injective k
  rw [extendScalars_restrictScalars, restrictScalars_adjoin, adjoin_union, adjoin_self]
  rw [show insert z S = S ∪ {z} by ext; simp, adjoin_union]

lemma SizedRoot.relranks {S : Set ℂ} (hz : SizedRoot A H z)
    (ai : AlgebraicIndependent ℚ A) (ss : Set.range A ⊆ S) :
    (adjoin ℚ S).relrank (adjoin ℚ (insert z S)) ≤ H := by
  let K := adjoin ℚ S
  have sub : K ≤ adjoin ℚ (insert z S) := adjoin.mono _ _ _ (Set.subset_insert ..)
  have r := insert_field S z sub
  rw [relrank_eq_rank_of_le sub, r]
  exact hz.rank ai K (adjoin.mono _ _ _ ss)

theorem root_relrank [Fintype ι] (Z : ι → ℂ) (h : ∀ i, SizedRoot A H (Z i))
    (ai : AlgebraicIndependent ℚ A) :
    (adjoin ℚ (Set.range A)).relrank (adjoin ℚ (Set.range A ∪ Set.range Z))
      ≤ (H : Cardinal) ^ Fintype.card ι := by
  classical
  rw [← Finset.card_univ, ← Set.image_univ (f := Z), ← Finset.coe_univ]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.coe_insert, Set.image_insert_eq, Set.union_insert]
    rw [← relrank_mul_relrank (adjoin.mono ℚ _ _ Set.subset_union_left)
      (adjoin.mono ℚ _ _ (Set.subset_insert ..)), pow_succ]
    exact mul_le_mul' ih ((h i).relranks ai Set.subset_union_left)

lemma SizedRoot.mono (hz : SizedRoot A H z) {G : ℕ} (le : H ≤ G) : SizedRoot A G z := by
  obtain ⟨P,d,c,n,e⟩ := hz
  exact ⟨P,d.trans le, fun j => (c j).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr le)), n,e⟩

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap
