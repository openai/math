module

public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Transferring algebraic independence via exchange -/

public section

open Cardinal Algebra Set

namespace OAI.NumberTheory.Transcendence

universe u

/-- If `x` is algebraically independent but algebraic over `K(y)` and `y` has
the same (or smaller) finite cardinality, then `y` is algebraically independent. -/
theorem exchange_ai_of_le {K : Type*} [Field K] {L ι κ : Type u} [Field L] [Algebra K L]
    {x : ι → L} (hx : AlgebraicIndependent K x)
    [Finite κ] (h : #κ ≤ #ι) {y : κ → L}
    (hy : ∀ i, IsAlgebraic (IntermediateField.adjoin K (range y)) (x i)) :
    AlgebraicIndependent K y := open AlgebraicIndependent in by
  have h' : range x ⊆ (matroid K L).closure (range y) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.mp (hy i))
  obtain ⟨b,hb⟩ := (matroid K L).exists_isBasis (range y)
  choose j hj using fun a : b => hb.subset a.property
  have ij : Function.Injective j := fun a a' h => Subtype.ext (by rw [← hj, ← hj, h])
  have card : #κ ≤ #b := h.trans (by
    rw [hb.cardinalMk_eq_cRk, ← Matroid.cRk_closure,
      show #ι = #(range x) by simpa using (mk_range_eq_of_injective hx.injective).symm]
    exact (matroid_indep_iff.mpr hx.to_subtype_range).cardinalMk_le_cRk_of_subset h')
  have : Function.Surjective j := by
    obtain ⟨f⟩ := card
    exact Finite.surjective_of_injective (ij.comp f.injective) |>.of_comp
  choose u hu using this
  have hy' : y = Subtype.val ∘ u := funext fun i => (congrArg y (hu i)).symm.trans (hj _)
  rw [hy']
  exact (show AlgebraicIndependent K ((↑) : b → L) from hb.indep).comp _ (Function.LeftInverse.injective hu)

theorem exchange_ai {K : Type*} [Field K] {L ι : Type u} [Field L] [Algebra K L] [Finite ι]
    {x y : ι → L} (hx : AlgebraicIndependent K x)
    (hy : ∀ i, IsAlgebraic (IntermediateField.adjoin K (range y)) (x i)) :
    AlgebraicIndependent K y :=
  exchange_ai_of_le hx le_rfl hy

end OAI.NumberTheory.Transcendence
