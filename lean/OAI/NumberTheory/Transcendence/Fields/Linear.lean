module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation

/-! Linear combinations of algebraically independent numbers. -/

@[expose] public noncomputable section

namespace AlgebraicIndependent

open Set OAI.NumberTheory.Transcendence Fields

variable {F E : Type*} [Field F] [Field E] [CharZero E] [Algebra F E]
    {ι ι' : Type*} {x : ι → E} {y : ι' → E}

/-- Linearly independent linear combinations (also over smaller subfields)
preserve algebraic independence. -/
theorem of_linearIndependent {K : Type*} [Field K] [Algebra K E] [Algebra K F]
    [IsScalarTower K F E]
    (h : AlgebraicIndependent F x) (hli : LinearIndependent K y)
    (hmem : ∀ i, y i ∈ Submodule.span K (range x)) :
    AlgebraicIndependent F y := by
  rw [FieldDerivation.algebraicIndependent_iff_deriv]
  intro z
  obtain ⟨g,hg⟩ := exists_linearMap hli z
  obtain ⟨d,hd⟩ := exists_derivation h (g ∘ x)
  refine ⟨d,fun i => ?_⟩
  rw [← hg i]
  apply LinearMap.eqOn_span (f := d.toLinearMap.restrictScalars K) _ (hmem i)
  rintro _ ⟨j,rfl⟩
  exact hd j

end AlgebraicIndependent
