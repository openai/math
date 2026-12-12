module

public import OAI.NumberTheory.Transcendence.Fields.Core

/-! Optional extra coordinate for algebraic independence. -/

@[expose] public noncomputable section

namespace IntermediateField

open Set

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {K : IntermediateField F E}
    {ι : Type*} {x : ι → E} {a : E}

theorem ai_option_iff :
    AlgebraicIndependent F (fun i : Option ι => i.elim a x) ↔
    AlgebraicIndependent F x ∧ Transcendental (adjoin F (range x)) a := by
  rw [AlgebraicIndependent.option_iff, transcendental_adjoin_iff]

theorem ai_option_iff' :
    AlgebraicIndependent K (fun i : Option ι => i.elim a x) ↔
    AlgebraicIndependent K x ∧ Transcendental (K.adjoinSet (range x)) a :=
  ai_option_iff

theorem ai_option {x : Option ι → E} :
    AlgebraicIndependent F x ↔ AlgebraicIndependent F (x ∘ some) ∧
    Transcendental (adjoin F (range (x ∘ some))) (x none) := by
  rw [← ai_option_iff, show (fun i : Option ι => i.elim (x none) (x ∘ some)) = x
    from funext (by rintro (_ | _) <;> rfl)]

theorem ai_option' {x : Option ι → E} :
    AlgebraicIndependent K x ↔ AlgebraicIndependent K (x ∘ some) ∧
    Transcendental (K.adjoinSet (range (x ∘ some))) (x none) :=
  ai_option

end IntermediateField
