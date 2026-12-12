module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffPi
public import OAI.NumberTheory.Transcendence.Eff.MoreTools
public import Mathlib.Data.Set.Card

/-! # Determining finite cardinality by real quantifiers -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

variable [ESABase]

/-- Compute the cardinality of a finite type with effective semialgebraic
equality and quantification. -/
theorem sa_card :
    Can (ECODE X, ALL [Finite X],
      saEq X ⟶ₑ saQuant X ⟶ₑ getE (Nat.card X)) := by
  eff_intro' X
  eff_search_eq fun n => ∃ f : Fin n → X, Function.Bijective f
  · intro n
    constructor
    · rintro ⟨f,h⟩
      simpa using Nat.card_congr (Equiv.ofBijective f h)
    · rintro rfl
      exact ⟨_,(Finite.equivFin X).symm.bijective⟩
  · eff
  · esa_eff [esa.decide]

/-- Count a finite set given an effective semialgebraic membership
predicate. -/
theorem sa_card_finset :
    Can (ECODE X, saEq X ⟶ₑ saQuant X ⟶ₑ
      ALL s : Finset X, esa (fun x => x ∈ s) ⟶ₑ getE s.card) := by
  eff_intro' X s
  eff_via Nat.card {x : X // x ∈ s}
  · eff [sa_card]
  · simp

end OAI.NumberTheory.Transcendence.Effective
