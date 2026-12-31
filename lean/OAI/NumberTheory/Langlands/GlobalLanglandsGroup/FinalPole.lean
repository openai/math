module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.InverseStatement
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PoleClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure.Ramanujan

/-!
`inv:pole` standalone.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Inverse

variable {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]

theorem poleCriterion : PoleCriterion F n := by
  have hr : Ramanujan F n := fun m _ _ => Closure.ramanujan F m le_top
  exact boundedPole F n hr

theorem poleCriterion_direct {S} {π : AutoFamily F n} (h : Test S π) (B : ℕ) :
    ∃ m ≤ n, ∃ (_ : NeZero m) (τ : UCusp F m), ∀ E M,
      ¬ EntireModification S B (π.pair τ.loc) E M := by
  exact poleCriterion.direct h B

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
