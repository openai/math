module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Board

/-!
# Parameter for existence of DD incidence data
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

/-- Predicate saying the requests of this pair of boards are permitted,
at small parameter n (large parameter 2^n). This interfaces the incidence
step with the geometric argument.

The actual predicate used in the closure is `PanelPermit` (defined separately);
keeping the parameter lets downstream deductions avoid importing
theories of abelian categories, pages, etc. -/
abbrev Permit := (n : ℕ) → {s b : Board} → Link s b → Prop

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
