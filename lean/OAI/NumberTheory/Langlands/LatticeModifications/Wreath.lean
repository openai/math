module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sheet
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade
public import OAI.NumberTheory.Langlands.Twine

/-!
# Button predicates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac
variable {N : Ac.{0}} [Tensor N]

open Supply PIT

abbrev Graded.Mover (r : Graded N Grade) (A : Tokens) :=
  Spigot (r.v (deg A))

/-- Predicate on chip multipliers. -/
abbrev ButtonPass (r : Graded N Grade) := (A : Tokens) → r.Mover A → Prop

variable {r : Graded N Grade}

/-- Compound. -/
abbrev ButtonPass.Wreath (p : ButtonPass r) : ℕ → (A : Tokens) → r.Mover A → Prop :=
  r.book.Twisted p

end OAI.NumberTheory.Langlands.LatticeModifications
