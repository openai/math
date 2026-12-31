module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Foil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Fans
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Pre-price requirement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull

open Spindle Entangle
open scoped Ac

variable {Λ : Type}
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]
variable {Y : D}

/-- Charts on all columns. -/
abbrev Charts (Y : D) :=
  (c : Col) → Chart (Sb (c.eval Y)) (Fin 2)

/-- Pre-price requirement on assembly: if all inputs have the weight
of the same number of copies in their sectors, then the assembly is
regular in the column chart and has degree zero. -/
def Budgeted {G : Ac.{0}} [Abel G] {X : Λ → G}
    (f : Assembly X Y) (b : Charts Y) : Prop :=
  ∀ (c : Col) (u : ∀ l, Sb (c.eval (X l))) (m : ℕ),
    (∀ l, Weight (X l) m (u l)) →
    (b c).reg (f c u) ∧ (b c).deg (f c u) = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull
