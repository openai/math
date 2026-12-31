module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable

/-!
# Costume over a range of widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission

variable {L : Ac.{0}} [Tensor L] {E : Costumer L} {S : Script}
variable {X : Type}

/-- A variable reel of a costume. -/
abbrev Costume.track (c : Costume E S) (x₀ : X) (view : X → c.View) :
    Variable L S X where
  ref := c.year (view x₀)
  lamp x := c.lamp (view x)
  buttons := c.mint

end OAI.NumberTheory.Langlands.LatticeModifications
