module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-!
# Neighbors

Supply finitely many neighbors witnessing that a color's polarization is interior
to the full cone of available colors, even after adding more colors. This implements
Paper 5 `face:neighbors` using one-sided *multiplicative* changes of lengths. Hence
equivariant for the shift action and convenient for families.

See `OAI.NumberTheory.Langlands.LatticeModifications.Bracket`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData

variable {Leg : Type} (c : ClockData Leg) {C : Type}

open Classical in
/-- Perturb one coordinate by relative amount δ. -/
def neighbor (t : c.Color) (δ : ℚ) (j : c.Jump) : c.Color :=
  fun k ↦ t k + if j = k then Real.log (1 + δ) else 0

/-- Shape contains neighbors. -/
def Bracket (f : C → c.Color) (s : Finset C) (t : c.Color) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ ∀ j, ∃ a ∈ s, f a = c.neighbor t δ j

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
