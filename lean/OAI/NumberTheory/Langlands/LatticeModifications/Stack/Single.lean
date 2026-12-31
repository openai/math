module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Station

/-!
# Single-regime hypothesis for an anchoring slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}

/-- The microscope parameter is the same on every chip;
some speed exponent below 1 in this slot-word. -/
structure Single (r : Station I l y) (A : Badges) : Prop where
  equal (i b c) : r.micro i b = r.micro i c
  mild : ∃ b ∈ A, (r.x b).expo < 1

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
