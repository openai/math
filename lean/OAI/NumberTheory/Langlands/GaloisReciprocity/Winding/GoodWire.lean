module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.BaseArtin
public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs

/-!
# Epoch wire with Artin motions up to sparse deletion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections

/-- Epoch wire for a label field with its arithmetic Frobenius motions
(allowed to omit some primes). -/
def GoodWire (B : Base) (K : GField) (Q : EpochWire B.R K.G) (w : ℝ) : Prop :=
  ∃ m : PrimeMotion B.P K.G, Q.Good m w ∧
    IsSparse {p | p ∈ m.retained ∧ m.h p = (B.artin K).h p}ᶜ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
