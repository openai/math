module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Balanced readings of uniform words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

variable {A B C D : Type} [Finite A] [Nonempty A]

open FinLaw Real

/-- Output is again uniform. -/
def Fair [Finite B] [Nonempty B] (f : A → B) : Prop :=
  (unif A).map f = unif B

/-- Reading distance bound. -/
def fuzz (w : ℝ) (f : A → B) (g : A → C) :=
  √(w * (unif A).condEntropy f g) + √(w * (unif A).condEntropy g f)

def volumeRate (w : ℝ) (B : Type) :=
  w * Real.log (Nat.card B)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
