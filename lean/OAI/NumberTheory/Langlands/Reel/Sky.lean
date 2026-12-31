module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-! Cofinite goodness on every Lie quotient. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

def Sky : Prop :=
  ∀ q : LieQuotient K, ∀ᶠ v : FinPlace ℚ in cofinite, goodPrime K v q.kernel

end OAI.NumberTheory.Langlands.Reel
