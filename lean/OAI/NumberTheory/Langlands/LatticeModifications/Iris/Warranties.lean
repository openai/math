module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Outlook

/-!
# Warranties at all approved plots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {I : Type} {M : Machine I}

/-- Both visibilities under one station calendar, on every approved plot. -/
def Warranties (c : Census) (g : Sovereign) (d : Dealer S) (r : Cab M P) : Prop :=
  ∀ ⦃q : Plot P⦄, q.Approved c g → Warranty d r q.e

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
