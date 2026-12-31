module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Coinvariant law required for a coefficient prime different from the period prime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

variable (P : Spread)

/-- Away alternative for the second sheet. Its action projected to coinvariants
is given by the indicated projected Frobenius powers. -/
def Spread.AwayInput : Prop :=
  ∀ (j : ℕ) (i : AbsGal P.L),
    AbsGal.degree P.L i = Multiplicative.ofAdd (j : ZHat) →
      proj P.second.co * P.second.A (P.loc.galMap i) = P.second.power j

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
