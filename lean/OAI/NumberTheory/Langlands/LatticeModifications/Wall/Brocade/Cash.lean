module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Market

/-!
# Rational currency
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade

variable {R : Roster} {S : Shape R}

def HardCurrency (m : Brocade S) : Prop :=
  ∀ {A : Ordnance S} {c : m.Seal A.D} {n U X e}, m.Prices c n U X e → AG.RealCoeff.Rational e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade
