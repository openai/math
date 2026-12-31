module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Printing
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Griddle

/-!
Two-fee implication for raw ground eras.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Custodian PIT Supply Pillar

variable {I : Type} {U : UFrame I} {M : Machine I} {p : Lamps M}
variable {h : Holders p} {b : Books h.gears} {X : Type*}

def Mist (D : Deck U) (F : Face) (z : Booklet h b X)
    (hit : (X → ℝ) → (X → ℝ) → Prop) : Prop :=
  ∀ f g, Iris.Fair f → Iris.Fair g → hit f g →
    ∀ᶠ i in U.f, ∀ α, payOK F (D.tray i) α →
      (z.wallet (D.epoch.inn i) α).gain f (f ⊔ g) = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
