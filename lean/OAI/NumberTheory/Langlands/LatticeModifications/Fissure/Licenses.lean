module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Mercy

/-! # Fissure comparison interface -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter

variable {I : Type} {M : Machine I}
variable {p : Lamps M} (s : PIT.Station I) (w : Qty) (slots : Finset ℕ)

structure Payout (P Q : Plate p) : Prop where
  single : Single s w slots P Q
  mercy : Mercy s w slots P Q

structure Licenses : Prop where
  pay {I : Type} {M : Machine I} {p : Lamps M}
    {s : PIT.Station I} {w : Qty} {slots : Finset ℕ} {P Q : Plate p} :
    Stock s p slots → Sale s w slots P Q → Payout s w slots P Q

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
