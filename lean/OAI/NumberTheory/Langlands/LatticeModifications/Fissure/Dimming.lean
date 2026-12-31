module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Blur

/-! # Dimming the joint claim by blurring the passive slots -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter

class Dimming : Prop where
  pay {I : Type} {M : Machine I} {s : PIT.Station I} {p : Lamps M} {w : Qty} {slots : Finset ℕ}
      {P Q : Plate p} {a : Batch M.N} :
    Stock s p slots → Sale s w slots P Q → Swarm s w a →
    (∀ᶠ i in s.U.f, (a.use i).Regular) →
      (M.unblur slots a).Sends s Q P ∧ (M.unblur slots a).Fills s Q P

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
