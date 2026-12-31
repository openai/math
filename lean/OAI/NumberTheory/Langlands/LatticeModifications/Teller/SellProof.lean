module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Sell
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BerthProof

/-!
# Equipped passbooks from a full bond
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller


open Lab PIT Wall

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

theorem sellLaw [CanvasLaw] [CastLaw] [DepositLaw] [ReliefAPI]
    [Test.PushLaw] [Test.SlabLaw] [SquareAPI] [CureAPI] [Price.InitialAPI] :
    SellLaw := by
  constructor
  intro _ I K _ T R S x U F m p P D b j h
  have s := h.served
  erw [Deposit.passbook, D.berth.passbook_eq _ _ s.on_.fea]
  exact (Counter.FullBond.covenant s.paid s.on_.polished.rich).equipped
    s.on_.fea (Heart.master _).metal.complete

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
