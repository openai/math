module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Billing
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FirmProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.AG.ChartedClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall
open scoped AG.Concrete LatticeModifications.Concrete

attribute [local instance]
  Ground.meadowQPTheorem
  landAPI

public theorem billingAPI (R : Roster) : BillingAPI R := by
  constructor
  intro S O _ D r σ _ Y s d H _ hy hp still hd h
  exact Bill.supply (hy.firm hd) hp still h r

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
