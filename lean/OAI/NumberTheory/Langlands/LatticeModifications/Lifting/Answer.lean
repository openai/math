module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Fabric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProvisionAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.GridAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Fleet

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open ArithmeticIntersections

open scoped Ac

theorem slot_answer [Arith.ProvisionAPI] (grid : Walk.PointerGrid)
    (energy : Walk.PointerBound.{0}) : SlotProblem := by
  intro R _ r ι _
  exact Cart.tollways (Arith.Rich.hasSeed R) grid energy r ι

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
