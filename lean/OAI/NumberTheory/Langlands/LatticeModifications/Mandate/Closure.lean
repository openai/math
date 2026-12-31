module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.CallKit.Call
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Commission
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.UClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.CloseAura
import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.WizardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.DispatchClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.OrchestraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CloseDrive
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.VettingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.TreasuryClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.AppointsClosure

/-!
# Closure of the canon call kit

Via kit closures for the economic solvers and the unary and
appointment infrastructure. Depends on those closures.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

attribute [local instance]
  Wall.Bunker.estateAPI
  unaryLaw
  Clerk.auraKit
  Lighthouse.wizard
  Lighthouse.dispatchKit
  Iris.orchestra
  Peak.driveLaw
  Ministry.treasuryKit
  Ministry.appointsKit

public theorem callKit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] :
    CallKit := by
  constructor
  intros
  rename_i hc rg vg hr svc bay pk folio
  let := pk.member.scalar
  exact commission (Dispatch.spicy _) hc rg vg
    (Ministry.vetting hr pk.member.has) svc bay pk folio

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
