module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rules
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Civil
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.CivilIssue
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.IssueClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Standing
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief.Primed

/-! # Civic standing at a site -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

open scoped AG.Concrete LatticeModifications.Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  {c : Census}
  (s : Siting W)
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

attribute [local instance] J.allValid

theorem civic (k : Caliber s.g c) :
    Civil k.d.A (s.P.gauge (beta s.g) s.G) := by
  exact civil (s.brief k).ready ((s.brief k).valid s.panel)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
