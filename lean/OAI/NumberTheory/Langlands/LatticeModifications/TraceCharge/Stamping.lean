module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Denom
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

/-! # Denomination policy (concrete WT) -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space Emission
open scoped AG.Concrete LatticeModifications.Concrete
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  (W : Palace S)
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  (c : Census)

structure Stamping : Prop where
  denom (s : Siting W)
      [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
      [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E] :
    Denom c s

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
