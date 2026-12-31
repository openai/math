module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rime
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

/-!
# Wage-cost qualification law at an era

Concrete surface (closures).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false
open DG
open scoped AG.Concrete LatticeModifications.Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  (W : Palace S)
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  [Db.Law]
  (c : Census)

/-- Wage-cost qualifications on any middle salary at any qualified
apparatus of the era. -/
structure Cirrus : Prop where
  rime (s : Siting W)
      [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
      [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E] :
    Rime c s

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
