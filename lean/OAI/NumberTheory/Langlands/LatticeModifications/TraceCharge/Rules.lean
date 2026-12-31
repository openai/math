module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeRegime
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

/-! # Trace laws at an era -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false


open scoped AG.Concrete LatticeModifications.Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  (W : Palace S)
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)

/-- Laws giving the center trace formula (and supplementary rank
comparison used for calibration) at every deployed request/staging,
palette, hardware shift, angle, width, slit and rank unit. Concrete
geometry (including the WT program). -/
structure Rules : Prop where
  deployment : Deployment W c
  action (s : Siting W) : MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E
  proper (s : Siting W) : MarkProper s.roster.p s.roster.k s.roster.n s.roster.E
  regime (s : Siting W)
      [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
      [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E] :
    Regime D r c s

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

