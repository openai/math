module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Mixed
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Silhouette.Rules

/-! # Collected trace laws -/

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

/-- Also covers mixed decks. -/
structure Landscape : Prop extends Silhouette W D r c where
  mixed (s : Siting W)
      [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
      [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
      {G₀ K} (th : s.P.Thin G₀ s.G) (cov : Cove s.g K s.P.t G₀ s.j)
      (z : Mixer s G₀) :
    Mixed D r c s K z

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
