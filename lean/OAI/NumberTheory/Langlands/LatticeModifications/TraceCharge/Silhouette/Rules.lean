module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteRegime
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Rules
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin

/-! # Thinner-palette trace laws at an era -/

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

/-- Laws including trace in thinner palettes via entry. -/
structure Silhouette : Prop extends Rules W D r c where
  straight (s : Siting W)
      [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
      [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E] :
    Straight c s
  regimeAt (s : Siting W)
      [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
      [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
      {G₀ K} (th : s.P.Thin G₀ s.G) (cov : Cove s.g K s.P.t G₀ s.j) :
    RegimeAt D r c s G₀ K

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
