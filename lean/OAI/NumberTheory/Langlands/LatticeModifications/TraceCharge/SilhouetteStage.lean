module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeStage

/-! # Payment in a thinner chamber

Same qualification at the ambient unary palette (`Siting`);
coupon clearance only required at the thinner palette, not both.
The two Cove certificates may use different `K`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission KH
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

abbrev Visit.foyerAt {s : Siting W} (z : Visit s) (G₀ : Face) : Union.Foyer s.P Rush.Index :=
  { z.foyer with G := G₀ }

variable (D : Daylight S) (r : Reservoir)
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  (G₀ : Face) (K : Set S.clock.Color)
  {Q : (s.g.shape s.g.base).Center}

/-- Payment requirement at this palette. -/
def paidAt (t : Locker.Request Q) (v : S.FanMap) (o : Ribbon s.P.out S) : Prop :=
  ∃ p Y, Stock r s t p Y ∧
    (t.salon p Y).pantry.Clear D r K s.P.t G₀ s.j v o

/-- Paid step family. Each request prescribes incidence for one cell. -/
structure PaidAt {ι : Type} (t : ι → Locker.Request Q) (v : ι → S.FanMap)
    (o : ι → Ribbon s.P.out S) : Prop where
  paid i : paidAt D r s G₀ K (t i) (v i) (o i)
  disjoint : Pairwise fun i j => Disjoint ((v i).coin s.P.l) ((v j).coin s.P.l)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
