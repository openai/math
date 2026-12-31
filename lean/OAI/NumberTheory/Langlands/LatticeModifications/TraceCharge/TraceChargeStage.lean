module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Armoire
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Brace

/-! # Payment site qualification

A step family with a common mosaic prescription. Coupons are
paid separately via `Clear`; the theorem will aggregate them
into one W. `Paid` spells out payment conditions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission KH
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

/-- Canvas roster at the chosen unary slot. -/
abbrev Siting.roster (s : Siting W) := s.P.l.roster Unit

abbrev Visit.foyer {s : Siting W} (z : Visit s) : Union.Foyer s.P Rush.Index :=
  ⟨z.wa, Rush.frame, z.deck, s.G, z.m, z.H⟩

variable (D : Daylight S) (r : Reservoir)
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  {Q : (s.g.shape s.g.base).Center}

/-- Bona fide request, geometry and budget for one prescription. -/
structure Stock (t : Locker.Request Q) (p : t.Package) (Y : Set (Root s.g)) : Prop where
  valid : t.Valid
  salon : (t.salon p Y).Stock r
  fest : (t.salon p Y).flare.Festival r

/-- A paid plaque at this slot with witnessed budget. -/
def paid (t : Locker.Request Q) (v : S.FanMap) (o : Ribbon s.P.out S) : Prop :=
  ∃ p Y, Stock r s t p Y ∧
    (t.salon p Y).pantry.Clear D r s.K s.P.t s.G s.j v o

/-- Paid step family. Each request prescribes incidence for one cell. -/
structure Paid {ι : Type} (t : ι → Locker.Request Q) (v : ι → S.FanMap)
    (o : ι → Ribbon s.P.out S) : Prop where
  paid i : paid D r s (t i) (v i) (o i)
  disjoint : Pairwise fun i j => Disjoint ((v i).coin s.P.l) ((v j).coin s.P.l)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

