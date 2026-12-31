module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.WideLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.ZephyrMark

/-! # Regime: center trace formula and rank counterpart -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)
  (s : Siting W)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

/-- Rank law at a given state and deployment. -/
structure RankLaw (k : Caliber s.g c) (mode : Seal.Mode)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (w : J → ℝ) (i : s.P.SeatPad U)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) : Prop where
  takes :
    IsCharge (C := ((s.P.seat.years I).venue U mode s.G i.data).C.triCat)
      (rankSalary s k mode b w i C α)
  gap {Q : (s.g.shape s.g.base).Center} (t : Locker.Request Q) (p : t.Package)
    (Y : Set (Root s.g)) (stock : Stock r s t p Y)
    {v o} (pay : s.P.Punch D r (t.salon p Y).pantry s.K s.G s.j v o)
    {x : ((s.P.seat.years I).scene U s.G i.data).seed.Obj} (hx : Oriel.Ordinary x)
    {y} (hy : 0 ≤ y) :
    Oriel.gap (s.P.seat.years I) U (s.P.seat.dials I) (fun _ => S.clock.totalDim)
      mode s.G i.data x (XP.brow (s.P.seat.lights o I) i.data y)
      (rankSalary s k mode b w i C α) =
      priceCode (mid S) y / s.P.vol * note t v C α

/-- Center trace and auxiliary rank law at a unary palette. -/
structure Regime : Prop extends Opera D r s where
  width (z : Visit s) (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    WidthLaw D r c s z k mode C α
  rank (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
      {I J : Type} {U : UFrame I} {V : UFrame J}
      {b : U.Branch V} {w : J → ℝ} {i : s.P.SeatPad U}
      (far : b.Far w) (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i)
      (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :
    RankLaw D r c s k mode b w i C α

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

