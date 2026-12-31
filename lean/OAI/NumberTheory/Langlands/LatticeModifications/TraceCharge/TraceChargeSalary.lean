module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeStage
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.State
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Wage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FullToneAPI

/-! # Trace charge inputs -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  {c : Census}
  {s : Siting W}
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

/-- Wide salary at width H, paid *per* H in the aperture hardware.
Incorporates every auxiliary exponent. Base rank units. -/
def Visit.salary
    (z : Visit s) (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  ∑ e ∈ Finset.Iic (plan s.g).dim,
    (s.P.widthWage (beta s.g) s.G s.j k.k mode z.wide z.deck z.m).wide
      () (mid S) e C (α e)

/-- The unnormalized charge itself. Rank units at reference vol; absolute scalar
length, *not* per slit. -/
def Visit.invoice
    (z : Visit s) (k : Caliber s.g c) (mode : Seal.Mode) (vol : ℝ)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  (z.H / vol) • z.salary k mode C α

variable (s)

/-- Rank salary, paid using reference volume `P.vol`. -/
def rankSalary (k : Caliber s.g c) (mode : Seal.Mode)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (w : J → ℝ) (i : s.P.SeatPad U)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  ∑ e ∈ Finset.Iic (plan s.g).dim,
    (s.P.rankWage (beta s.g) s.G s.j k.k mode b w i).wide
      () (mid S) e C (α e)

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

