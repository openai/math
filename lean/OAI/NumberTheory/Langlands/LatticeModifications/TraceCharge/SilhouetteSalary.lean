module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.TraceChargeSalary
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteStage

/-! # Charge pulled into a thinner chamber -/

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
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]

abbrev Visit.entry (z : Visit s) (G₀ : Face) (mode : Seal.Mode) :=
  z.foyer.years.next z.foyer.U mode G₀ z.m s.G z.m

/-- Wide salary at the thinner palette. -/
def Visit.salaryAt
    (z : Visit s) (G₀ : Face) (k : Caliber s.g c) (mode : Seal.Mode)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  z.salary k mode C α ∘ (z.entry G₀ mode).obj

/-- The unnormalized charge itself. Rank units at reference vol; absolute scalar
length, *not* per slit. -/
def Visit.invoiceAt
    (z : Visit s) (G₀ : Face) (k : Caliber s.g c) (mode : Seal.Mode) (vol : ℝ)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  (z.H / vol) • z.salaryAt G₀ k mode C α

variable (s)

/-- Rank salary at the thinner palette. -/
def rankSalaryAt (G₀ : Face) (k : Caliber s.g c) (mode : Seal.Mode)
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (b : U.Branch V) (w : J → ℝ) (i : s.P.SeatPad U)
    (C : Canvas (s.P.l.setting Unit)) (α : State s.g C) :=
  rankSalary s k mode b w i C α ∘
    ((s.P.seat.years I).next U mode G₀ i.data s.G i.data).obj

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
