module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reward
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief

/-!
# Royal prices at rank
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

/-- Caliber for X. -/
abbrev Top (c : Census) (d : Diadem H.g) (κ : Crown d) : Prop :=
  H.p.Brief (beta H.g) H.F H.θ.pair.y κ c

variable [HaveLocale] [W.Installed] [Payroll W]

/-- Same as `H.p`, transparent to instance search for `H.P.l`. -/
abbrev pulp : Pulp W :=
  { H.P with y := _, t := H.t }

abbrev R := H.P.l.roster Unit

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R]

variable {J : Type} {V : UFrame J}

/-- Fiscal reward for X. -/
def price (mode : Seal.Mode) (X : H.Pulse) (b : U.Branch V) (w : J → ℝ)
    (d : Diadem H.g) (κ : Crown d) :=
  reward H.pulp H.salon (beta H.g) H.F H.θ.pair.y κ mode b w H.i X.v

/-- Fiscal reward for Y. -/
def priceY (mode : Seal.Mode) (Y : H.Pulse) (b : U.Branch V) (w : J → ℝ)
    (d : Diadem H.g) (κ : Crown d) :=
  reward H.pulp H.salon (beta H.g) H.G H.θ.pair.x κ mode b w H.i Y.v

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
