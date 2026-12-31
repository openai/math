module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Serves
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrizePrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Festival

/-!
# Festival coverage for appointment slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall AG AG.Space
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I : Type} {U : UFrame I} (H : Station W U)

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]

variable (D : Daylight S) (r : Reservoir) (C : Worth.Patch S)

structure Premium : Prop extends H.Serves D r C where
  festival : H.salon.flare.Festival r
  basisX : H.p.CoversPanel H.F

structure Fares : Prop extends H.Premium D r C where
  basisY : H.p.CoversPanel H.G


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
