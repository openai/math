module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrizePrice

/-!
# Slim marker reading from a rich palette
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

variable [HaveLocale] [W.Installed] [Payroll W]

variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R]

variable {J : Type} {V : UFrame J}

/-- Price on the station's own marker hall, via the charge read on a
palette `F'` also in the pad. This only mentions the bare entry (also
called `rankEntry`). -/
def prix (F' : Face) (mode : Seal.Mode) (X : H.Pulse) (b : U.Branch V) (w : J → ℝ)
    (d : Diadem H.g) (κ : Crown d) :=
  fun Z => reward H.pulp H.salon (beta H.g) F' H.θ.pair.y κ mode b w H.i X.v
    (((H.P.seat.years I).next U mode H.F H.recd F' H.recd).h.obj Z)


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
