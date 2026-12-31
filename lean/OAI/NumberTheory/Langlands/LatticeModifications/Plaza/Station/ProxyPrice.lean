module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrixPrice

/-!
# Reading a slim marker through a proxy pad
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space Emission _root_.CategoryTheory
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

/-- Price on the station's own marker hall, from the charge read
on palette `F'` using suitable proxy pad `j`. The object movement
is also called `rankProxy`. -/
def prixProxy (F' : Face) (j : H.p.SeatPad U)
    (mode : Seal.Mode) (X : H.Pulse) (b : U.Branch V) (w : J → ℝ)
    (d : Diadem H.g) (κ : Crown d) :=
  let y := H.P.seat.years I
  let walk := (bareDepot W.bg.N.op mode).walk y (H.p.patch I) H.F H.P.face H.i j
  fun Z => reward H.pulp H.salon (beta H.g) F' H.θ.pair.y κ mode b w j X.v
    ((walk ≫ y.next U mode H.F j.data F' j.data).h.obj Z)


end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
