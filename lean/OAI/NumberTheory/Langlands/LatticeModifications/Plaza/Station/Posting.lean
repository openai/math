module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.PrixPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Bias

/-!
# Width wage via rich entry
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

variable (F' : Face) {d : Diadem H.g} (κ : Crown d) (X : H.Pulse) (mode : Seal.Mode)

/-- Width wage on terminal pad, richer palette. See
`Receipt` for accreditation through the same palette. -/
def posting : H.p.Posting H.p.pol F' mode :=
  fun t Z => ((H.pulp.till (beta H.g) F' H.θ.pair.y κ mode).localWidth t).price
    H.salon.flare.base.i H.salon.flare.m H.salon.flare.made Z (fanChip X.v H.P.l)

/-- Same wage after width entry. -/
def slimPosting : H.p.Posting H.p.pol H.F mode :=
  fun t => H.posting F' κ X mode t ∘
    (H.p.widthEntry H.p.pol mode H.F F' t (H.p.terminal H.p.pol).data).obj

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
