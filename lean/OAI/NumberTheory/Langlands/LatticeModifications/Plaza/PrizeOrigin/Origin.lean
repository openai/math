module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Origin

/-!
# Authenticating the normal portion of the Creator charge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open _root_.Filter

open ArithmeticIntersections Arith Supply Solo Wall Filigree AG AG.Space
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale]
  (W : Palace S) [W.Installed] [Payroll W]
  (r : Reservoir) (c : Census) (D : Daylight S)

/-- With any chosen directional lift: transaction formula at every bare
object through the declared normal reading. -/
structure PrizeOrigin : Prop where
  origin {I : Type} {U : UFrame I} {H : Station W U}
    {C X d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k] :
    H.Premium D r C → H.Clear D r true X → H.Top c d κ → b.Far w →
    ∀ mode v {u}, (H.p.gauge (beta H.g) H.F).Lifts u →
    BP.Origin mode ((H.P.seat.lights X.o I).gadget U H.F H.a H.recd mode)
      H.salon.flare.maker u v (v • H.price mode X b w d κ)
  originY {I : Type} {U : UFrame I} {H : Station W U}
    {C Y d κ} {J : Type} {V : UFrame J} {b : U.Branch V} {w : J → ℝ}
    [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
    [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
    [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k] :
    H.Fares D r C → H.Clear D r false Y → H.Top c d κ → b.Far w →
    ∀ mode v {u}, (H.p.gauge (beta H.g) H.G).Lifts u →
    BP.Origin mode ((H.P.seat.lights Y.o I).gadget U H.G H.a H.recd mode)
      H.salon.flare.maker u v (v • H.priceY mode Y b w d κ)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
