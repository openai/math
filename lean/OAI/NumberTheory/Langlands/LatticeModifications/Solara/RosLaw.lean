module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.AtWidth.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Pairing

/-!
# Pair against the trace

At a purchase satisfying `TracePair.Valid`, `AtStation` says
we can take settings, that we get the slot credentials `AtWidth`,
and that we get pricing and computation by Exchange
for state salaries (see `Paired`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall AG AG.Space TraceCharge
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}
variable [HaveLocale] [W.Installed] [Payroll W] [DG.Db.Law]
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]

/-- Supports every choice of settings — even different ones for each side.
No HC hypothesis until Y-lit billing. -/
structure Paired {ι : Type} [Fintype ι] (a : TracePair H ι)
    (D : Daylight S) (r : Reservoir) (c : Census) (mode : Seal.Mode) : Prop where
  twinkle : H.Twinkle mode a.patch.area
  xCost s : XCost (c := c) a s mode
  yCost t C α : YCost (c := c) a t mode C α
  reading i t C α : RankChange (c := c) a D r i t mode C α
  compute s t C α : Computation (c := c) a s t mode C α

structure AtStation {ι : Type} [Fintype ι] (a : TracePair H ι)
    (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  caliber : Nonempty (Caliber H.g c)
  branch : ∃ (J : Type) (V : UFrame J) (b : U.Branch V) (w : J → ℝ), b.Far w
  x : AtWidth a a.X D r c
  y : AtWidth a a.Y D r c
  paired {mode : Seal.Mode} : mode.up → Paired a D r c mode

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
