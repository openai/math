module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.Settings
public import OAI.NumberTheory.Langlands.LatticeModifications.Good
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Sasque
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Reverse

/-!
# Pairing scene

One station; a plaque family
for one shape; one broad palette per side; positive purchases at
the actual palettes.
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

/-- The patch, mask (in MS orientation), segment family, broad palettes
and marker setups for each of the tickets. -/
structure TracePair (H : Plaza.Station W U) (ι : Type) where
  patch : Worth.Patch S
  Ω : Anchor.Plaque S
  Q : (H.g.shape H.g.base).Center
  segment : ι → Segment Q
  X : Widen H H.F H.θ.pair.y
  Y : Widen H H.G H.θ.pair.x
  ticket : ∀ i, Ticket H (segment i)
  lift : ι → (H.g.shape H.g.base).Panel → H.F → ℝ

variable {ι : Type} [HaveLocale]
variable [ChowBM H.R.k] [Biv (Space H.R.k)] [Good (pt H.R.k)] [AG.Orientation H.R.k]
  [MarkActionLaws H.R.p H.R.k H.R.n H.R.E] [ChainOrientation H.R.p H.R.k H.R.n H.R.E]
  [TileOrientation H.R.p H.R.k H.R.n H.R.E] [WTProgram H.R] [ChartChow H.R.k]
  [MarkProper H.R.p H.R.k H.R.n H.R.E]

structure TracePair.Valid (a : TracePair H ι) (D : Daylight S) (r : Reservoir) : Prop where
  allows : a.patch.Allows (Plaza.reverse H.P.l a.Ω)
  solvent i : (a.ticket i).Solvent D r a.patch (Plaza.reverse H.P.l a.Ω)
  outer i : (a.ticket i).station.Outer D a.X.broad a.X.K
  sasque i : (a.ticket i).station.salon.flare.maker.Sasque
    (H.p.gauge (Filigree.beta H.g) H.F).width (a.lift i)

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
