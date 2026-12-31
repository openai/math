module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Outer
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Reading from a broad palette
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo ArithmeticIntersections Arith Supply Wall TraceCharge
set_option autoImplicit false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}] [Reamp.{0}]
  {I : Type} {U : UFrame I} {H : Plaza.Station W U}
  {D : Daylight S} {r : Reservoir} {c : Census}

/-- Going from an actual palette to a broader one to measure.
K is for broad measurement readiness; actual payments use the station's K. -/
structure Widen (H : Plaza.Station W U) (G : Face) (j : ℕ) where
  broad : Face
  K : Set S.clock.Color
  ready : SlotReady H.p H.g broad j K
  thin : H.p.Thin G broad

variable {G : Face} {j : ℕ}

/-- We use `H.pulp` in place of `H.p` here for transparency in uses of
`Siting` which trigger instance search at this roster. -/
abbrev Widen.siting (L : Widen H G j) : Siting W :=
  ⟨H.pulp, H.g, L.broad, j, L.K, L.ready⟩

def Widen.self (K : Set S.clock.Color) (h : SlotReady H.p H.g G j K) : Widen H G j :=
  ⟨G, K, h, .self _ _⟩

structure Settings (c : Census) (L : Widen H G j) where
  caliber : Caliber H.g c
  J : Type
  V : UFrame J
  b : U.Branch V
  w : J → ℝ
  far : b.Far w
  pad : H.p.SeatPad U
  proxy : H.Proxy L.broad pad

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
