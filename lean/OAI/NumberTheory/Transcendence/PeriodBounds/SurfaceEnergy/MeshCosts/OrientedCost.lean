module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DensityDescent
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedDensity

/-!
# Oriented cost for locally Lipschitz maps

Vocabulary to use before general existence of local primitives. Record
just the local conditions and recovery on closed surfaces in smooth coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Form
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory

variable {X : Type*} [MetricSpace X]

/-- Oriented cost of (locally Lipschitz) field given upstairs over a surface.
Intended with deck changes preserving the density; see `paste`. -/
def bill (B : Form X) {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [MeasurableSpace S] (p : T → S) (f : T → X) : Measure S :=
  paste B.cost p f

/-- Total oriented cost (in finite case). -/
def J (B : Form X) {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [MeasurableSpace S] (p : T → S) (f : T → X) : ℝ :=
  (B.bill p f univ).toReal

variable [WSpace X] [Space X]

structure Valid (B : Form X) : Prop extends Local B where
  closed {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (f : S → X) (hf : Lip f) : B.bill id f univ = SurfaceEnergy.cost f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Form
