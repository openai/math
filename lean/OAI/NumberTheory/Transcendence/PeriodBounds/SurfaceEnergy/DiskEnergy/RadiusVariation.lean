module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.TangentCone
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Value and radius variation

First-variation statements (*Arithmetic estimates* §C). Real angle integrals.
Velocity is in the completed tangent cone; see Planet.Tangent for
the CAT(0) background.

We give the formulas on arbitrary compact geodesic parameter intervals.
Each boundary component follows its own constant-speed geodesic (including
speed zero). This reads absolute continuity as usual per segment, not a
global uniformity claim over any unbounded parameter interval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

open Tangent
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

section
variable {X : Type*} [MetricSpace X] [Space X]

def tick (o : X) (f : ℝ → X) (s : ℝ) : Tangent o :=
  scale s⁻¹ (log o (f s))

/-- Velocity (when it exists). -/
def initialVelocity (o : X) (f : ℝ → X) : Tangent o :=
  limUnder (𝓝[>] (0 : ℝ)) (tick o f)

def normal (f : S → X) (p : Port S) (x : X) (z : Circle) : Tangent x :=
  initialVelocity x fun s => f (p.read s z)

def forward (a : ℝ → ι → X) (t : ℝ) (i : ι) : Tangent (a t i) :=
  initialVelocity (a t i) fun s => a (t+s) i

def Tracks (a : ℝ → ι → X) (l r : ℝ) : Prop :=
  ∀ i, ∃ v : ℝ, ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, dist (a s i) (a t i) = v * |t - s|

/-- Rim regularity. -/
structure Landfall (f : S → X) (p : Port S) (x : X) : Prop where
  inward : TendstoUniformly (fun s z => scale s⁻¹ (log x (f (p.read s z))))
    (normal f p x) (𝓝[>] 0)
  continuous : Continuous (normal f p x)
  force_eq (y : X) (z : Circle) : force f p x y z = pair (log x y) (normal f p x z)
  speed_eq (z : Circle) : speed f p x z = size (normal f p x z)

variable [WSpace X]

/-- The value formula, as a characterization. -/
structure Balance (P : ι → Port S) (J : (ι → X) → ℝ) : Prop where
  const (x : X) : J (fun _ => x) = 0
  value {l r : ℝ} (hle : l ≤ r) (a : ℝ → ι → X) (ha : Tracks a l r) :
    AbsolutelyContinuousOnInterval (J ∘ a) l r ∧
    ∀ᵐ t ∂volume.restrict (Icc l r),
      ∀ f, Filled P (a t) f →
        HasDerivAt (J ∘ a)
          (-(∑' i, ∫ θ in 0..2 * Real.pi,
            pair (normal f (P i) (a t i) (Circle.exp θ)) (forward a t i))) t

end

structure BoundaryVariation (P : ι → Port S) (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  moving {a : ℝ → ι → X} {l r : ℝ} (ha : Tracks a l r)
    {t : ℝ} (ht : t ∈ Ico l r) (i : ι) :
    Tendsto (fun s => scale s⁻¹ (log (a t i) (a (t+s) i))) (𝓝[>] 0) (𝓝 (forward a t i))
  balance : Balance P (fee P (X := X))
  unique {J : (ι → X) → ℝ} (h : Balance P J) : J = fee P
  radius (a : ι → X) {f : S → X} (hf : Filled P a f) (i : ι) :
    HasDerivAt (fun s => fee (swell P i s) a)
      ((1/2 : ℝ) * ∫ θ in 0..2 * Real.pi,
        size (normal f (P i) (a i) (Circle.exp θ)) ^ 2) 0

class Motion.{u} : Prop where
  land
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X]
    {a : ι → X} {f : S → X} (hf : Filled P a f) (i : ι) :
    Landfall f (P i) (a i)
  error
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S}
    {h C : ℝ} (hp : 0 < h) (hc : Calm.{u} P h C)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X]
    {a : ι → X} {f : S → X} (hf : Filled P a f)
    {D : ℝ} (ha : ∀ i j, dist (a i) (a j) ≤ D)
    (i : ι) {t : ℝ} (ht : t ∈ Ioc 0 h) (z : Circle) :
    dist (normal f (P i) (a i) z) (scale t⁻¹ (log (a i) (f ((P i).read t z)))) ≤ C * D * t
  boundaryVariationBounds
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {ι : Type} [Finite ι] {P : ι → Port S} (hP : Legal P)
    (X : Type u) [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [PureSpace X] [Nonempty X] :
    BoundaryVariation P X

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
