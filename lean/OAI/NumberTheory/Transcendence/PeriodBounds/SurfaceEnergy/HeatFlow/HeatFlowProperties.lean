module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlow

/-!
# Heat engine interface

Facts allowing other files to use the pointwise heat flow in *Arithmetic estimates* §C10.

* `DiskWalkLaws`: Hop, walk, stability under limits.
* `Bus`: Functoriality, including maps defined on a W-stable subset.
* `Stove`: a priori estimates and variational comparison.

Assembly nodes; only depend on the definitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u v

section
variable {k : Kind} {X : Type u} [MetricSpace X] [WSpace X]

/-- Pointwise disk-walk limit exists (pace schedule). -/
structure Lit (f : k.Plane → X) : Prop where
  continuous : Continuous f
  zero : flow f 0 = f
  tendsto ⦃t : ℝ⦄ (ht : 0 ≤ t) (x : k.Plane) :
    Tendsto (fun n => walk (pace t n) n f x) atTop (𝓝 (flow f t x))

/-- A priori bounds. -/
structure Track (f : k.Plane → X) (P : k.Plane → ℝ) (T A : ℝ) : Prop where
  space ⦃t : ℝ⦄ (ht : t ∈ Icc 0 T) ⦃x y : k.Plane⦄ (hxy : dist x y ≤ 1) :
    dist (flow f t x) (flow f t y) ≤ A * P x * dist x y
  time ⦃t s : ℝ⦄ (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (x : k.Plane) :
    dist (flow f t x) (flow f s x) ≤ A * P x * √(|t - s|)
  error ⦃t r : ℝ⦄ (ht : t ∈ Icc 0 T) (hr : r ∈ Ioc 0 1)
      (n : ℕ) (hn : n * r ^ 2 ≤ T) (x : k.Plane) :
    dist (walk r n f x) (flow f t x) ^ 2 ≤ A * P x ^ 2 * (r + |t - n * r ^ 2 / 4|)

structure WOn {Y : Type v} [MetricSpace Y] [WSpace Y] (s : Set X) (b : X → Y) : Prop where
  closed : IsClosed s
  stable : WClosed s
  continuousOn : ContinuousOn b s
  map (u : C(Circle, X)) (v : C(Circle, Y)) (hu : ∀ z, u z ∈ s) (hv : ∀ z, b (u z) = v z) :
    b (wCenter u) = wCenter v

structure WalkFacts (k : Kind) (X : Type u) [MetricSpace X] [WSpace X] : Prop where
  hop_center ⦃f : k.Plane → X⦄ (hf : Continuous f) ⦃x : k.Plane⦄ ⦃r : ℝ⦄ (hr : 0 < r)
      ⦃c : Tile k.Plane⦄ (hc : Rim x r c)
      (u : C(Circle, X)) (hu : ∀ z : Circle, u z = f (c z)) : hop r f x = wCenter u
  hop_cont ⦃f : k.Plane → X⦄ (hf : Continuous f) ⦃r : ℝ⦄ (hr : 0 < r) : Continuous (hop r f)
  hop_lip ⦃f : k.Plane → X⦄ (hf : LocallyLipschitz f) ⦃r : ℝ⦄ (hr : 0 < r) :
    LocallyLipschitz (hop r f)
  hop_eqv ⦃f : k.Plane → X⦄ (hf : Continuous f)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) {b : X → X} (hb : WMap b)
      (he : ∀ x, f (a x) = b (f x)) ⦃r : ℝ⦄ (hr : 0 < r) :
    ∀ x, hop r f (a x) = b (hop r f x)
  flow_mem ⦃f : k.Plane → X⦄ (hf : Lit f)
      ⦃s : Set X⦄ (hs : IsClosed s) (hw : WClosed s) (h : ∀ x, f x ∈ s)
      ⦃t : ℝ⦄ (ht : 0 ≤ t) : ∀ x, flow f t x ∈ s
  flow_eqv ⦃f : k.Plane → X⦄ (hf : Lit f)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) {b : X → X} (hb : WMap b)
      (he : ∀ x, f (a x) = b (f x)) ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    ∀ x, flow f t (a x) = b (flow f t x)
  stability [CompleteSpace X] {f : ℕ → k.Plane → X} {h : k.Plane → X}
      (hf : ∀ i, Lit (f i))
      (ht : ∀ T : ℝ, ∃ P A, ∀ i, Track (f i) P T A)
      (hl : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (h x))) :
    Lit h ∧ ∀ t, 0 ≤ t → TendstoLocallyUniformly (fun i => flow (f i) t) (flow h t) atTop

end

class DiskWalkLaws : Prop where
  rim {k : Kind} (x : k.Plane) ⦃r : ℝ⦄ (hr : 0 < r) : ∃ c, Rim x r c
  pace_pos ⦃t : ℝ⦄ (ht : 0 ≤ t) (n : ℕ) : 0 < pace t n
  facts (k : Kind) (X : Type u) [MetricSpace X] [WSpace X] [DiskSpace X] : WalkFacts k X

class Bus : Prop where
  map {k : Kind} {X : Type u} {Y : Type v}
      [MetricSpace X] [WSpace X] [DiskSpace X]
      [MetricSpace Y] [WSpace Y] [DiskSpace Y]
      ⦃f : k.Plane → X⦄ (hf : Lit f)
      ⦃s : Set X⦄ ⦃b : X → Y⦄ (hb : WOn s b) (mem : ∀ x, f x ∈ s) :
    Lit (b ∘ f) ∧ (∀ t, 0 ≤ t → flow (b ∘ f) t = b ∘ flow f t) ∧
      ((∀ x ∈ s, ∀ y ∈ s, dist (b x) (b y) ≤ dist x y) →
        ∀ P T A, Track f P T A → Track (b ∘ f) P T A)

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S} {X : Type u} [MetricSpace X] [WSpace X]

/-- Ratio J/area used for homogeneous fields. -/
def mass (g : ConformalMetric S) (B : Form X) (p : k.Plane → S) (f : k.Plane → X) : ℝ :=
  B.J p f / g.area.real univ

structure HeatFacts (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X))
    (f : k.Plane → X) : Prop extends Lit f where
  flow_adm ⦃t : ℝ⦄ (ht : 0 ≤ t) : Admissible g ρ (flow f t)
  flow_lip ⦃t : ℝ⦄ (ht : 0 ≤ t) : LocallyLipschitz (flow f t)
  evi ⦃h : k.Plane → X⦄ (hh : Admissible g ρ h) ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    d₂ g p (flow f t) h ^ 2 + 2 * t * B.J p (flow f t) ≤ d₂ g p f h ^ 2 + 2 * t * B.J p h
  motion ⦃h : k.Plane → X⦄ (hh : Admissible g ρ h) ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    d₂ g p (flow f t) f ≤ 2 * d₂ g p f h + √(2 * t * B.J p h)
  displacement (hu : IsUniform f) ⦃t : ℝ⦄ (ht : 0 ≤ t) (x : k.Plane) :
    dist (flow f t x) (f x) ≤ √(2 * t * mass g B p f)

end

-- Constants uniform in target and domain
class Stove : Prop where
  ready {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (hf : Admissible g ρ f) : HeatFacts g B ρ f
  track (m T : ℝ) : ∃ A : ℝ, 0 < A ∧
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (_ : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (_ : Admissible g ρ f)
      (d : Depth S) (_ : d.Span g p f) (_ : d.m = m),
    Track f (d.bound g ∘ p) T A ∧ ∀ t ∈ Icc 0 T, ∀ x,
      g.BondDomination p (flow f t) x (A * d.bound g (p x))
  homogeneous (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 < C ∧
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (_ : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (_ : Admissible g ρ f) (_ : IsUniform f)
      (x : k.Plane) (φ : ℂ → k.Plane)
      (_ : ContinuousOn φ (closedBall 0 1)) (_ : ∀ z ∈ ball 0 1, HolAt φ z)
      (_ : MapsTo φ (closedBall 0 1) (closedBall x R))
      (u : C(Circle, X)) (_ : ∀ z : Circle, u z = f (φ z)),
      dist (wCenter u) (f (φ 0)) ≤ C * √(mass g B p f)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
