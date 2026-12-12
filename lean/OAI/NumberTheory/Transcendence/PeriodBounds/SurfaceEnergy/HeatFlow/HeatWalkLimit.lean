module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlowProperties
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatVariationalFlow

/-!
# Disk-walk statements — see also ThermalSystem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u v

/-! ## Agreement with variational heat — *Arithmetic estimates* C.24–25 -/

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S} (g : ConformalMetric S)
  {X : Type*} [MetricSpace X] [WSpace X]
  (B : Form X) (ρ : deck p →* (X ≃ᵢ X))

structure Agrees (f : k.Plane → X) : Prop where
  path : HeatPath g B ρ f (flow f)
  continuous : ContinuousOn (Function.uncurry (flow f)) (Ici 0 ×ˢ univ)
  eq ⦃t : ℝ⦄ (ht : 0 ≤ t) ⦃h : k.Plane → X⦄ (hh : Square g ρ h) (hc : Continuous h)
      (hd : d₂ g p h (flow f t) = 0) : h = flow f t

end

/-- `flow` is the continuous representative of the variational heat path.
For estimates see `Stove.track`; for the *fixed* convergent sequence of
walks see `Stove.ready`, `DiskWalkLaws.pace_pos`. Agreement in particular implies
compatibility for two quotient problems with the same target, universal
plane and lifted initial field, by the very type of `flow`. -/
class Agreement : Prop where
  agrees
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (hf : Admissible g ρ f) :
    Agrees g B ρ f

/-! ## Walking disks — *Arithmetic estimates* §C.10 (prose) -/

/-- Corroborations about walking. Use with `DiskWalkLaws`. -/
class WalkReading : Prop where
  descent
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (hf : Continuous f) (he : Equivariant ρ f)
      ⦃r : ℝ⦄ (hr' : 0 < r) (n : ℕ) :
    Continuous (walk r n f) ∧ Equivariant ρ (walk r n f) ∧
      (LocallyLipschitz f → LocallyLipschitz (walk r n f))
  schedule ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    Tendsto (pace t) atTop (𝓝[>] 0) ∧
    Tendsto (fun n : ℕ => n * pace t n ^ 2 / 4) atTop (𝓝 t)
  rim_maps {k : Kind} {x : k.Plane} {r R : ℝ} {c : Tile k.Plane}
      (hc : Rim x r c) (hr : r ≤ R) :
    ContinuousOn c (closedBall 0 1) ∧ (∀ z ∈ ball 0 1, HolAt c z) ∧
    MapsTo c (closedBall 0 1) (closedBall x R)
  hop_interpolation {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
      {k : Kind} {f : k.Plane → X} (hf : Continuous f) {r : ℝ} (hr : 0 < r)
      (x : k.Plane) {c : Tile k.Plane} (hc : Rim x r c) :
    (∃ w, WHolo w (closedBall 0 1) ∧ ∀ z : Circle, w z = f (c z)) ∧
    ∀ w : ℂ → X, WHolo w (closedBall 0 1) → (∀ z : Circle, w z = f (c z)) →
      hop r f x = w 0
  walk_limit {k : Kind} {X : Type u} [MetricSpace X] [WSpace X] {f : k.Plane → X}
      (ht : ∀ T : ℝ, ∃ P A, Track f P T A)
      {t : ℝ} (ht' : 0 ≤ t) {r : ℕ → ℝ} {N : ℕ → ℕ}
      (hr : Tendsto r atTop (𝓝[>] (0 : ℝ)))
      (hn : Tendsto (fun i => N i * r i ^ 2 / 4) atTop (𝓝 t))
      (x : k.Plane) :
    Tendsto (fun i => walk (r i) (N i) f x) atTop (𝓝 (flow f t x))

/-! ## Functoriality — *Arithmetic estimates* C.25 -/

/-- Compatibility of disk-walk heat with changes of oriented isometric
coordinates, W morphisms, and continuous products commuting with W. -/
class Functorial : Prop where
  pre {k : Kind} {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
      {f : k.Plane → X} (hf : Lit f)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a) :
    Lit (f ∘ a) ∧ ∀ t, 0 ≤ t → flow (f ∘ a) t = flow f t ∘ a
  post {k : Kind} {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
      {f : k.Plane → X} (hf : Lit f)
      {b : X → Y} (hb : WMap b) :
    Lit (b ∘ f) ∧ ∀ t, 0 ≤ t → flow (b ∘ f) t = b ∘ flow f t
  tensor {k : Kind} {ι : Type} [Finite ι]
      {X : ι → Type u} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, DiskSpace (X i)]
      {Y : Type v} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
      {f : ∀ i, k.Plane → X i} (hf : ∀ i, Lit (f i))
      (b : (∀ i, X i) → Y) (hb : Continuous b)
      (hw : ∀ (u : ∀ i, C(Circle, X i)) (v : C(Circle, Y)),
        (∀ z, b (fun i => u i z) = v z) → b (fun i => wCenter (u i)) = wCenter v) :
    let h := fun x => b (fun i => f i x)
    Lit h ∧ ∀ t, 0 ≤ t → ∀ x, flow h t x = b (fun i => flow (f i) t x)
  tensor₂ {k : Kind}
      {X : Type u} [MetricSpace X] [WSpace X] [DiskSpace X]
      {Y : Type u} [MetricSpace Y] [WSpace Y] [DiskSpace Y]
      {Z : Type v} [MetricSpace Z] [WSpace Z] [DiskSpace Z]
      {f : k.Plane → X} {g : k.Plane → Y} (hf : Lit f) (hg : Lit g)
      {b : X → Y → Z} (hb : WMap₂ b) :
    let h := fun x => b (f x) (g x)
    Lit h ∧ ∀ t, 0 ≤ t → ∀ x, flow h t x = b (flow f t x) (flow g t x)

/-! ## Homogeneous fields — *Arithmetic estimates* C.26 -/

/-- Approximation by interpolants, including holomorphic pullbacks.
See `HeatFacts.displacement` and `Stove.ready` for the displacement bound. -/
class Homogeneous : Prop where
  interpolant (R : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (_ : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (_ : Admissible g ρ f) (_ : IsUniform f)
      (x : k.Plane) (φ : ℂ → k.Plane)
      (_ : ContinuousOn φ (closedBall 0 1)) (_ : ∀ z ∈ ball 0 1, HolAt φ z)
      (_ : MapsTo φ (closedBall 0 1) (closedBall x R)),
    (∃ w, WHolo w (closedBall 0 1) ∧ ∀ z : Circle, w z = f (φ z)) ∧
    ∀ w : ℂ → X, WHolo w (closedBall 0 1) → (∀ z : Circle, w z = f (φ z)) →
      ∀ z ∈ closedBall 0 1, dist (w z) (f (φ z)) ≤ C * √(mass g B p f)

/-! ## Common plane bound — *Arithmetic estimates* §C.10 (prose) -/

section
variable {k : Kind} {X : Type*} [MetricSpace X]

/-- Bound the local Lipschitz constant on the plane. -/
def boundAt (f : k.Plane → X) (x : k.Plane) (L : ℝ) : Prop :=
  ∀ K > L, ∀ᶠ z in 𝓝 (x,x), dist (f z.1) (f z.2) ≤ K * dist z.1 z.2

/-- Depth polynomial on the plane. -/
def poly (d : Depth k.Plane) (x : k.Plane) : ℝ :=
  d.C * (1 + dist d.base x) ^ d.m

def planeBound (f : k.Plane → X) (d : Depth k.Plane) : Prop :=
  ∀ x, boundAt f x (poly d x)

end

class PlaneBound : Prop where
  descend
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      {f : k.Plane → X} (he : Equivariant ρ f) :
    (∀ x y, p x = p y → ∀ L, (boundAt f x L ↔ boundAt f y L) ∧
      (boundAt f x L ↔ g.BondDomination p f x L)) ∧
    ∀ d, planeBound f d → Admissible g ρ f ∧
      Depth.Span ⟨p d.base, d.C, d.pos, d.m, d.m_nonneg⟩ g p f
  uniform {k : Kind} (d : Depth k.Plane) (T : ℝ) :
    ∃ A : ℝ, ∀
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (_ : Ready g B ρ)
      {f : k.Plane → X} (_ : Equivariant ρ f) (_ : planeBound f d),
    Lit f ∧ Track f (poly d) T A

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
