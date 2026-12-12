module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFlow

/-!
# Variational statements — *Arithmetic estimates* §C.10
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

/-! ## Variational heat (vocabulary) -/

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S}
  {X : Type*} [MetricSpace X]
  (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X))

/-- Real-valued relaxed cost on `Test g B ρ`. -/
def price (f : k.Plane → X) : ℝ :=
  (relax g B ρ f).toReal

/-- Shifted functional for implicit Euler. Use on L². -/
def objective (f : k.Plane → X) (τ : ℝ) (h : k.Plane → X) : ℝ≥0∞ :=
  relax g B ρ h + ENNReal.ofReal (d₂ g p h f ^ 2 / (2 * τ))

/-- Proximal step, with step size `τ > 0`. -/
structure Prox (f : k.Plane → X) (τ : ℝ) (h : k.Plane → X) : Prop where
  square : Square g ρ h
  min (y : k.Plane → X) (hy : Square g ρ y) :
    objective g B ρ f τ h ≤ objective g B ρ f τ y

/-- Implicit Euler iteration, with step size `τ > 0`. -/
structure Euler (f : k.Plane → X) (τ : ℝ) (x : ℕ → k.Plane → X) : Prop where
  start : Square g ρ (x 0)
  init : d₂ g p (x 0) f = 0
  step (n : ℕ) : Prox g B ρ (x n) τ (x (n + 1))

/-- Convergence as the step size decreases to zero, uniformly on bounded
intervals. Compare any argument within one step of a grid point. -/
structure HeatPath (f : k.Plane → X) (F : ℝ → k.Plane → X) : Prop where
  square ⦃t : ℝ⦄ (ht : 0 ≤ t) : Square g ρ (F t)
  tendsto (T : ℝ) ⦃ε : ℝ⦄ (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ ⦃x⦄, Euler g B ρ f τ x →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ n : ℕ, |n * τ - t| ≤ τ → d₂ g p (x n) (F t) < ε

end

/-! ## Relaxation — *Arithmetic estimates* §C.10 (prose) -/

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S}
  {X : Type*} [MetricSpace X] [Space X]
  (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X))

structure RelaxFacts : Prop where
  congr ⦃f h : k.Plane → X⦄ (hf : Square g ρ f) (hh : Square g ρ h)
      (hd : d₂ g p f h = 0) :
    relax g B ρ f = relax g B ρ h
  lower (f : ℕ → k.Plane → X) (h : k.Plane → X)
      (hf : ∀ n, Square g ρ (f n)) (hh : Square g ρ h)
      (hd : Tendsto (fun n => d₂ g p (f n) h) atTop (𝓝 0)) :
    relax g B ρ h ≤ liminf (fun n => relax g B ρ (f n)) atTop
  convex ⦃f h : k.Plane → X⦄ (hf : Square g ρ f) (hh : Square g ρ h) (t : I) :
    relax g B ρ (fun x => chord (f x) (h x) t) ≤
      ENNReal.ofReal (1 - (t : ℝ)) * relax g B ρ f + ENNReal.ofReal (t : ℝ) * relax g B ρ h
  test ⦃f : k.Plane → X⦄ (hf : Admissible g ρ f) : Test g B ρ f
  eq ⦃f : k.Plane → X⦄ (hf : Admissible g ρ f) : relax g B ρ f = B.bill p f univ

end

/-- Properties of relaxation. -/
class Relaxation : Prop where
  facts
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ) :
    RelaxFacts g B ρ

/-! ## Variational heat — *Arithmetic estimates* C.22 -/

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S}
  {X : Type*} [MetricSpace X]
  (g : ConformalMetric S) (B : Form X) (ρ : deck p →* (X ≃ᵢ X))

structure HeatTrace (f : k.Plane → X) (F : ℝ → k.Plane → X) : Prop where
  start : d₂ g p (F 0) f = 0
  test ⦃t : ℝ⦄ (ht : 0 ≤ t) : Test g B ρ (F t)
  continuous ⦃t : ℝ⦄ (ht : 0 ≤ t) :
    Tendsto (fun s => d₂ g p (F s) (F t)) (𝓝[Ici 0] t) (𝓝 0)
  antitone : AntitoneOn (fun t => price g B ρ (F t)) (Ici 0)
  integral ⦃s t : ℝ⦄ (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => price g B ρ (F r)) volume s t
  evi ⦃G : k.Plane → X⦄ (hG : Test g B ρ G)
      ⦃s t : ℝ⦄ (hs : 0 ≤ s) (hst : s ≤ t) :
    d₂ g p (F t) G ^ 2 / 2 + (∫ r in s..t, price g B ρ (F r)) ≤
      d₂ g p (F s) G ^ 2 / 2 + (t - s) * price g B ρ G

structure VariationalFacts (f : k.Plane → X) : Prop where
  step ⦃τ : ℝ⦄ (hτ : 0 < τ) :
    ∃ h, Prox g B ρ f τ h ∧
      ∀ y, Prox g B ρ f τ y → Test g B ρ y ∧ d₂ g p y h = 0
  iteration ⦃τ : ℝ⦄ (hτ : 0 < τ) : ∃ x, Euler g B ρ f τ x
  exists_limit : ∃ F, HeatPath g B ρ f F
  trace ⦃F⦄ (hp : HeatPath g B ρ f F) : HeatTrace g B ρ f F
  unique ⦃F G⦄ (hp : HeatPath g B ρ f F) (hq : HeatPath g B ρ f G)
    ⦃t : ℝ⦄ (ht : 0 ≤ t) : d₂ g p (F t) (G t) = 0

end

/-- Variational heat from finite relaxed cost. -/
class Variational : Prop where
  grid ⦃τ t : ℝ⦄ (hτ : 0 < τ) (ht : 0 ≤ t) :
    |⌊t / τ⌋₊ * τ - t| ≤ τ ∧ |⌈t / τ⌉₊ * τ - t| ≤ τ
  facts
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (hf : Test g B ρ f) :
    VariationalFacts g B ρ f

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
