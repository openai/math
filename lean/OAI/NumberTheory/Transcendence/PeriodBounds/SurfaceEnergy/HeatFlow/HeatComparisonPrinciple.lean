module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatVariationalFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWeakInequality

/-!
# Subcaloric comparison — *Arithmetic estimates* C.23
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

/-- Area density in the tile. -/
def weight {k : Kind} (c : Tile k.Plane) (z : ℂ) : ℝ :=
  (k.factor (c z) * ‖deriv (k.coord ∘ c) z‖) ^ 2

section
variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]

/-- A lift in oriented coordinates shared by both disks (with the
same area density `w` there), or a stationary W map. -/
inductive Warm (s : Set ℂ) (w : ℂ → ℝ) : (ℝ → ℂ → X) → Prop
  | lift
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
      (b : Y ≃ᵢ X) (hb : WMap b)
      {B : Form Y} {ρ : deck p →* (Y ≃ᵢ Y)} (hr : Ready g B ρ)
      {f : k.Plane → Y} (hf : Test g B ρ f)
      {F} (hF : HeatPath g B ρ f F)
      (c : Tile k.Plane) (hc : s ⊆ c.source) (hw : EqOn w (weight c) s) :
      Warm s w (fun t z => b (F t (c z)))
  | stationary {f : ℂ → X} (hf : WHolo f s) (hl : LocallyLipschitzOn s f)
      (hw : ContinuousOn w s) (hp : ∀ z ∈ s, 0 < w z)
      {B : Form X} (hb : B.Valid) :
      Warm s w (fun _ => f)

end

open scoped Laplacian

class Comparison : Prop where
  div_grad (w : ℂ → ℝ) (x : ℂ) (hw : ∀ᶠ y in 𝓝 x, 0 < w y)
      (f : ℂ → ℝ) (hf : ContDiffAt ℝ 2 f x) :
    Δ f x =
      fderiv ℝ (fun y => w y * (fderiv ℝ f y 1 / w y)) x 1 +
      fderiv ℝ (fun y => w y * (fderiv ℝ f y Complex.I / w y)) x Complex.I
  compare
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {s : Set ℂ} (hs : IsOpen s)
      {w : ℂ → ℝ} {f h : ℝ → ℂ → X} (hf : Warm s w f) (hh : Warm s w h) :
    Subcaloric s w (fun t z => dist (f t z) (h t z) ^ 2)
  cont_pos {k : Kind} (c : Tile k.Plane)
      {s : Set ℂ} (hs : s ⊆ c.source) {w} (hw : EqOn w (weight c) s) :
    ContinuousOn w s ∧ ∀ z ∈ s, 0 < w z
  warm
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (hf : Test g B ρ f) ⦃F⦄ (hF : HeatPath g B ρ f F)
      {s : Set ℂ} {w} (c : Tile k.Plane) (hc : s ⊆ c.source) (hw : EqOn w (weight c) s) :
    Warm s w (fun t z => F t (c z))
  sheet
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      (hp : Fleet k p) (hg : Fits k p g)
      (d : Tile S)
      {x : ℂ} {r : ℝ} (hr : 0 < r) (hs : ball x r ⊆ d.source) :
    let s := ball x r
    (∀ y : k.Plane, p y = d x →
      ∃ c : Tile k.Plane, c x = y ∧ s ⊆ c.source ∧ EqOn (p ∘ c) d s) ∧
    ∀ c : Tile k.Plane, s ⊆ c.source → EqOn (p ∘ c) d s →
      EqOn (fun z => (g.stretch d z) ^ 2) (weight c) s
  translate
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      ⦃f : k.Plane → X⦄ (hf : Test g B ρ f) ⦃F⦄ (hF : HeatPath g B ρ f F)
      (a : k.Plane ≃ᵢ k.Plane) (ha : Hol a)
      (c : Tile k.Plane) :
    Subcaloric c.source (weight c)
      (fun t z => dist (F t (c z)) (F t (a (c z))) ^ 2)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
