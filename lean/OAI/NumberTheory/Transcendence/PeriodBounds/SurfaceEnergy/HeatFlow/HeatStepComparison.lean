module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatComparisonPrinciple

/-!
# Comparison for a single step
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open scoped Laplacian

universe u
section
variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]

/-- A single implicit step or stationary, in oriented coordinates. -/
inductive Rolls (s : Set ℂ) (w : ℂ → ℝ) (τ : ℝ) : (ℂ → X) → (ℂ → X) → Prop
  | lift
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {Y : Type u} [MetricSpace Y] [WSpace Y] [Space Y]
      [CompleteSpace Y] [DiskSpace Y] [PureSpace Y]
      (b : Y ≃ᵢ X) (hb : WMap b)
      {B : Form Y} {ρ : deck p →* (Y ≃ᵢ Y)} (hr : Ready g B ρ)
      {x y} (hx : Square g ρ x) (hy : Prox g B ρ x τ y)
      (c : Tile k.Plane) (hc : s ⊆ c.source) (hw : EqOn w (weight c) s) :
      Rolls s w τ (b ∘ x ∘ c) (b ∘ y ∘ c)
  | stationary {f : ℂ → X} (hf : WHolo f s) (hl : LocallyLipschitzOn s f)
      (hw : ContinuousOn w s) (hp : ∀ z ∈ s, 0 < w z)
      {B : Form X} (hb : B.Valid) :
      Rolls s w τ f f

end

/-- Compare the predecessor and output terms. -/
def Probes (s : Set ℂ) (w : ℂ → ℝ) (τ : ℝ) (D₀ D : ℂ → ℝ) (φ : ℂ → ℝ) : Prop :=
  let a z := D₀ z * (φ z * w z)
  let b z := D z * (φ z * w z)
  let c z := D z * Δ φ z
  IntegrableOn a s ∧ IntegrableOn b s ∧ IntegrableOn c s ∧
    (∫ z in s, b z) ≤ (∫ z in s, a z) + τ * (∫ z in s, c z)

class StepComparison : Prop where
  compare
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {s : Set ℂ} (hs : IsOpen s)
      {w τ} (ht : 0 < τ) {a f b g : ℂ → X}
      (hf : Rolls s w τ a f) (hg : Rolls s w τ b g)
      (φ : ℂ → ℝ) (hd : ContDiff ℝ 2 φ) (hn : ∀ z, 0 ≤ φ z)
      (hc : HasCompactSupport φ) (hv : tsupport φ ⊆ s) :
    Probes s w τ (fun z => dist (a z) (b z) ^ 2) (fun z => dist (f z) (g z) ^ 2) φ
  id_map (X : Type u) [MetricSpace X] [WSpace X] : WMap (IsometryEquiv.refl X)

class CoordinateMetric : Prop where
  plane (k : Kind) :
    ∃ h, Fits k id h ∧ (∀ x y, h.d x y = dist x y) ∧
      (∀ (c : Tile k.Plane), EqOn (weight c) (fun z => h.stretch c z ^ 2) c.source) ∧
      (∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
        (p : k.Plane → S) (g : ConformalMetric S), Fits k p g → h.Pull g p)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
