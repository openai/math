module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.GluingData

/-!
# Gluing estimate with displaced samples

*Arithmetic estimates* C.14; same estimate as `GluingData` when not necessarily
sampling at the center.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

def DisplacementBound : Prop :=
  ∀ (n : ℕ) (K : ℝ≥0) (ρ σ : ℝ), 1 ≤ K → 0 < ρ → 0 < σ →
    ∃ C > (0:ℝ), ∀
      {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {M N : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {q : ι → ℂ → T}
      {r : ι → ℂ → ℂ} {P : ι → Port S} {Q : ι → Port T} {w : ℝ}
      {R : Shapes ι} {L h : ℝ≥0} {f : ι → ℂ → X} {a : X},
      M.Realizes g p → N.Realizes g q → M.neg = N.neg →
      M.Bounded n → N.Bounded n → Cloth.Bounded g K →
      {e | M.twin e ≠ N.twin e}.ncard ≤ n →
      0 < w →
      (∀ i, Sits w (r i) (p i) (P i)) →
      (∀ i, Sits w (r i) (q i) (Q i)) →
      (∀ i, RadiusCriterion ρ (r i)) → (σ ≤ w ∨ ∀ i, Buffered σ (r i)) →
      Aspect R K → ShapeLip R (L*h) f → M.Fits f → N.Fits f →
      (∀ e, M.twin e ≠ N.twin e →
        ∀ t ∈ Icc (0:ℝ) 1, dist (f e.1 (edge e.2 t)) a ≤ K * (L:ℝ) * h) →
      ∀ (x : ι → ℂ), (∀ i, x i ∈ patch) →
      let b := fun i => f i (x i)
      |fee P b - fee Q b| ≤ C * (L:ℝ)^2 * h^2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
