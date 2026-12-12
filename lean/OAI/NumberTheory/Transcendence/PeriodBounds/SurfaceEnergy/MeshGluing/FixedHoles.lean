module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScaleBound

/-!
# Keeping holes fixed in ordinary gluing changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
/-- Transfer of arbitrary hole profiles (for gluing changes or just
matching one oriented face); geometry of placements. -/
class FixedHoles : Prop where
  transfer
      {ι κ : Type} [Finite ι] [Finite κ]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      {N : Mesh κ} {h : Cloth κ} {q : κ → ℂ → T} {i : ι} {j : κ}
      {w : ℝ} {r : ℂ → ℂ} {P : Port S} :
    M.Realizes g p → N.Realizes h q →
    M.neg i = N.neg j → EqOn (g i) (h j) patch →
    Sits w r (p i) P → ∃ Q, Sits w r (q j) Q
  legal
      {ι : Type} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {M : Mesh ι} {p : ι → ℂ → S}
      {w : ℝ} {r : ι → ℂ → ℂ} {P : ι → Port S} :
    M.Presents p → 0 ≤ w → (∀ i, Sits w (r i) (p i) (P i)) →
      Legal P ∧ Legal (puff P w)
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
