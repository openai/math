module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScaleBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle

/-!
# Examples of placements (backing in default reference convention)

One centered hole per face, normalized at unit mesh scale per FieldRecovery.Etch.
A uniform profile lower and upper size estimate; these also hold in face coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

/-- Profile controlled at relative scale c. -/
structure Tiny (A c : ℝ) (r : ℂ → ℂ) : Prop where
  heart : r 0 = core
  inner : InnerRadiusBound (c ^ A / A) r
  outer : r '' closedBall 0 (Real.exp (Real.log 16)) ⊆
    closedBall core (A * c ^ (1/A))

class CenterData : Prop where
  hosts : ∀ (n : ℕ) {K : ℝ}, 1 ≤ K →
    ∃ (B A : ℝ), 8 ≤ B ∧ 8 ≤ A ∧ ∀ᶠ c in 𝓝[>] (0:ℝ),
      ∀ {ι : Type} [Finite ι]
        {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
        {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S},
        M.Realizes g p → M.Bounded n → Cloth.Bounded g K → dist = tread p 1 →
        ∃ (P : ι → Port S) (r : ι → ℂ → ℂ),
          FieldRecovery.Etch B 1 c P ∧ FieldRecovery.BufferedNet A 1 c P ∧
          (∀ i, Sits (Real.log 16) (r i) (p i) (P i)) ∧
          ∀ i, Tiny A c (r i)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
