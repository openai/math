module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitEmbeddings
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LocalDensity

/-!
# Finite estimation of coastal costs by triangle totals

For an admissible field on a Coast, we can find a finite family of triangular
fields e.g. by partitioning in tiles, so that any cost of that field, even
after postcomposition by a short map, is within ε of the sum of costs
on the triangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u w

def TriangleEstimate
    {S : Type} [TopologicalSpace S] [MeasurableSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    {X : Type u} [MetricSpace X]
    (p : T → S) (f : T → X) (ε : ℝ) {ι : Type} (d : ι → ℂ → X) : Prop :=
  ∀ ⦃Y : Type w⦄ [MetricSpace Y] [Space Y] [CompleteSpace Y] [Nonempty Y]
    ⦃B : Form Y⦄, B.Local → ∀ ⦃ρ : deck p →* (Y ≃ᵢ Y)⦄, (∀ γ, B.MapsTo B (ρ γ)) →
    ∀ ⦃h : X → Y⦄, LipschitzWith 1 h → Equivariant ρ (h ∘ f) →
      |B.J p (h ∘ f) - ∑' j, B.faceJ false 1 (h ∘ d j)| ≤ ε

class FiniteCostEstimates : Prop where
  pieces
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {g : ConformalMetric S} {p : T → S} (hp : Coast g p)
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X] [Nonempty X]
    {ρ : deck p →* (X ≃ᵢ X)} {f : T → X} (hf : Admissible g ρ f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Finite ι) (d : ι → ℂ → X), (∀ j, Thick (d j)) ∧
      TriangleEstimate.{u,u} p f ε d ∧ TriangleEstimate.{u,w} p f ε d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
