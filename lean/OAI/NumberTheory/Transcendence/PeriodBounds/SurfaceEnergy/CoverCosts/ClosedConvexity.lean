module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Convexity and W submean for closed costs

*Arithmetic estimates*, §C.9: the two assertions at the start of "Convexity and submean
inequality" (before barycenters). Here for ordinary maps and for
direct use in the divided upstairs convention.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
open scoped unitInterval

universe u

def ConvexCurve (j : I → ℝ≥0∞) : Prop :=
  ∀ s t r : I, j (Set.Icc.convexComb s t r) ≤
    ENNReal.ofReal (1 - (r : ℝ)) * j s + ENNReal.ofReal (r : ℝ) * j t

/-- Finite cost and submean, for one disk family.
The circle integral uses normalized measure. -/
structure SubmeanAt (o : ℂ) (r : ℝ) (j : ℂ → ℝ≥0∞) : Prop where
  finite : ∀ z ∈ closedBall o r, j z ≠ ⊤
  integrable :
    Integrable (fun z : Circle => (j (o + r * (z : ℂ))).toReal) OAI.Analysis.Harmonic.circleMeasure
  le : (j o).toReal ≤ ∫ z : Circle, (j (o + r * (z : ℂ))).toReal ∂OAI.Analysis.Harmonic.circleMeasure

section

variable {U : Type} {X : Type u} [MetricSpace X]

/-- Closure under pointwise chords, and convex along them. -/
def HasConvexity [Space X] (good : (U → X) → Prop) (J : (U → X) → ℝ≥0∞) : Prop :=
  ∀ f g : U → X, good f → good g →
    (∀ t, good (fun x => chord (f x) (g x) t)) ∧
    ConvexCurve fun t => J (fun x => chord (f x) (g x) t)

/-- Submean property. Here good might require both being a field
and having a certain Lipschitz bound. -/
def HasSubmean [WSpace X] (good : (U → X) → Prop) (J : (U → X) → ℝ≥0∞) : Prop :=
  ∀ o : ℂ, ∀ r : ℝ, 0 < r → ∀ F : ℂ → U → X,
    (∀ x, WHolo (F · x) (closedBall o r)) →
    (∀ z ∈ closedBall o r, good (F z)) →
    SubmeanAt o r fun z => J (F z)

end

/-- The two assertions, on a closed surface `S`. -/
structure TwoLaws {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] (J : (S → X) → ℝ≥0∞) : Prop where
  convex : HasConvexity Hold J
  submean {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
    (hp : M.Realizes g p) (L : ℝ≥0) :
    HasSubmean (fun f => FaceLip L fun i => f ∘ p i) J

/-- Includes divided form (read hypotheses and conclusions upstairs). -/
class ClosedConvexity : Prop where
  both
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X] :
    TwoLaws (S := S) (X := X) cost ∧
      ∀ d : ℕ, 0 < d → TwoLaws (S := S) (X := X) fun f => cost f / d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
