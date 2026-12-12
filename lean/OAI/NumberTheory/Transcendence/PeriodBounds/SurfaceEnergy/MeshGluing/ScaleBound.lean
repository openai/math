module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.TriangleSurface

/-!
# Re-zipping: estimate at a fixed scale

Statement for *Arithmetic estimates*, §C.8. A finite family of triangles is glued up
two ways. There is a hole in the interior of every face (with a
fixed collar, also in the interior). Changing a few pairings costs
little if all data vary slowly and data on the affected edges are
close to a common value.

Scale convention: all triangles are given by standard patches (so
metrics in the estimate are allowed arbitrary conformal factors).
The Lipschitz constant here is thus of the order of Lh in the
scale-h convention.

With the center of the hole away from the edges (as in *Arithmetic estimates*
C.14) we even allow simply a lower bound on its diameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Placement of one hole, with a collar of logarithmic width `w`.
`r` records the profile in the reference patch in port coordinates
normalized to radius 1 (hole), exp(w) (collar). -/
structure Sits (w : ℝ) (r : ℂ → ℂ) (p : ℂ → S) (P : Port S) : Prop where
  into ⦃z : ℂ⦄ : ‖z‖ ≤ Real.exp w → r z ∈ interior patch
  sound : (P.add w).sound
  atPoint (z : ℂ) : ‖z‖ ≤ Real.exp w → P.tile (P.radius • z) = p (r z)
end

/-- Hole has inner radius at least `ρ` (in the reference patch). -/
def InnerRadiusBound (ρ : ℝ) (r : ℂ → ℂ) : Prop :=
  closedBall (r 0) ρ ⊆ r '' closedBall 0 1

/-- Either a lower bound on inner radius, or, given a margin on
the center, just a lower bound on distance to some point. -/
def RadiusCriterion (ρ : ℝ) (r : ℂ → ℂ) : Prop :=
  InnerRadiusBound ρ r ∨ (closedBall (r 0) ρ ⊆ interior patch ∧
    ∃ z ∈ r '' closedBall 0 1, ρ ≤ dist z (r 0))

class Gluing.{u} : Prop where
  estimate : ∀ (n : ℕ) {K w ρ : ℝ}, 1 ≤ K → 0 < w → 0 < ρ →
    ∃ C > (0:ℝ), ∀ {ι : Type} [Finite ι]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [DiskSpace X] [CompleteSpace X] [Nonempty X] [PureSpace X]
      {S T : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {M N : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {q : ι → ℂ → T}
      {r : ι → ℂ → ℂ} {P : ι → Port S} {Q : ι → Port T}
      {f : ι → ℂ → X} {L : ℝ≥0} {a : X},
      M.Realizes g p → N.Realizes g q → M.neg = N.neg →
      M.Bounded n → N.Bounded n → Cloth.Bounded g K →
      (∀ i, Sits w (r i) (p i) (P i)) →
      (∀ i, Sits w (r i) (q i) (Q i)) →
      (∀ i, RadiusCriterion ρ (r i)) →
      FaceLip L f → M.Fits f → N.Fits f →
      {e | M.twin e ≠ N.twin e}.ncard ≤ n →
      (∀ e, M.twin e ≠ N.twin e → dist (f e.1 (edge e.2 (1/2))) a ≤ K * L) →
      let b := fun i => f i (r i 0)
      |fee P b - fee Q b| ≤ C * (L:ℝ)^2

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
