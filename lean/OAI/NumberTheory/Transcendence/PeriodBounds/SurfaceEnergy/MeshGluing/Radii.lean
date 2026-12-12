module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.GluingData
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Distances

/-!
# Radius conventions (*Arithmetic estimates* C.14)

For a hole in the middle of its triangle (`δ` margin for
the center in standard right-triangle coordinates), a lower
bound on its relative radius suffices for the inner-ball
hypothesis. Even infinitesimal comparison of radii.

Here δ, d, η are any positive constants; reference length metrized
as with Textiles, at scale one. `d` is the inner sandwich constant:
a unit disk of a comparison chart contains the ball of reference
radius d. `η` the relative lower bound (e.g., c/A).

Also calibration for the lens convention: transfer a
FieldRecovery lens if switching between references. In particular can
pass to and from the standard tread.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

/-- Tile `t` gives the comparison chart; its radius is `b` in its coordinates.
(Think of `b` as unit length there.) `P` is the sampling disk. -/
structure Iris : Prop where
  inner (n : ℕ) {K B δ d η : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ)
      (hd : 0 < d) (hη : 0 < η) :
    ∃ ρ > 0, ∀
      {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {ι : Type} [Finite ι] {M : Mesh ι} {p : ι → ℂ → S} {g : Cloth ι}
      {w : ℝ} {r : ℂ → ℂ} {i : ι} {P : Port S}
      (t : Tile S) (b : ℝ),
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K → Gauge p dist B →
      0 ≤ w → Sits w r (p i) P → closedBall (r 0) δ ⊆ interior patch →
      t 0 = P.center → 0 < b → closedBall 0 b ⊆ t.source →
      closedBall (t 0) d ⊆ t '' closedBall 0 b →
      ((t = P.tile ∧ η * b ≤ P.radius) ∨
        η * b ≤ ‖deriv (t.symm ∘ P.tile) 0‖ * P.radius) →
      InnerRadiusBound ρ r

  lenses {S : Type} (e m : MetricSpace S)
      [c : @ChartedSpace ℂ _ S m.toUniformSpace.toTopologicalSpace]
      (h : m.toUniformSpace.toTopologicalSpace = e.toUniformSpace.toTopologicalSpace)
      {B : ℝ} (hB : 1 ≤ B)
      (h₁ : ∀ x y, m.dist x y ≤ B * e.dist x y)
      (h₂ : ∀ x y, e.dist x y ≤ B * m.dist x y)
      {A a b : ℝ} {t : @Tile S _ c} (l : @FieldRecovery.Lens S m c A a t b) :
    @FieldRecovery.Lens S (@MetricSpace.replaceTopology S
      m.toUniformSpace.toTopologicalSpace e h) c (A * B) a t b

  /-- Shrinking width (e.g., to common positive width). -/
  shrink {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {w w' : ℝ} {r : ℂ → ℂ} {p : ℂ → S} {P : Port S}
      (hs : Sits w r p P) (h : w' ≤ w) :
    Sits w' r p P

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
