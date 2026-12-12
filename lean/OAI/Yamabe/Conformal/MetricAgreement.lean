module

public import OAI.Yamabe.Invariant
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.AtlasMathlib
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric

/-!
# Agreement of Riemannian metrics in charts

A Mathlib smooth metric agrees with a Riemannian metric carried by the
tangent bundle when the latter is smooth and both have the same coefficient
matrix in every preferred chart.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Conformal

open Manifolds Yamabe
open scoped Manifold ContDiff

open SmoothMetric

/-- Matrix of a bilinear form. -/
def coefficientMatrix (b : Gram Coord4) : Mat := Matrix.of fun i j ↦ b (e i) (e j)

section
variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4]
  [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X]

/-- The intrinsic metric is smooth and the coefficient matrices agree in every chart. -/
structure MetricAgreement (g : SmoothMetric X) (G : Riemannian X) : Prop where
  smooth : G.SmoothMetric ⊤
  coefficients {x : X} {y : Coord4} (hy : y ∈ (chartAt Coord4 x).target) :
    g.coeff x y = coefficientMatrix (G.pull (chartAt Coord4 x).symm y)

end

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [CompatibleCharts 𝓘(ℝ, E) X]

theorem localInverse_chart {x z : X} (hz : z ∈ (chartAt E x).source) :
    LocalInverseAt ⊤ (chartAt E x) (chartAt E x).symm z := by
  let c := chartAt E x
  refine ⟨?_, ?_, c.eventually_left_inverse hz,
    c.eventually_right_inverse (c.map_source hz)⟩
  · apply SmoothAt.of_eventually_contMDiffAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
    exact (c.open_source.eventually_mem hz).mono fun _ hy ↦
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
  · apply SmoothAt.of_eventually_contMDiffAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E))
    exact (c.open_target.eventually_mem (c.map_source hz)).mono fun _ hy ↦
      contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hy)

theorem localInverse_chart_symm {x : X} {y : E} (hy : y ∈ (chartAt E x).target) :
    LocalInverseAt ⊤ (chartAt E x).symm (chartAt E x) y := by
  simpa only [(chartAt E x).right_inv hy] using
    (localInverse_chart ((chartAt E x).map_target hy)).symm

end Yamabe.Conformal

end

end

end OAI
