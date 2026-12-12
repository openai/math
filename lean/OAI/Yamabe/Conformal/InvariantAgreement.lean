module

public import OAI.Yamabe.Conformal.MetricTransfer
public import OAI.Yamabe.Conformal.CoordinateScalar
public import OAI.Yamabe.Conformal.CoordinateVolume
public import OAI.Yamabe.Conformal.ScalarLowerBound
import OAI.Yamabe.Conformal.Supersolutions

/-!
# Agreement of the two Yamabe invariants

Matching metric coefficients give the same volume, gradient norm, and
scalar curvature. Each metric has a counterpart, so the suprema of the
Yamabe constants agree. This also transfers conformal invariance of the
constant to Mathlib metrics.
-/

namespace OAI

public section

open scoped Manifold ContDiff

namespace Yamabe.Conformal

open Manifolds Yamabe

venue X E4
variable [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X] [CompatibleCharts (𝓡 4) X]
variable {g : SmoothMetric X} {G : Riemannian X}

theorem MetricAgreement.negNorm (h : MetricAgreement g G) :
    g.negNorm = √(negativeScalarEnergy G) := by
  rw [SmoothMetric.negNorm, negativeScalarEnergy, h.scalar, h.vol]

theorem MetricAgreement.yamabeQuotient (h : MetricAgreement g G) {u : X → ℝ} (hu : Smooth ⊤ u) :
    g.yamabeQuotient u = intrinsicQuotient G u := by
  simp only [SmoothMetric.yamabeQuotient, intrinsicQuotient, h.gradSq hu, h.scalar, h.vol]

theorem MetricAgreement.yamabeConstant (h : MetricAgreement g G) :
    g.yamabeConstant = intrinsicConstant G := by
  have eq (u : X → ℝ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ↔ Smooth ⊤ u :=
    ⟨Smooth.of_contMDiff, (·.contMDiff _ _)⟩
  simp only [SmoothMetric.yamabeConstant, intrinsicConstant, eq]
  exact iInf_congr fun u ↦ iInf_congr fun hu ↦ iInf_congr fun _ ↦ by rw [h.yamabeQuotient hu]

theorem yamabeInvariant_eq : yamabeInvariant X = intrinsicInvariant X := by
  unfold yamabeInvariant intrinsicInvariant
  apply le_antisymm
  · refine iSup_le fun g ↦ ?_
    obtain ⟨G, h⟩ := exists_matching_riemannian g
    exact le_iSup₂_of_le G h.smooth h.yamabeConstant.le
  · refine iSup₂_le fun G hG ↦ ?_
    obtain ⟨g, h⟩ := exists_matching_smoothMetric hG
    exact le_iSup_of_le g h.yamabeConstant.ge

end Yamabe.Conformal

namespace Yamabe.SmoothMetric

open Yamabe.Manifolds Yamabe.Conformal

variable {X : Type} [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The Yamabe constant depends only on the conformal class.
Here `g' = u² g` for any positive smooth u. -/
theorem yamabeConstant_conformal {g g' : SmoothMetric X}
    {u : X → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x)
    (hgg' : ∀ x v w, g'.inner x v w = (u x) ^ 2 * g.inner x v w) :
    g'.yamabeConstant = g.yamabeConstant := by
  -- Use the manifold and tangent models induced by the Mathlib atlas.
  let := spaceMathlib (𝓡 4) X
  let : Model X Yamabe.E4 := modelMathlib (𝓡 4) X
  have := plainMathlib (𝓡 4) X
  have : RegularModel X ⊤ := regMathlib (𝓡 4) X
  have : Boundaryless X := fullMathlib (𝓡 4) X
  have := matchMathlib (𝓡 4) X
  have hu' : Smooth ⊤ u := .of_contMDiff hu
  -- Compare the metrics to their counterparts.
  obtain ⟨G, h⟩ := exists_matching_riemannian g
  have h' : MetricAgreement g' (scale G u) := by
    refine ⟨smooth_scale h.smooth hu' hp, ?_⟩
    intro x y hy
    ext i j
    calc
      _ = (u ((chartAt Coord4 x).symm y)) ^ 2 * g.coeff x y i j := hgg' _ _ _
      _ = _ := by rw [h.coefficients hy]; rfl
  rw [h.yamabeConstant, h'.yamabeConstant]
  exact constant_scale h.smooth hu' hp

end Yamabe.SmoothMetric

end

end OAI
