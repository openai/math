module

public import OAI.Yamabe.FourSphere
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Yamabe invariant of a smooth four-manifold

We contract the Ricci tensor in the preferred charts of a Mathlib manifold and
specify the volume by its density in each chart. The Yamabe constant is the
infimum of the quotient over smooth positive functions. Its supremum over
smooth metrics is the Yamabe invariant.
-/

namespace OAI

@[expose] public section
noncomputable section

open scoped Manifold ContDiff
open MeasureTheory

namespace Yamabe

variable (X : Type) [TopologicalSpace X] [ChartedSpace Coord4 X]
  [IsManifold (𝓡 4) ∞ X]

/-- Mathlib smooth Riemannian metric on a four-manifold. -/
abbrev SmoothMetric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ Coord4 (TangentSpace (𝓡 4) (M := X))

variable {X}

namespace SmoothMetric

/-- Standard coordinate vector. -/
def e (i : Fin 4) : Coord4 := EuclideanSpace.single i 1

/-- A four-by-four real matrix. -/
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

/-- Metric components in a chart. Evaluate at `y` in its target. -/
def coeff (g : SmoothMetric X) (x : X) (y : Coord4) : Mat :=
  let ψ := (chartAt Coord4 x).symm
  let dψ := mfderiv (𝓡 4) (𝓡 4) ψ y
  Matrix.of fun i j ↦ g.inner (ψ y) (dψ (e i)) (dψ (e j))

/-- Coordinate derivative ∂ᵢ f. -/
def partialCoord (i : Fin 4) (f : Coord4 → ℝ) (y : Coord4) : ℝ :=
  fderiv ℝ f y (e i)

/-- Christoffel symbol Γᵏᵢⱼ of metric with coefficients h. -/
def christoffel (h : Coord4 → Mat) (k i j : Fin 4) (y : Coord4) : ℝ :=
  ∑ l, (h y)⁻¹ k l *
    (partialCoord i (fun z ↦ h z l j) y +
     partialCoord j (fun z ↦ h z i l) y -
     partialCoord l (fun z ↦ h z i j) y) / 2

/-- Ricci component trace(w ↦ R(w, ∂ᵢ)∂ⱼ) in coordinates. -/
def ricci (h : Coord4 → Mat) (i j : Fin 4) (y : Coord4) : ℝ :=
  let Γ := christoffel h
  ∑ k, (partialCoord k (Γ k i j) y - partialCoord i (Γ k k j) y +
         ∑ l, (Γ k k l y * Γ l i j y - Γ k i l y * Γ l k j y))

/-- Scalar curvature (round sphere positive). -/
def scalarCurvature (g : SmoothMetric X) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let h := g.coeff x
  ∑ i, ∑ j, (h y)⁻¹ i j * ricci h i j y

/-- |du|². -/
def gradSq (g : SmoothMetric X) (u : X → ℝ) (x : X) : ℝ :=
  let y := chartAt Coord4 x x
  let f := u ∘ (chartAt Coord4 x).symm
  ∑ i, ∑ j, (g.coeff x y)⁻¹ i j * partialCoord i f y * partialCoord j f y

variable [MeasurableSpace X]

/-- A measure is the volume measure if its coordinate expression in each
chart is sqrt(det g) times Lebesgue measure. -/
def IsVolume (g : SmoothMetric X) (μ : Measure X) : Prop :=
  ∀ (x : X) (s : Set Coord4), MeasurableSet s → s ⊆ (chartAt Coord4 x).target →
    μ ((chartAt Coord4 x).symm '' s) =
      ∫⁻ y in s, ENNReal.ofReal (Real.sqrt (g.coeff x y).det)

/-- Volume measure (when volume exists and is unique). -/
def vol (g : SmoothMetric X) : Measure X :=
  Classical.epsilon g.IsVolume

/-- ‖R⁻‖₂. -/
def negNorm (g : SmoothMetric X) : ℝ :=
  Real.sqrt (∫ x, (max (-g.scalarCurvature x) 0) ^ 2 ∂g.vol)

/-- Four-dimensional Yamabe quotient, to be evaluated on smooth positive u. -/
def yamabeQuotient (g : SmoothMetric X) (u : X → ℝ) : ℝ :=
  (∫ x, 6 * g.gradSq u x + g.scalarCurvature x * (u x) ^ 2 ∂g.vol) /
    Real.sqrt (∫ x, (u x) ^ 4 ∂g.vol)

/-- Infimum of Yamabe quotient on smooth positive functions. -/
def yamabeConstant (g : SmoothMetric X) : EReal :=
  ⨅ (u : X → ℝ) (_ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (_ : ∀ x, 0 < u x), (g.yamabeQuotient u : EReal)

end SmoothMetric

variable (X) [MeasurableSpace X]

/-- Smooth Yamabe invariant `Y(X)`. As usual the outer sup ranges over all
smooth metrics (all representatives, rather than picking one per conformal class).
Using extended reals to formulate bounds without requiring a priori finiteness. -/
def yamabeInvariant : EReal :=
  ⨆ g : SmoothMetric X, g.yamabeConstant

/-- The uniform curvature and Yamabe bounds asserted with a given c.
Used with Borel measurable spaces; the volume assertion here just makes
well-definedness explicit. -/
def YamabeBounds (c : ℝ) : Prop :=
  (∀ g : SmoothMetric X, (∃! μ, g.IsVolume μ) ∧ c ≤ g.negNorm) ∧
    ((-8 * Real.sqrt 2 * Real.pi : ℝ) : EReal) ≤ yamabeInvariant X ∧
    yamabeInvariant X ≤ ((-c : ℝ) : EReal)

end Yamabe

end

end

end OAI
