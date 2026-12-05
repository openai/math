module
public import OAI.Yamabe.TorusCap.FourierBase
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OAI

/-!
# Boundary spectral projections

Intrinsic definitions via the pointwise eigenproblem. For properties and
center-motion see `OAI.Yamabe.TorusCap.FullTrace.Identities`.
-/

namespace Yamabe.TorusCap
public noncomputable section

open Yamabe Monopole Manifolds
open scoped RealInnerProductSpace

/-- Hilbert orthogonal projection to the closed linear span. -/
@[expose] def closedSpanProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Set E) : E →L[ℝ] E :=
  (Submodule.span ℝ s).topologicalClosure.starProjection

namespace TangentialTrace

/-- Spectral component of centered physical trace splitting. -/
inductive SpectralComponent
  | positive | negative | longitudinal | low
deriving DecidableEq

/-- Spectral projection of the physical boundary Hessian (Sobolev orthogonal).
This is the method-of-definition; it will also be L² orthogonal and realized
as a multiplier with explicit finite spectral projections in Hartley blocks. -/
@[expose] def spectral (t : TorusAngles) (s : Set ℝ) : TangentialTrace →L[ℝ] TangentialTrace :=
  closedSpanProjection {u : TangentialTrace | ∃ μ ∈ s, ∀ y, boundaryHessian t u y = μ • u y}

/-- Parallel projection. -/
@[expose] def parallelProjection (t : TorusAngles) : TangentialTrace →L[ℝ] TangentialTrace :=
  closedSpanProjection {u : TangentialTrace | Parallel t u}

def projection (t : TorusAngles) : SpectralComponent → TangentialTrace →L[ℝ] TangentialTrace
  | .positive => spectral t (Set.Ioi 0)
  | .negative => spectral t (Set.Iio 0)
  | .low => parallelProjection t
  | .longitudinal => spectral t {0} - parallelProjection t

lemma projection_pos_def (t : TorusAngles) : projection t .positive = spectral t (Set.Ioi 0) := by rfl
lemma projection_neg_def (t : TorusAngles) : projection t .negative = spectral t (Set.Iio 0) := by rfl
lemma projection_lowMode_def (t : TorusAngles) : projection t .low = parallelProjection t := by rfl
lemma projection_longitudinal_def (t : TorusAngles) : projection t .longitudinal = spectral t
    {0} - parallelProjection t := by rfl

@[expose] def energyB (t : TorusAngles) (u v : TangentialTrace) : ℝ :=
  ∫ y, ⟪boundaryHessian t u y, v y⟫

end TangentialTrace

namespace FullTrace

/-- Spectral projection for full (gauge-augmented) boundary operator. -/
@[expose] def spectral (t : TorusAngles) (s : Set ℝ) : FullTrace →L[ℝ] FullTrace :=
  closedSpanProjection
    {u : FullTrace | ∃ μ ∈ s, ∀ y, BoundaryFiber.boundaryHessian t u.eval y = μ • u.eval y}

def plus (t : TorusAngles) := spectral t (Set.Ioi 0)
def minus (t : TorusAngles) := spectral t (Set.Iio 0)
def lowMode (t : TorusAngles) := spectral t {0}

lemma plus_def (t : TorusAngles) : plus t = spectral t (Set.Ioi 0) := by rfl
lemma minus_def (t : TorusAngles) : minus t = spectral t (Set.Iio 0) := by rfl
lemma lowMode_def (t : TorusAngles) : lowMode t = spectral t {0} := by rfl

end FullTrace

end
end Yamabe.TorusCap

end OAI
