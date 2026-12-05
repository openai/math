module

public import OAI.Yamabe.Dirac.LeviCivitaDef
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Dirac.CurvatureKernel
import OAI.Yamabe.Manifolds.LaplacianIntegrals

namespace OAI

/-!
# Dirac kernel on a closed manifold

Combine the Bochner argument and the integral identity for the Laplacian.
-/

set_option autoImplicit false
public section
namespace Yamabe.Dirac.CliffordAction

open Kernel
open Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X F

variable [CompactSpace X] [Boundaryless X]
variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

theorem bochner {rot : K →G (E ≃L[ℝ] E)} (r : CliffordAction rot S T) {θ : Solder X E}
    {P : Bundle X K} {A : Connection X K} {u : X → S}
    (hP : P.Regular ⊤)
    (hθ : Solder.Regular (P.push rot) ⊤ θ)
    (hA : P.SmoothConnection ⊤ A)
    (hlc : LeviCivitaCompatible rot θ P A)
    (hu : (P.push r.ρ).SmoothSection 2 u)
    (hD : r.operator θ P A u = 0)
    (hR : ∀ x, 0 ≤ r.g (u x)
      (r.curvatureTerm (Alternating.pull (θ x).inverse (P.curvature A x)) (u x))) :
    (P.push r.ρ).covariantDerivative (Connection.push r.ρ A) u = 0 ∧
      ∀ x, r.g (u x) (r.curvatureTerm (Alternating.pull (θ x).inverse (P.curvature A x)) (u x)) = 0 :=
  bochner_lap r hP hθ hA hlc hu hD hR
    (integral_laplacian_eq_zero (metric_one r hθ) (sm_sq r hu)).le

end Yamabe.Dirac.CliffordAction

end
end OAI

/-! On a closed manifold a harmonic spinor is parallel if its curvature correction is pointwise nonnegative. -/
