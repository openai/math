module
public import OAI.Yamabe.TorusCap.FourierFiber
public import OAI.Yamabe.TorusCap.BoundaryFieldOps

namespace OAI

/-!
# Full boundary Hessian

Along the cut T³, add back the normal connection direction to form
the tangential operator of the augmented equations. Its Hessian block
couples divergence with negative gradient, in addition to the physical
Hessian (curl plus spin Dirac). Here divergence has sign +∑ ∇ᵢ wᵢ.
-/

public noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole Sobolev OAI.Yamabe.Boundary Manifolds
open Yamabe.Gauge (gaugeOrder)

namespace BoundaryFiber

/-- Symbol along the i-th physical axis of the boundary (skew). -/
def sym (i : Fin 3) : BoundaryFiber →L[ℝ] BoundaryFiber :=
  (ofNormal ∘L TangentialFiber.connectionComponent i ∘L tanL) +
    ofTan ∘L ((TangentialFiber.sym i ∘L tanL) - (TangentialFiber.vec i ∘L normalL))

@[simp] lemma normal_sym (i : Fin 3) (x : BoundaryFiber) :
    (sym i x).normal = x.tan.connection i := by simp [sym]

@[simp] lemma tan_sym (i : Fin 3) (x : BoundaryFiber) :
    (sym i x).tan = TangentialFiber.sym i x.tan - TangentialFiber.vec i x.normal := by simp [sym]

open ContinuousLinearMap (compL) in
/-- Linearized gauge action on the full fiber. -/
def ad : GaugeAlgebra →L[ℝ] BoundaryFiber →L[ℝ] BoundaryFiber :=
  (compL ℝ BoundaryFiber GaugeAlgebra BoundaryFiber ofNormal ∘L
    (GaugeAlgebra.bracket.flip ∘L normalL).flip) +
  (compL ℝ BoundaryFiber TangentialFiber BoundaryFiber ofTan ∘L
    (TangentialFiber.adjoint.flip ∘L tanL).flip)

@[simp] lemma normal_ad (a : GaugeAlgebra) (x : BoundaryFiber) :
    (ad a x).normal = GaugeAlgebra.bracket a x.normal := by simp [ad]

@[simp] lemma tan_ad (a : GaugeAlgebra) (x : BoundaryFiber) :
    (ad a x).tan = TangentialFiber.adjoint a x.tan := by simp [ad]

/-- Covariant derivative at the axial reference. -/
@[expose] def nabla (t : TorusAngles) (i : Fin 3) (u : Tor3 → BoundaryFiber) (y : Tor3) : BoundaryFiber :=
  sliceDerivative i u y + ad ((flatReference t).connection i) (u y)

/-- Augmented tangential Hessian at the axial reference. -/
@[expose] def boundaryHessian (t : TorusAngles) (u : Tor3 → BoundaryFiber) (y : Tor3) : BoundaryFiber :=
  ∑ i, sym i (nabla t i u y)

end BoundaryFiber

/-- Full trace space. -/
abbrev FullTrace := Trace (gaugeOrder + 1) BoundaryFiber

namespace FullTrace

@[expose] def normal : FullTrace →L[ℝ] Trace (gaugeOrder + 1) GaugeAlgebra :=
  Modes.map BoundaryFiber.normalL

@[expose] def tan : FullTrace →L[ℝ] TangentialTrace :=
  TangentialTrace.coeTrace.symm.toContinuousLinearMap ∘L Modes.map BoundaryFiber.tanL

@[expose] def ofNormal : Trace (gaugeOrder + 1) GaugeAlgebra →L[ℝ] FullTrace :=
  Modes.map BoundaryFiber.ofNormal

@[expose] def ofTan : TangentialTrace →L[ℝ] FullTrace :=
  Modes.map BoundaryFiber.ofTan ∘L TangentialTrace.coeTrace.toContinuousLinearMap

@[expose] def reflect : FullTrace →L[ℝ] FullTrace :=
  Modes.map BoundaryFiber.reflect

end FullTrace

namespace TangentialTrace

@[expose] def IsGrad (t : TorusAngles) (L : Trace (gaugeOrder + 2) GaugeAlgebra →L[ℝ] TangentialTrace) : Prop :=
  ∀ ξ y, (∀ i, (L ξ y).connection i =
    sliceDerivative i ξ.eval y + GaugeAlgebra.bracket ((flatReference t).connection i) (ξ.eval y)) ∧
    (L ξ y).spinor = 0

/-- Covariant gradient at the reference on the trace torus; see
`TangentialTrace.grad_a` and `TangentialTrace.grad_v`. -/
def grad (t : TorusAngles) : Trace (gaugeOrder + 2) GaugeAlgebra →L[ℝ] TangentialTrace :=
  Classical.epsilon (IsGrad t)

lemma isGrad_grad_of_exists (t : TorusAngles) (h : ∃ L, IsGrad t L) : IsGrad t (grad t) :=
  Classical.epsilon_spec h

end TangentialTrace

end Yamabe.TorusCap

end

end OAI
