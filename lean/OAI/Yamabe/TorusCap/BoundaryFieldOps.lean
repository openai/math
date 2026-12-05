module
public import OAI.Yamabe.TorusCap.BoundaryFieldSliceData
public import OAI.Yamabe.TorusCap.BoundaryFieldReference
public import OAI.Yamabe.TorusCap.BoundaryFieldFiber

namespace OAI

/-! Differential operators on the boundary. -/

@[expose] public section
noncomputable section
namespace Yamabe.TorusCap

open Yamabe Monopole Manifolds

/-- Tangential covariant derivative at the axial reference. -/
def nablaTangentialFiber (t : TorusAngles) (i : Fin 3) (u : Tor3 → TangentialFiber) (y : Tor3) :
    TangentialFiber :=
  sliceDerivative i u y + TangentialFiber.adjoint ((flatReference t).connection i) (u y)

/-- Boundary Hessian at the reference: curl and Dirac. -/
def boundaryHessian (t : TorusAngles) (u : Tor3 → TangentialFiber) (y : Tor3) : TangentialFiber :=
  ∑ i, TangentialFiber.sym i (nablaTangentialFiber t i u y)

def boundaryDiv (t : TorusAngles) (u : Tor3 → TangentialFiber) (y : Tor3) : GaugeAlgebra :=
  ∑ i, (nablaTangentialFiber t i u y).connection i

/-- Coulomb at the reference. Linear condition on centered inputs. -/
def Coulomb (t : TorusAngles) (u : Tor3 → TangentialFiber) : Prop :=
  ∀ y, boundaryDiv t u y = 0

def Parallel (t : TorusAngles) (u : Tor3 → TangentialFiber) : Prop :=
  ∀ i y, nablaTangentialFiber t i u y = 0

/-- Flat tangential connection, zero spinor. Absolute input. -/
def Flat (u : Tor3 → TangentialFiber) : Prop :=
  (∀ y, (u y).spinor = 0) ∧
  ∀ i j y, (sliceDerivative i u y).connection j - (sliceDerivative j u y).connection i +
    GaugeAlgebra.bracket ((u y).connection i) ((u y).connection j) = 0

end Yamabe.TorusCap

end

end

end OAI
