module

public import OAI.Yamabe.TorusCap.BoundaryFieldOps
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OAI

/-!
# Boundary fluxes on the hexagonal torus

We track Chern–Simons separately at each node and one scalar boundary term
from the spinor energy identity. Orientation is out of the exterior piece,
so in transmission estimates the cap terms must be subtracted.

Inputs are full traces in the periodic frame; in particular the
Chern–Simons reference is zero throughout this file.
-/

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Flux

open Manifolds Monopole MeasureTheory
open scoped RealInnerProductSpace

/-- Frame Chern–Simons density without background subtraction,
normalized for the node characteristic form `2⟨F∧F⟩`. -/
def chargeD (u : TangentialTrace) (i : Node) (y : Tor3) : ℝ :=
  2 * (∑ j, ⟪GaugeAlgebra.node i ((boundaryHessian 0 u y).connection j), GaugeAlgebra.node i ((u y).connection j)⟫)
  + 4 * ⟪GaugeAlgebra.node i (GaugeAlgebra.bracket ((u y).connection 0) ((u y).connection 1)), GaugeAlgebra.node i ((u y).connection 2)⟫

/-- Chern–Simons flux. -/
def charge (u : TangentialTrace) (i : Node) : ℝ :=
  ∫ y, chargeD u i y

/-- Nonlinear tangential Dirac operator. -/
def dirac (u : TangentialTrace) (y : Tor3) : Spinor :=
  (∑ j, TangentialFiber.sym j (sliceDerivative j u y + TangentialFiber.adjoint ((u y).connection j) (u y))).spinor

/-- Dirac energy flux. -/
def spin (u : TangentialTrace) : ℝ :=
  ∫ y, ⟪dirac u y, (u y).spinor⟫

/-- Flux control with tolerance `η`; `u` exterior, `v` cap. With exterior trace
tests only, use `v = 0`. Also records harmless pointwise spinor bounds. -/
structure EnergyBoundsAt (η : ℝ) (u v : TangentialTrace) : Prop where
  charge_le (i : Node) : charge v i ≤ charge u i
  spin_le : spin v - spin u ≤ η * ∑ i, (charge u i - charge v i)
  small (y : Tor3) : ‖(u y).spinor‖ ≤ 1
  small_cap (y : Tor3) : ‖(v y).spinor‖ ≤ 1

@[simp] theorem charge_zero (i : Node) : charge 0 i = 0 := by
  simp [charge, chargeD]

@[simp] theorem spin_zero : spin 0 = 0 := by
  simp [spin]

end Yamabe.TorusCap.Flux

end

end

end OAI
