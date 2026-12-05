module

public import OAI.Yamabe.TorusCap.FourierFiber
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Monopole.SpinSD
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Boundary.TraceDef

namespace OAI

/-!
# Cylinder model identification of the full Dirac bundles

Pure fiber linear algebra; the point of `cc`, `dd` is to conjugate
normal Clifford symbol to identity while exactly matching
physical field components in the cylindrical frame.
-/

set_option autoImplicit false
public noncomputable section

namespace Yamabe.TorusCap.Bochner
open Yamabe.Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

abbrev ConfigurationFiber := (E4 →L[ℝ] GaugeAlgebra) × Spinor

abbrev EquationFiber := (DualityComponents GaugeAlgebra × GaugeAlgebra) × Spinor

/-- Cylinder model for the dual. -/
def packEquation : EquationFiber ≃L[ℝ] BoundaryFiber :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => .mk x.1.2 (.mk x.1.1 x.2)
    invFun := fun y => ((DualityComponents.ofFun y.tan.connection, y.normal), y.tan.spinor)
    left_inv := by intro; simp
    right_inv := by
      intro y
      refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
    map_add' := by
      intro x y
      refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
    map_smul' := by
      intro x y
      refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
  }

theorem packEquation_apply (x : EquationFiber) :
    packEquation x = .mk x.1.2 (.mk x.1.1 x.2) := by rfl

private def covector (a : Fin 4 → GaugeAlgebra) : E4 →L[ℝ] GaugeAlgebra :=
  ∑ i, (E4.proj i).smulRight (a i)

private theorem covector_basis (a : Fin 4 → GaugeAlgebra) (i : Fin 4) :
    covector a (E4.basis i) = a i := by
  simp [covector]

private theorem covector_refl (g : E4 →L[ℝ] GaugeAlgebra) :
    covector (fun i => g (E4.basis i)) = g := by
  refine ContinuousLinearMap.ext fun x => ?_
  simpa [covector, -Rn.sum_smul_basis] using
    congrArg g (Rn.sum_smul_basis x)

/-- Cylinder model for the primal. -/
def packConfiguration : ConfigurationFiber ≃L[ℝ] BoundaryFiber :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => .mk (x.1 E4.e0) (.mk (fun i => x.1 (E4.basis i.succ)) x.2)
    invFun := fun y => (covector (Fin.cons y.normal y.tan.connection), y.tan.spinor)
    left_inv := by
      intro x
      have h : Fin.cons (x.1 E4.e0) (fun i => x.1 (E4.basis i.succ)) =
          (fun i => x.1 (E4.basis i)) := by
        funext i
        cases i using Fin.cases <;> simp
      simp only [BoundaryFiber.normal_mk, BoundaryFiber.tan_mk, TangentialFiber.a_mk, TangentialFiber.v_mk, h, covector_refl]
    right_inv := by intro; simp [covector_basis]
    map_add' := by
      intro x y
      refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
    map_smul' := by
      intro x y
      refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
  }

theorem packConfiguration_apply (x : ConfigurationFiber) :
    packConfiguration x = .mk (x.1 E4.e0) (.mk (fun i => x.1 (E4.basis i.succ)) x.2) := by rfl

open Yamabe.Boundary Yamabe.Sobolev

/-- Transport trace data for the primal block. -/
@[expose] def configurationTrace (m : ℕ) : Trace m ConfigurationFiber ≃L[ℝ] Trace m BoundaryFiber :=
  Modes.mapEquiv packConfiguration

/-- Transport trace data for the dual block. -/
@[expose] def equationTrace (m : ℕ) : Trace m EquationFiber ≃L[ℝ] Trace m BoundaryFiber :=
  Modes.mapEquiv packEquation

end Yamabe.TorusCap.Bochner

end

end OAI
