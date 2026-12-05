module
public import OAI.Yamabe.TorusCap.Hexagonal.Basic
public import OAI.Yamabe.TorusCap.BoundaryFieldTangential
public import OAI.Yamabe.Manifolds.ThreeTorus
public import OAI.Yamabe.NormedInstances.Basic

namespace OAI

/-! # Rebuilding a form from Hexagonal coefficients -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.TorusCap

namespace Hexagonal

lemma injective_sum_e (v : Fin 3 → ℝ) :
    ∑ i, hex v i • e i = v := by
  apply hex.injective
  rw [map_sum]
  simp_rw [map_smul, hex_e]
  funext j
  simp [Pi.single_apply]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma clm_ext {f g : (Fin 3 → ℝ) →L[ℝ] V}
    (h : ∀ i, f (e i) = g (e i)) : f = g := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← injective_sum_e x]
  simp_rw [map_sum, map_smul, h]

/-- One-form in the Hexagonal co-frame. -/
def form (a : Fin 3 → V) : (Fin 3 → ℝ) →L[ℝ] V :=
  ∑ i, ((ContinuousLinearMap.proj i).comp hex.toContinuousLinearMap).smulRight (a i)

lemma form_apply (a : Fin 3 → V) (v : Fin 3 → ℝ) :
    form a v = ∑ i, hex v i • a i := by
  rw [form, sum_apply]
  rfl

lemma form_e (a : Fin 3 → V) (i : Fin 3) :
    form a (e i) = a i := by
  simp [form_apply, hex_e, Pi.single_apply, ite_smul]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Form reconstruction varying coefficients linearly. -/
def formComp (a : Fin 3 → W →L[ℝ] V) :
    W →L[ℝ] (Fin 3 → ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.smulRightL ℝ _ _
    ((ContinuousLinearMap.proj i).comp hex.toContinuousLinearMap)).comp (a i)

lemma formComp_apply (a : Fin 3 → W →L[ℝ] V) (w : W) :
    formComp a w = form (fun i => a i w) := by
  rw [formComp, sum_apply, form]
  rfl

end Hexagonal

end Yamabe.TorusCap

end
end OAI

namespace OAI

/-! # Slice connection -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public noncomputable section
namespace Yamabe.TorusCap
open Manifolds Monopole
open scoped Yamabe.NormedInstances

def sliceConnectionLinear : TangentialFiber →L[ℝ] (Fin 3 → ℝ) →L[ℝ] GaugeAlgebra :=
  Hexagonal.formComp TangentialFiber.connectionComponent

lemma sliceConnectionLinear_e (u : TangentialFiber) (i : Fin 3) :
    sliceConnectionLinear u (Hexagonal.e i) = u.connection i := by
  rw [sliceConnectionLinear, Hexagonal.formComp_apply, Hexagonal.form_e]
  simp only [TangentialFiber.connectionComponent_apply]

/-- Connection represented by slice data. -/
@[expose] def sliceConnection (u : Tor3 → TangentialFiber) (y : Tor3) : (Fin 3 → ℝ) →L[ℝ] GaugeAlgebra :=
  sliceConnectionLinear (u y)

lemma sliceConnection_apply (u : Tor3 → TangentialFiber) (y : Tor3) (v : Fin 3 → ℝ) :
    sliceConnection u y v = ∑ i, Hexagonal.hex v i • (u y).connection i := by
  rw [sliceConnection, sliceConnectionLinear, Hexagonal.formComp_apply, Hexagonal.form_apply]
  simp only [TangentialFiber.connectionComponent_apply]

lemma sliceConnection_e (u : Tor3 → TangentialFiber) (y : Tor3) (i : Fin 3) :
    sliceConnection u y (Hexagonal.e i) = (u y).connection i :=
  sliceConnectionLinear_e _ _

end Yamabe.TorusCap

end

end OAI
