module

public import OAI.Yamabe.TorusCap.ComplexAdjoint.Complex
public import OAI.Yamabe.TorusCap.LowModes.Labels
public import OAI.Yamabe.Monopole.SpinorSpace

/-!
Resonant boundary modes split into axial, complex transverse and spinor components at the
basepoint.
-/

namespace OAI

public noncomputable section

namespace Yamabe.TorusCap.LowModes
open Yamabe.Monopole

/-- Axial component of a soft mode at the basepoint. -/
abbrev axialSpace (t : TorusAngles) : Submodule ℝ GaugeAlgebra := CentralizerAlgebra t.roots

/-- Complex transverse component of a soft mode at the basepoint. -/
def transverseSpace (t : TorusAngles) : Submodule ℝ ComplexAdjoint where
  carrier := {z | ∀ a ∉ axes t, ComplexAdjoint.root a z = 0}
  zero_mem' _ _ := map_zero _
  add_mem' h h' a ha := by rw [map_add, h a ha, h' a ha, add_zero]
  smul_mem' r z h a ha := by rw [ComplexAdjoint.root_real_smul, h a ha, smul_zero]

theorem mem_transverseSpace {t : TorusAngles} {z : ComplexAdjoint} :
    z ∈ transverseSpace t ↔ ∀ a ∉ axes t, ComplexAdjoint.root a z = 0 := Iff.rfl

/-- Spinor component of a soft mode at the basepoint. -/
def spinorSpace (t : TorusAngles) : Submodule ℝ Spinor where
  carrier := {w | ∀ j ∉ t.res, w j = 0}
  zero_mem' _ _ := Spinor.zero_apply _
  add_mem' h h' j hj := by rw [Spinor.add_apply, h j hj, h' j hj, add_zero]
  smul_mem' r w h j hj := by rw [Spinor.smul_real_apply, h j hj, mul_zero]

theorem mem_spinorSpace {t : TorusAngles} {w : Spinor} :
    w ∈ spinorSpace t ↔ ∀ j ∉ t.res, w j = 0 := Iff.rfl

theorem subsingleton_spinorSpace {t : TorusAngles} (h : t.res = ∅) : Subsingleton
    (spinorSpace t) := by
  constructor
  intro w w'
  ext j
  have hj : j ∉ t.res := by simp [h]
  rw [mem_spinorSpace.mp w.2 _ hj, mem_spinorSpace.mp w'.2 _ hj]

/-- Low-mode basepoint values. -/
abbrev ModeCoordinates (t : TorusAngles) := axialSpace t × transverseSpace t × spinorSpace t

end Yamabe.TorusCap.LowModes

end

end OAI
