module

public import OAI.Yamabe.ComplexStructures
public import OAI.Yamabe.Monopole.AdjointPolarization
public import OAI.Yamabe.Monopole.SpinorPolarization
public import OAI.Yamabe.TorusCap.LowModes.Flag

/-!
The adjoint structure acts separately on both transverse components. Projection to
discarded roots and weights preserves their induced complex structures.
-/

namespace OAI

public noncomputable section
namespace Yamabe.TorusCap
open Monopole

/-! ## LowModes modes -/

/-- On `CentralizerAlgebra s`, the Lie algebra with root planes indexed by `s`. -/
def centralizerStructure (s : Finset (Fin 3)) : ComplexStructure (CentralizerAlgebra s) :=
  ComplexStructure.restrict ⟨GaugeAlgebra.referenceStructure, GaugeAlgebra.referenceStructure_referenceStructure⟩ _ fun _ => GaugeAlgebra.referenceStructure_mem

theorem coe_centralizerStructure (s : Finset (Fin 3)) (x : CentralizerAlgebra s) :
    (centralizerStructure s x : GaugeAlgebra) = GaugeAlgebra.referenceStructure x := by
  rw [centralizerStructure, ComplexStructure.coe_restrict]

abbrev axialStructure (t : TorusAngles) : ComplexStructure (LowModes.axialSpace t) :=
    centralizerStructure t.roots

theorem coe_axialStructure (t : TorusAngles) (x : LowModes.axialSpace t) :
    (axialStructure t x : GaugeAlgebra) = GaugeAlgebra.referenceStructure x :=
  coe_centralizerStructure ..

/-- Complexification (not multiplication by i). -/
def complexifiedStructure : ComplexStructure ComplexAdjoint :=
  let j : ComplexStructure GaugeAlgebra := ⟨GaugeAlgebra.referenceStructure, GaugeAlgebra.referenceStructure_referenceStructure⟩
  (j.prod j).map ComplexAdjoint.mkL

theorem complexifiedStructure_mk (x y : GaugeAlgebra) :
    complexifiedStructure (ComplexAdjoint.mk x y) = ComplexAdjoint.mk (GaugeAlgebra.referenceStructure x) (GaugeAlgebra.referenceStructure y) := by
  simp [complexifiedStructure, ComplexStructure.map_apply, ComplexAdjoint.mkL_symm_apply, ComplexAdjoint.mkL_apply]

theorem root_complexifiedStructure (a : Axis) (z : ComplexAdjoint) :
    ComplexAdjoint.root a (complexifiedStructure z) = a.polarizationFactor * ComplexAdjoint.root a.polarizationAxis z := by
  rw [← ComplexAdjoint.mk_eta z, complexifiedStructure_mk, ComplexAdjoint.root_mk, ComplexAdjoint.root_mk, GaugeAlgebra.root_referenceStructure, GaugeAlgebra.root_referenceStructure,
    mul_add, mul_left_comm Complex.I a.polarizationFactor]

def transverseStructure (t : TorusAngles) : ComplexStructure (LowModes.transverseSpace t) :=
  complexifiedStructure.restrict _ fun z hz => LowModes.mem_transverseSpace.mpr fun a ha => by
    have hj : a.polarizationAxis ∉ LowModes.axes t := by simpa [LowModes.mem_axes] using ha
    rw [root_complexifiedStructure, LowModes.mem_transverseSpace.mp hz _ hj, mul_zero]

theorem coe_transverseStructure (t : TorusAngles) (z : LowModes.transverseSpace t) :
    (transverseStructure t z : ComplexAdjoint) = complexifiedStructure z :=
  ComplexStructure.coe_restrict ..

def spinorStructure (t : TorusAngles) : ComplexStructure (LowModes.spinorSpace t) :=
  ComplexStructure.restrict ⟨Spinor.referenceStructure, Spinor.referenceStructure_referenceStructure⟩ _ fun w hw =>
    LowModes.mem_spinorSpace.mpr fun j hj => by
      change Spinor.referenceStructure w j = 0
      rw [Spinor.referenceStructure_apply, LowModes.mem_spinorSpace.mp hw j hj, mul_zero]

theorem coe_spinorStructure (t : TorusAngles) (w : LowModes.spinorSpace t) :
    (spinorStructure t w : Spinor) = Spinor.referenceStructure w := by
  rw [spinorStructure, ComplexStructure.coe_restrict]

/-! ## Discarded coordinates for flag tests -/

open LowModes Chambers

private theorem polarizationAxis_lowerAxis (t : TorusAngles) (i : Fin 3) :
    (lowerAxis t i).polarizationAxis = lowerAxis t i := by
  unfold lowerAxis
  split <;> simp

private def complexStructureMul (z : ℂ) (h : z ^ 2 = -1) : ComplexStructure ℂ where
  toCLM := ContinuousLinearMap.mul ℝ ℂ z
  sq x := show z * (z * x) = -x by rw [← mul_assoc, ← pow_two, h, neg_one_mul]

def discardedRootStructure (t : TorusAngles) : ComplexStructure (LowTransverse t) :=
  ComplexStructure.pi fun i => complexStructureMul (lowerAxis t i).polarizationFactor
    (by unfold lowerAxis; split <;> simp)

theorem discardedRootStructure_apply (t : TorusAngles) (v : LowTransverse t) (i : t.roots) :
    discardedRootStructure t v i = (lowerAxis t i).polarizationFactor * v i := by
  rw [discardedRootStructure, ComplexStructure.pi_apply]
  rfl

def weightStructure (w : Weight) : ComplexStructure ℂ :=
  complexStructureMul w.polarizationFactor w.polarizationFactor_sq

theorem weightStructure_apply (w : Weight) (x : ℂ) :
    weightStructure w x = w.polarizationFactor * x := by rfl

@[expose] def discardedSpinorStructure (c : Chamber) (t : TorusAngles) : ComplexStructure (LowSpinor c t) :=
  ComplexStructure.pi fun j => weightStructure j

theorem discardedSpinorStructure_apply (c : Chamber) (t : TorusAngles) (v : LowSpinor c t)
    (j : ↥(t.res \ c.plus t)) :
    discardedSpinorStructure c t v j = j.val.polarizationFactor * v j := by
  rw [discardedSpinorStructure, ComplexStructure.pi_apply, weightStructure_apply]

@[simp] theorem LowModes.zLow_transverseStructure (t : TorusAngles) (z : transverseSpace t) :
    zLow t (transverseStructure t z) = discardedRootStructure t (zLow t z) := by
  funext i
  rw [zLow_apply, coe_transverseStructure, root_complexifiedStructure, polarizationAxis_lowerAxis, discardedRootStructure_apply, zLow_apply]

@[simp] theorem LowModes.wLow_spinorStructure (c : Chamber) (t : TorusAngles) (w : spinorSpace t) :
    wLow c t (spinorStructure t w) = discardedSpinorStructure c t (wLow c t w) := by
  funext j
  rw [wLow_apply, coe_spinorStructure, Spinor.referenceStructure_apply, discardedSpinorStructure_apply, wLow_apply]

@[simp] theorem LowModes.zLift_discardedRootStructure (t : TorusAngles) (v : LowTransverse t) :
    transverseLift t (discardedRootStructure t v) = transverseStructure t (transverseLift t v) := by
  apply Subtype.ext
  apply ComplexAdjoint.ext
  intro a
  rw [coe_transverseStructure, root_complexifiedStructure]
  by_cases h : a ∈ lows t
  · obtain ⟨i, hi, rfl⟩ := mem_lows.mp h
    rw [root_transverseLift t _ ⟨i, hi⟩, discardedRootStructure_apply, polarizationAxis_lowerAxis, root_transverseLift t _ ⟨i, hi⟩]
  · have hj : a.polarizationAxis ∉ lows t := by
      intro hm
      obtain ⟨i, hi, he⟩ := mem_lows.mp hm
      apply h
      rw [← Axis.polarizationAxis_polarizationAxis a, ← he, polarizationAxis_lowerAxis]
      exact mem_lows.mpr ⟨_, hi, rfl⟩
    rw [root_transverseLift_zero _ h, root_transverseLift_zero _ hj, mul_zero]

@[simp] theorem LowModes.wLift_discardedSpinorStructure (c : Chamber) (t : TorusAngles) (v : LowSpinor c t) :
    spinorLift c t (discardedSpinorStructure c t v) = spinorStructure t (spinorLift c t v) := by
  apply Subtype.ext
  apply Spinor.ext
  intro j
  rw [coe_spinorStructure, Spinor.referenceStructure_apply, spinorLift_apply, spinorLift_apply]
  split
  · rw [discardedSpinorStructure_apply]
  · rw [mul_zero]

theorem LowModes.rejZ_transverseStructure (t : TorusAngles) (z : transverseSpace t) : rejZ t
    (transverseStructure t z) = transverseStructure t (rejZ t z) := by
  rw [rejZ_apply, zLow_transverseStructure, zLift_discardedRootStructure, rejZ_apply]

theorem LowModes.rejW_spinorStructure (c : Chamber) (t : TorusAngles) (w : spinorSpace t) :
    rejW c t (spinorStructure t w) = spinorStructure t (rejW c t w) := by
  rw [rejW_apply, wLow_spinorStructure, wLift_discardedSpinorStructure, rejW_apply]

end Yamabe.TorusCap

end

end OAI
