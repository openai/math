module

public import OAI.Yamabe.TorusCap.LowModes.CentralizerRepresentation
public import OAI.Yamabe.TorusCap.LowModes.LowRepresentation
import OAI.Yamabe.Monopole.TorusMatter

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Chambers LowModes

private theorem tchar_z (g : CentralizerGroup ∅) (a : Axis) (z : ComplexAdjoint) :
    ComplexAdjoint.root a (ComplexAdjoint.gauge g.val z) = (a.tchar g : ℂ) * ComplexAdjoint.root a z := by
  obtain ⟨d,rfl⟩ := CentralizerGroup.diag_surjective g
  rw [CentralizerGroup.val_diag, ComplexAdjoint.root_gauge_gauge, Axis.tchar_diag]

private theorem tchar_w (g : CentralizerGroup ∅) (j : Weight) (w : Spinor) :
    Spinor.gauge g.val w j = (j.tchar g : ℂ) * w j := by
  obtain ⟨d,rfl⟩ := CentralizerGroup.diag_surjective g
  rw [CentralizerGroup.val_diag, Spinor.gauge_gauge, Weight.tchar_diag]

public theorem zLow_gauge (t : TorusAngles) (g : CentralizerGroup ∅) (z : ComplexAdjoint) :
    zLow t (ComplexAdjoint.gauge g.val z) = (lowTransverseRepresentation t).lin g (zLow t z) := by
  funext i
  rw [zLow_apply, tchar_z, lowTransverseRepresentation, diagonalRepresentation_lin, zLow_apply]

public theorem zLow_equiv (t : TorusAngles) (g : CentralizerGroup ∅) (z : transverseSpace t) :
    zLow t ((transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) z) =
      (lowTransverseRepresentation t).lin g (zLow t z) := by
  rw [transverseRepresentation_coe, CentralizerGroup.val_incl, zLow_gauge]

public theorem zLift_equiv (t : TorusAngles) (g : CentralizerGroup ∅) (v : LowTransverse t) :
    transverseLift t ((lowTransverseRepresentation t).lin g v) =
      (transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (transverseLift t v) := by
  apply Subtype.ext
  rw [transverseRepresentation_coe, CentralizerGroup.val_incl]
  apply ComplexAdjoint.ext; intro a
  rw [tchar_z]
  by_cases ha : a ∈ lows t
  · obtain ⟨i,hi,rfl⟩ := mem_lows.mp ha
    rw [root_transverseLift t _ ⟨i,hi⟩, root_transverseLift t _ ⟨i,hi⟩, lowTransverseRepresentation, diagonalRepresentation_lin]
  · rw [root_transverseLift_zero _ ha, root_transverseLift_zero _ ha, mul_zero]

public theorem rejZ_equiv (t : TorusAngles) (g : CentralizerGroup ∅) (z : transverseSpace t) :
    rejZ t ((transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) z) =
      (transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (rejZ t z) := by
  rw [rejZ_apply, rejZ_apply, zLow_equiv, zLift_equiv]

public theorem wLow_gauge (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅) (w : Spinor) :
    wLow c t (Spinor.gauge g.val w) = (lowSpinorRepresentation c t).lin g (wLow c t w) := by
  funext i
  rw [wLow_apply, tchar_w, lowSpinorRepresentation, diagonalRepresentation_lin, wLow_apply]

public theorem wLow_equiv (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅)
    (w : spinorSpace t) :
    wLow c t ((spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) w) =
      (lowSpinorRepresentation c t).lin g (wLow c t w) := by
  rw [spinorRepresentation_coe, CentralizerGroup.val_incl, wLow_gauge]

public theorem wLift_equiv (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅)
    (v : LowSpinor c t) :
    spinorLift c t ((lowSpinorRepresentation c t).lin g v) =
      (spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (spinorLift c t v) := by
  apply Subtype.ext
  rw [spinorRepresentation_coe, CentralizerGroup.val_incl]
  apply Spinor.ext; intro j
  rw [tchar_w, spinorLift_apply, spinorLift_apply]
  split
  · rw [lowSpinorRepresentation, diagonalRepresentation_lin]
  · rw [mul_zero]

public theorem rejW_equiv (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅)
    (w : spinorSpace t) :
    rejW c t ((spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) w) =
      (spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (rejW c t w) := by
  rw [rejW_apply, rejW_apply, wLow_equiv, wLift_equiv]

end Yamabe.TorusCap.LowModeAnalysis

end OAI

namespace OAI

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModes
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Chambers

public theorem zLow_gauge (t : TorusAngles) (g : CentralizerGroup ∅) (z : ComplexAdjoint) :
    zLow t (ComplexAdjoint.gauge g.val z) = (lowTransverseRepresentation t).lin g (zLow t z) :=
  LowModeAnalysis.zLow_gauge t g z

public theorem zLow_equiv (t : TorusAngles) (g : CentralizerGroup ∅) (z : transverseSpace t) :
    zLow t ((transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) z) =
      (lowTransverseRepresentation t).lin g (zLow t z) :=
  LowModeAnalysis.zLow_equiv t g z

public theorem transverseLift_equiv (t : TorusAngles) (g : CentralizerGroup ∅) (v : LowTransverse t) :
    transverseLift t ((lowTransverseRepresentation t).lin g v) =
      (transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (transverseLift t v) :=
  LowModeAnalysis.zLift_equiv t g v

public theorem rejZ_equiv (t : TorusAngles) (g : CentralizerGroup ∅) (z : transverseSpace t) :
    rejZ t ((transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) z) =
      (transverseRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (rejZ t z) :=
  LowModeAnalysis.rejZ_equiv t g z

public theorem wLow_gauge (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅) (w : Spinor) :
    wLow c t (Spinor.gauge g.val w) = (lowSpinorRepresentation c t).lin g (wLow c t w) :=
  LowModeAnalysis.wLow_gauge c t g w

public theorem wLow_equiv (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅)
    (w : spinorSpace t) :
    wLow c t ((spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) w) =
      (lowSpinorRepresentation c t).lin g (wLow c t w) :=
  LowModeAnalysis.wLow_equiv c t g w

public theorem spinorLift_equiv (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅)
    (v : LowSpinor c t) :
    spinorLift c t ((lowSpinorRepresentation c t).lin g v) =
      (spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (spinorLift c t v) :=
  LowModeAnalysis.wLift_equiv c t g v

public theorem rejW_equiv (c : Chamber) (t : TorusAngles) (g : CentralizerGroup ∅)
    (w : spinorSpace t) :
    rejW c t ((spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) w) =
      (spinorRepresentation t).lin (CentralizerGroup.incl (Finset.empty_subset t.roots) g) (rejW c t w) :=
  LowModeAnalysis.rejW_equiv c t g w

end Yamabe.TorusCap.LowModes

end OAI
