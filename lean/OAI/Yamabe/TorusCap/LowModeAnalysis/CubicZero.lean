module

public import OAI.Yamabe.TorusCap.ComplexAdjoint.CubicData
import OAI.Yamabe.TorusCap.LowModes.Signs
import OAI.Yamabe.TorusCap.ResonanceSupport
public import OAI.Yamabe.TorusCap.LowModes.Flag

namespace OAI

/-! Vanishing via strict displacement. -/

set_option autoImplicit false

namespace Yamabe.TorusCap.LowModeAnalysis
open Yamabe.Monopole Chambers LowModes

public theorem lowModeCubic_low_eq_zero {c : Chamber} {t : TorusAngles} {z : ComplexAdjoint}
    {w : Spinor}
    (ht : t ∈ c.cell)
    (hz : z ∈ transverseSpace t) (hw : w ∈ spinorSpace t)
    (hz' : zLow t z = 0) (hw' : wLow c t w = 0) :
    lowModeCubic z w = 0 := by
  -- Choose displacement into the chamber; the allowed z and w coordinates
  -- have respectively nonnegative and strictly positive weights there.
  obtain ⟨d, ha, hj⟩ := Signs.exists_strict ht
  apply lowModeCubic_eq_zero_of_support d
  · intro a hneg
    by_cases hr : a ∈ axes t
    · have hl : a ∈ lows t := by
        by_contra h
        exact hneg.not_ge (ha a hr h)
      obtain ⟨i,hi,rfl⟩ := mem_lows.mp hl
      rw [← zLow_apply t z ⟨i,hi⟩, hz', Pi.zero_apply]
    · exact mem_transverseSpace.mp hz a hr
  · intro j hnonpos
    by_cases hr : j ∈ t.res
    · have hl : j ∈ t.res \ c.plus t := by
        by_contra h
        exact (hj j hr h).not_ge hnonpos
      rw [← wLow_apply c t w ⟨j,hl⟩, hw', Pi.zero_apply]
    · exact mem_spinorSpace.mp hw j hr

end Yamabe.TorusCap.LowModeAnalysis

end OAI

namespace OAI

/-! The soft cubic vanishes under flag constraints. -/

set_option autoImplicit false

namespace Yamabe.TorusCap
open Yamabe.Monopole Chambers

public theorem lowModeCubic_low_eq_zero {c : Chamber} {t : TorusAngles} {z : ComplexAdjoint}
    {w : Spinor} (ht : t ∈ c.cell)
    (hz : z ∈ LowModes.transverseSpace t) (hw : w ∈ LowModes.spinorSpace t)
    (hz' : LowModes.zLow t z = 0) (hw' : LowModes.wLow c t w = 0) :
    lowModeCubic z w = 0 :=
  LowModeAnalysis.lowModeCubic_low_eq_zero ht hz hw hz' hw'

end Yamabe.TorusCap

end OAI
