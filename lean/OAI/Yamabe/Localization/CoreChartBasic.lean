module

public import OAI.Yamabe.Localization.CoreChartDef

namespace OAI

/-! Elementary formulas for physical core coordinates. -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy

open Filter Set Topology
open Manifolds TorusCap
open scoped Yamabe.NormedInstances

lemma channels_apply (w : E4) :
    channels w = (⟨w 0, w 2⟩, w 1, w 3) := rfl

lemma channels_symm_apply (p : ℂ × ℝ × ℝ) :
    channels.symm p = E4.mk p.1.re p.2.1 p.1.im p.2.2 := rfl

lemma tube_mono : Monotone tube :=
  fun _ _ h _ hw => lt_of_lt_of_le hw h

lemma tube_isOpen (c : ℝ) : IsOpen (tube c) :=
  isOpen_lt channels.continuous.fst.norm continuous_const

lemma clip_val (z : ℂ) (hz : ‖z‖ ≤ 1) : (clip z).1 = z := by
  simp [clip, hz]

lemma coreRaw_val (w : ℂ × ℝ × ℝ) (hw : ‖w.1‖ ≤ 1) :
    (coreRaw w).val =
      ((AddCircle.toCircle (-w.2.1 : UnitAddCircle) : ℂ) * w.1,
        ((2 * w.2.1 : ℝ) : UnitAddCircle), (w.2.2 : UnitAddCircle)) := by
  unfold coreRaw DiskBundle.val DiskBundle.diskCoordinate
  rw [clip_val]
  simpa [norm_mul]

lemma coreMap_val (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    (coreMap M w).val =
      ((AddCircle.toCircle (-(M.symm (channels w).2).1 : UnitAddCircle) : ℂ) *
          (channels w).1,
        ((2 * (M.symm (channels w).2).1 : ℝ) : UnitAddCircle),
        ((M.symm (channels w).2).2 : UnitAddCircle)) :=
  coreRaw_val _ (le_of_lt hw)

lemma coreMap_z_norm (M : TangentialFrame) {w : E4} (hw : w ∈ tube 1) :
    ‖(coreMap M w).diskCoordinate‖ = ‖(channels w).1‖ := by
  change ‖(coreMap M w).val.1‖ = _
  rw [coreMap_val M hw]
  simp

lemma coreMap_core (M : TangentialFrame) (a b : ℝ) :
    coreMap M (channels.symm (0, M (a,b))) =
      DiskBundle.core (((2 * a : ℝ) : UnitAddCircle), b) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [coreMap, coreRaw, clip, DiskBundle.core]
  · simp [coreMap, coreRaw, DiskBundle.core]

end Yamabe.Localization.Holonomy

end

end OAI
