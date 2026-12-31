module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Axial
import OAI.NumberTheory.Langlands.EN.ReadingComparisonClosure

/-!
# Dictionary: sharper accuracy on the single step with joint smoothing
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Calibration

attribute [local instance] EN.readingComparisonResults

public theorem speed_step {ι : Type} [Fintype ι] {M : Lab finiteKit}
    {H : Geo finiteKit} {w T ε : ℝ}
    (g : Good H w) (h : 0 ≤ T) (small : ε ≤ 1)
    (b : Box ι) (hb : b.Good ε)
    (s : Smooth ι M) (fair : s.Fair) (hs : b.Supports (some s)) :
    let d : ℝ := s.scale.d.val
    |dist (b.state H s T) (b.translate H s T 1) / (d * s.scale.η) / √w -
        speed H w s.scale / d * T| ≤
      163840 * ε ^ (1 / 16 : ℝ) * T := by
  dsimp only
  rw [← Box.W_zero, s.scale.beat_eq]
  change |b.cadence H (some s) T / √w - _| ≤ _
  rw [g.cadence_gauge _ fair h, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr g.pos).ne',
    ← sub_mul, abs_mul, abs_of_nonneg h]
  apply mul_le_mul_of_nonneg_right _ h
  rw [show 163840 = Calibration.cost from by norm_num [Calibration.cost]]
  exact (cal_pace g s.scale).estimate small (PNat.dvd_iff.mpr (hs s rfl)) (hb s.axis)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
