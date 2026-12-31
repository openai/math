module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Note
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

theorem note_zero (v : Pitch) : L.note v 0 = 0 := by
  funext x
  simp [note]

variable [L.CompactLaws]

theorem note_unit (v : Pitch) (a : ℝ) : L.note v a = ⇑(a • L.cycleUnit v) := by
  funext x
  change _ = a * L.cycleUnit v x
  rw [note, cycleUnit_apply]
  split_ifs <;> simp

theorem tune_note (v : Pitch) (p : C_c(L.CompactPt, ℝ)) :
    ⇑(L.tune v p) = p - L.note v (L.divDeg p) := by
  rw [tune_apply, note_unit]
  rfl

theorem note_le_octave {s : Finset Pitch} {v : Pitch} (hv : v ∈ s)
    {a : ℝ} (ha : 0 ≤ a) :
    L.note v a ≤ a • (L.octave s : L.CompactPt → ℝ) := by
  rw [note_unit]
  exact fun x => mul_le_mul_of_nonneg_left (L.unit_le hv x) ha

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
