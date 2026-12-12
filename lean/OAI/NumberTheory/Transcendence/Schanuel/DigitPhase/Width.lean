module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
The number of whole bits tested at a given target length.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

def slots (r : ℝ) : ℕ := ⌊r / Real.log 2⌋₊

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

variable {r r' k : ℝ}

theorem slots_mono (h : r ≤ r') : slots r ≤ slots r' :=
  Nat.floor_mono (div_le_div_of_nonneg_right h logTwo_pos.le)

theorem slots_le {n : ℕ} (hk : 0 < k) (h : k ≤ 2^n) : slots (Real.log k) ≤ n := by
  unfold slots
  have h' := Real.log_le_log hk h
  rw [Real.log_pow] at h'
  exact (Nat.floor_mono ((div_le_iff₀ logTwo_pos).mpr h')).trans_eq (Nat.floor_natCast n)

theorem width_slots_le (hr : 0 ≤ r) : width (Bits (slots r)) ≤ r := by
  rw [Bits.width_eq]
  exact (le_div_iff₀ logTwo_pos).mp (Nat.floor_le (div_nonneg hr logTwo_pos.le))

theorem slots_residue (r : ℝ) : r ≤ width (Bits (slots r)) + 1 := by
  rw [Bits.width_eq]
  have h : r < ((slots r:ℝ)+1) * Real.log 2 :=
    (div_lt_iff₀ logTwo_pos).mp (Nat.lt_floor_add_one _)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem mesh_le (hr : 0 ≤ r) : (2 : ℝ) ^ slots r ≤ Real.exp r := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, ← Bits.width_eq]
  exact width_slots_le hr

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
