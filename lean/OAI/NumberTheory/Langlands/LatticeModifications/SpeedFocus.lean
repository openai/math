module

public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedBasic

/-!
# Width, blurs, rates

Focus parameters for a microscope. Manuscript 4,
`rates:design`, `rates:resolutions`, `shell:active`.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Speed

/-- exp(t) rounded down to a power of two. -/
def dyad (t : ℝ) : ℝ := 2 ^ (⌊t / log 2⌋ : ℤ)

lemma dyad_pos (t : ℝ) : 0 < dyad t := by unfold dyad; positivity

positivity_by dyad _ using dyad_pos

lemma log_dyad_le (t : ℝ) : log (dyad t) ≤ t := by
  rw [dyad, log_zpow]
  exact (le_div_iff₀ (log_pos (by norm_num))).mp (Int.floor_le _)

lemma lt_log_dyad (t : ℝ) : t - log 2 < log (dyad t) := by
  rw [dyad, log_zpow, sub_lt_iff_lt_add, ← add_one_mul]
  exact (div_lt_iff₀ (log_pos (by norm_num))).mp (Int.lt_floor_add_one _)

end Speed

open Speed

namespace Micro

variable (m : Micro)

/-- Width. -/
def bandwidth : ℝ := exp (m.lg ^ 3)

/-- Blur on ordinary workers and non-smooth axes of smooth rows. -/
def ordinaryBlur : ℝ := dyad (-(m.lg ^ 6))

/-- Blur on finer workers. -/
def finerBlur : ℝ := dyad (-(m.lg ^ (6.2 : ℝ)))

/-- Blur on oscillators. -/
def oscBlur : ℝ := dyad (-(m.lg ^ (5.5 : ℝ)))

/-- Blur σ⋆ on the smooth axes of smooth rows. -/
def smoothBlur : ℝ := dyad (-(m.lg ^ 8))

/-- Smooth pulse B⋆. -/
def pulse : ℝ := exp (m.lg ^ (6.5 : ℝ))

/-- Gain A. -/
def gain : ℝ := m.pulse / m.smoothBlur

/-- Detector blur. -/
def detBlur : ℝ := dyad (m.lg ^ 3 - 0.75 * m.lg - log m.gain)

lemma bandwidth_pos : 0 < bandwidth m := by unfold bandwidth; positivity

positivity_by bandwidth _ using bandwidth_pos

lemma ordinaryBlur_pos : 0 < ordinaryBlur m := by unfold ordinaryBlur; positivity

positivity_by ordinaryBlur _ using ordinaryBlur_pos

lemma finerBlur_pos : 0 < finerBlur m := by unfold finerBlur; positivity

positivity_by finerBlur _ using finerBlur_pos

lemma oscBlur_pos : 0 < oscBlur m := by unfold oscBlur; positivity

positivity_by oscBlur _ using oscBlur_pos

lemma smoothBlur_pos : 0 < smoothBlur m := by unfold smoothBlur; positivity

positivity_by smoothBlur _ using smoothBlur_pos

lemma pulse_pos : 0 < pulse m := by unfold pulse; positivity

positivity_by pulse _ using pulse_pos

lemma gain_pos : 0 < gain m := by unfold gain; positivity

positivity_by gain _ using gain_pos

lemma detBlur_pos : 0 < detBlur m := by unfold detBlur; positivity

positivity_by detBlur _ using detBlur_pos

/-- Reciprocal step ratio (in units of δ) on a smooth axis. -/
def smoothQ : ℕ+ := ⟨2 ^ ⌈m.lg ^ 11 / log 2⌉₊, by positivity⟩

lemma coe_smoothQ : (m.smoothQ : ℕ) = 2 ^ ⌈m.lg ^ 11 / log 2⌉₊ := rfl

lemma lg_le_log_smoothQ : m.lg ^ 11 ≤ log m.smoothQ := by
  rw [coe_smoothQ, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  exact (div_le_iff₀ (log_pos (by norm_num))).mp (Nat.le_ceil _)

lemma log_smoothQ_lt : log m.smoothQ < m.lg ^ 11 + log 2 := by
  rw [coe_smoothQ, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  rw [← sub_lt_iff_lt_add, ← sub_one_mul, ← lt_div_iff₀ (log_pos (by norm_num))]
  exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))

lemma exists_good_rate (w : ℝ) :
    ∃ r : ℚ, 0 < r ∧ (0 < w → w ≤ m.M ^ 2 * r ∧
      m.M ^ 2 * r ≤ w * (1 + exp (-m.M))) := by
  by_cases hw : 0 < w
  · have hp : 0 < m.M ^ 2 := by positivity
    have lt : w / m.M ^ 2 < w * (1 + exp (-m.M)) / m.M ^ 2 :=
      div_lt_div_of_pos_right (lt_mul_of_one_lt_right hw (lt_add_of_pos_right _ (exp_pos _))) hp
    obtain ⟨r, h, h'⟩ := exists_rat_btwn lt
    refine ⟨r, ?_, fun _ => ⟨(div_le_iff₀' hp).mp h.le, (le_div_iff₀' hp).mp h'.le⟩⟩
    exact_mod_cast ((div_pos hw hp).trans h)
  · exact ⟨1, one_pos, fun h => (hw h).elim⟩

/-- Actual physical rate at target displayed rate w.
All rational to allow equal-copy refinements across all items. -/
def rate (w : ℝ) : ℚ := (m.exists_good_rate w).choose

lemma rate_pos (w : ℝ) : 0 < m.rate w := (m.exists_good_rate w).choose_spec.1

positivity_by rate _ _ using rate_pos

/-- Actual displayed rate at target displayed rate w. -/
def wt (w : ℝ) : ℝ := m.M ^ 2 * m.rate w

lemma wt_pos (w : ℝ) : 0 < m.wt w := by unfold wt; positivity

positivity_by wt _ _ using wt_pos

lemma le_wt {w : ℝ} (h : 0 < w) : w ≤ m.wt w :=
  ((m.exists_good_rate w).choose_spec.2 h).1

lemma wt_le {w : ℝ} (h : 0 < w) : m.wt w ≤ w * (1 + exp (-m.M)) :=
  ((m.exists_good_rate w).choose_spec.2 h).2

end Micro

namespace Chip

variable (x : Chip) (m : Micro)

/-- Target displayed rate on a smooth row. -/
def smoothW : ℝ := m.lg ^ (-50 : ℝ) / x.amp m

/-- Target displayed rate on an oscillator row. -/
def oscW : ℝ := m.lg ^ (-3000 : ℝ) / x.amp m

/-- Target displayed rate on the detector row. -/
def detW : ℝ := m.M ^ (-1.99 : ℝ) / x.amp m

lemma smoothW_pos : 0 < smoothW x m := by unfold smoothW; positivity

positivity_by smoothW _ _ using smoothW_pos

lemma oscW_pos : 0 < oscW x m := by unfold oscW; positivity

positivity_by oscW _ _ using oscW_pos

lemma detW_pos : 0 < detW x m := by unfold detW; positivity

positivity_by detW _ _ using detW_pos

end Chip

end OAI.NumberTheory.Langlands.LatticeModifications
