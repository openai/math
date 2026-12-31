module

public import OAI.NumberTheory.Langlands.LabelScale
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The thickness sequence

Rank unit `N j`; temperature unit also `N j` (including in generic entropy spaces).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open Filter Topology

/-- The fixed thickness ultrafilter. -/
abbrev U : UFrame ℕ := UFrame.omega

lemma U_le_atTop : U.f ≤ atTop := UFrame.omega_le_atTop

/-- Thickness. -/
def N (j : ℕ) : ℝ := j.factorial

lemma N_pos (j : ℕ) : 0 < N j := Nat.cast_pos.mpr (Nat.factorial_pos j)

lemma one_le_N (j : ℕ) : 1 ≤ N j := by
  unfold N
  exact_mod_cast Nat.factorial_pos j

lemma tendsto_N : Tendsto N U.f atTop := by
  refine (tendsto_natCast_atTop_atTop.comp ?_).mono_left U_le_atTop
  exact tendsto_atTop_mono (fun i => Nat.self_le_factorial i) tendsto_id

abbrev scale : LabScale ℕ := ⟨U, N, N_pos⟩

/-- Family of regular finite label sequences. -/
abbrev family : LabelFamily ℕ := scale.family

/-- The thick label kit. -/
abbrev kit : LabelKit := scale.kit


variable {w v : ℝ}

/-- Integral order (or precision) for a limiting real order. -/
def steps (w : ℝ) (j : ℕ) : ℕ := ⌊w * N j⌋₊

@[simp] lemma steps_zero (j : ℕ) : steps 0 j = 0 := by simp [steps]

lemma steps_eq_zero (hw : w ≤ 0) (j : ℕ) : steps w j = 0 :=
  Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hw (N_pos j).le)

lemma steps_le (hw : 0 ≤ w) (j : ℕ) : (steps w j : ℝ) ≤ w * N j :=
  Nat.floor_le (mul_nonneg hw (N_pos j).le)

lemma lt_steps_add_one (w : ℝ) (j : ℕ) : w * N j < steps w j + 1 :=
  Nat.lt_floor_add_one _

@[gcongr]
lemma steps_mono (h : w ≤ v) (j : ℕ) : steps w j ≤ steps v j :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (N_pos j).le)

lemma tendsto_steps (hw : 0 ≤ w) :
    Tendsto (fun j => (steps w j : ℝ) / N j) U.f (𝓝 w) :=
  (tendsto_nat_floor_mul_div_atTop hw).comp tendsto_N

lemma tendsto_steps' (w : ℝ) :
    Tendsto (fun j => (steps w j : ℝ) / N j) U.f (𝓝 (max w 0)) := by
  rcases le_total 0 w with hw | hw
  · simpa only [max_eq_left hw] using tendsto_steps hw
  simp [max_eq_right hw, steps_eq_zero hw]

lemma tendsto_steps_atTop (hw : 0 < w) : Tendsto (steps w) U.f atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_N.const_mul_atTop hw)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
