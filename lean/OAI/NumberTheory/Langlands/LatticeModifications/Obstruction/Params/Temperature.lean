module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Stats

/-!
# Constants in the trace estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Params

/-- Profit span needed: room for the regular objective slope bounds. -/
def span (q : Params) : ℝ := q.R ^ 4

/-- Give each lift a little weight in the trace rank metric. -/
def temp (q : Params) : ℝ := (q.R ^ 16)⁻¹

def speed (q : Params) : ℝ := q.R ^ 18

def wall (q : Params) : ℝ := q.R ^ 8

namespace Valid

variable {q : Params} (h : q.Valid)
include h

lemma R_ge : 16 ≤ q.R := h.hH.trans (h.hS.trans h.s_le)
lemma R_one : 1 ≤ q.R := h.hK.trans h.k_le

lemma pow_large {a b : ℕ} (lt : a < b) : 16 * q.R ^ a ≤ q.R ^ b := calc
  _ ≤ q.R * q.R ^ a := mul_le_mul_of_nonneg_right h.R_ge (pow_nonneg h.R_pos.le _)
  _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h.R_one lt

lemma span_pos : 0 < q.span := pow_pos h.R_pos _

lemma fits {n : ℝ} (le : n ≤ q.R ^ 2) :
    q.R + n * q.R ≤ q.span := by
  have e : q.R ≤ q.R ^ 3 := le_self_pow₀ h.R_one (by decide)
  unfold span
  linarith only [e,mul_le_mul_of_nonneg_right le h.R_pos.le,
    h.pow_large (by decide : 3 < 4),h.R_one]

lemma wall_large : 16 * q.span ≤ q.wall := h.pow_large (by decide)


lemma temp_pos : 0 < q.temp := inv_pos.mpr (pow_pos h.R_pos _)
lemma temp_small : q.temp * q.R ^ 2 ≤ 1 := by
  unfold temp
  rw [inv_mul_le_iff₀ (pow_pos h.R_pos _), mul_one]
  exact pow_le_pow_right₀ h.R_one (by decide)

lemma speed_one : 1 ≤ q.speed := one_le_pow₀ h.R_one

lemma fast : 2 * q.R + (q.span + 1) * q.temp ≤ q.speed * q.temp := by
  unfold temp speed span
  rw [← div_eq_mul_inv, ← div_eq_mul_inv,
    add_div_eq_mul_add_div _ _ (pow_pos h.R_pos _).ne']
  rw [div_le_div_iff_of_pos_right (pow_pos h.R_pos _)]
  linarith only [h.pow_large (by decide : 17 < 18),
    h.pow_large (by decide : 4 < 18),h.pow_large (by decide : 0 < 18)]

lemma temp_error : 4 * q.span ^ 2 * q.R ^ 2 * q.temp ≤ 1/2 := by
  unfold span temp
  rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos h.R_pos _) (by norm_num)]
  linarith only [h.pow_large (by decide : 10 < 16),pow_pos h.R_pos 10]


lemma trace_error {n : ℕ} (tiny : q.Tiny n) :
    64 * q.δ * q.speed ^ 2 * 2 * Real.log (1 + n) ≤ 1/2 := by
  have e : 256 * q.speed ^ 2 ≤ q.R ^ 512 := by
    have x := h.pow_large (by decide : 36 < 37)
    have y := h.pow_large (by decide : 37 < 512)
    rw [speed, ← pow_mul]
    exact (show 256 * q.R ^ 36 ≤ 16 * q.R ^ 37 by linarith only [x]).trans y
  rw [le_div_iff₀ (by norm_num), add_comm 1]
  have npos : 0 ≤ Real.log (n+1 : ℝ) := Real.log_nonneg (by simp)
  apply le_trans _ tiny
  calc
    _ = q.δ * Real.log (n+1) * (256 * q.speed ^ 2) := by ring
    _ ≤ _ := by
      have := h.δ_pos
      gcongr
      linarith

end Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Params
