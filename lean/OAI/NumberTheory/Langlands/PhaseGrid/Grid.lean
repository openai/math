module

public import OAI.NumberTheory.Langlands.PadicFractionalPart
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Fractional part, grid rounding and approximate lifts
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands
namespace PhaseGrid

open ZMod

variable {n : ℕ} [NeZero n]

private theorem abs_mul_of_pos_right (x : ℝ) {a : ℝ} (ha : 0 < a) : |x*a| = |x| * a := by
  rw [abs_mul, abs_of_pos ha]

theorem circle_lift (x : ZMod n) :
    ∃ z : ℤ, (z : ZMod n) = x ∧ |(z : ℝ)| = ‖toAddCircle x‖ * n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨x.val - round ((x.val : ℝ)/n) * n, ?_, ?_⟩
  · simp
  · rw [toAddCircle_apply, UnitAddCircle.norm_eq]
    push_cast
    rw [← abs_mul_of_pos_right _ hn, sub_mul, div_mul_cancel₀ _ hn.ne']

theorem noise_le (m : ℕ) :
    ‖toAddCircle (m : ZMod n)‖ ≤ (m : ℝ)/n := by
  rw [toAddCircle_natCast]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  exact le_of_eq ((Real.norm_eq_abs _).trans (abs_of_nonneg (by positivity)))

variable (n)

private theorem exists_close (x : UnitAddCircle) :
    ∃ y : ZMod n, dist (toAddCircle y) x ≤ 1 / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨t⟩ := x
  refine ⟨round (t * n), ?_⟩
  change dist _ (t : UnitAddCircle) ≤ _
  rw [toAddCircle_intCast, dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
  apply QuotientAddGroup.norm_mk_le_norm.trans
  rw [Real.norm_eq_abs, le_div_iff₀ hn]
  rw [← abs_mul_of_pos_right _ hn,
    sub_mul, div_mul_cancel₀ _ hn.ne']
  exact (abs_sub_round _).trans (by norm_num)

def close (x : UnitAddCircle) : ZMod n := (exists_close n x).choose

theorem dist_close (x : UnitAddCircle) : dist (toAddCircle (close n x)) x ≤ 1 / n :=
  (exists_close n x).choose_spec

open PadicInt

theorem toAddCircle_toZModPow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (x : ℤ_[p]) :
    toAddCircle (toZModPow k x) = pfrac p ((x : ℚ_[p]) / (p : ℚ_[p])^k) := by
  have hn : (p : ℚ_[p])^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [toAddCircle_apply, Nat.cast_pow]
  let m := (toZModPow k x).val
  have h : ‖(x : ℚ_[p]) / (p:ℚ_[p])^k - ((m : ℤ) : ℚ_[p]) / (p:ℚ_[p])^k‖ ≤ 1 := by
    rw [← sub_div, Int.cast_natCast, norm_div, div_le_one (norm_pos_iff.mpr hn),
      Padic.norm_p_pow, ← coe_natCast, ← coe_sub, ← norm_def, norm_le_pow_iff_mem_span_pow,
      ← ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast]
    exact sub_eq_zero.mpr (natCast_zmod_val _).symm
  rw [pfrac_eq _ _ _ h, Int.cast_natCast]
end PhaseGrid
end OAI.NumberTheory.Langlands

