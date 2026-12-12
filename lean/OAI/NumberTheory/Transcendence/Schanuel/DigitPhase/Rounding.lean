module

public import OAI.NumberTheory.Transcendence.Schanuel.DigitPhase.Signed
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates

/-!
# Signed color under conjugation and rounding
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace DigitPhase

open OAI.NumberTheory.Transcendence.Arith Complex

variable {n : ℕ}

theorem color_bar_mem (s : Bool) (x : Line n) :
    color s (Line.bar n x) - color (!s) x ∈ gaussian := by
  have h := color_sub_mem s (x.1,0) (0,x.2)
  rw [show ((x.1,0) : Line n) - (0,x.2) = Line.bar n x by simp [Line.bar_apply]] at h
  convert h using 1
  cases s <;> simp [color_eq]
  ring

theorem gaussian_separated {z w : ℂ} (hz : z ∈ gaussian) (hw : w ∈ gaussian)
    (h : z ≠ w) :
    1 ≤ dist z w := by
  obtain ⟨a,e⟩ := gaussian.sub_mem hz hw
  have he : ((Zsqrtd.norm a).natAbs : ℝ) = dist z w ^ 2 := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm, e, normSq_eq_norm_sq,
      ← dist_eq_norm]
  have hh : (0:ℝ) < (Zsqrtd.norm a).natAbs := he.symm ▸ pow_pos (dist_pos.mpr h) _
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← he, one_pow]
  exact_mod_cast Nat.succ_le_iff.mpr (Nat.cast_pos.mp hh)

private theorem bit_approx (n : ℕ) (x : ℝ) :
    ∃ a : ℤ, |((Bits.rd n x).val : ℝ) - x - (2 ^ n) * a| ≤ 1 := by
  obtain ⟨a,e⟩ : ((2^n : ℕ):ℤ) ∣ (Bits.rd n x).val - ⌊x⌋ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact sub_self _)
  have e' := congrArg (Int.cast : ℤ → ℝ) e
  push_cast at e'
  exact ⟨a, abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩⟩

theorem line_wrap (n : ℕ) (z : ℂ) :
    ∃ d ∈ gaussian, ‖(Line.rd n z).value - z - 2 ^ n * d‖ ≤ 2 := by
  obtain ⟨a,ha⟩ := bit_approx n z.re
  obtain ⟨b,hb⟩ := bit_approx n z.im
  refine ⟨_, mem_gaussian.mpr ⟨a,b,rfl⟩, (norm_le_abs_re_add_abs_im _).trans ?_⟩
  have e : (2 : ℂ)^n = ((2^n:ℝ):ℂ) := by simp
  rw [e]
  simpa [Line.value_re, Line.value_im, Line.rd, -ofReal_pow] using
    (add_le_add ha hb).trans (show (1:ℝ)+1 ≤ 2 by norm_num)

theorem color_round (s : Bool) {α β : Type} [Fintype α]
    (g : Matrix β α ℂ) (x : ComplexDigits n α) (b : β) :
    ∃ d ∈ gaussian,
      ‖color s (ComplexDigits.round g x b) - (∑ j, twist s (g b j) * color s (x j)) - d‖ ≤ 2 / 2^n := by
  rw [ComplexDigits.round_apply]
  obtain ⟨d,hd,h⟩ := line_wrap n (∑ j, g b j * (x j).value)
  refine ⟨twist s d, twist_mem s hd, ?_⟩
  simp only [color, ← map_mul, ← map_sum, ← map_sub, norm_twist, Line.frac_eq, real_smul,
    ofReal_inv, ofReal_pow, ofReal_ofNat]
  simp_rw [mul_left_comm (g b _) ((2^n)⁻¹ : ℂ)]
  rw [← Finset.mul_sum, ← mul_sub, le_div_iff₀' (by positivity),
    show (2:ℝ)^n = ‖(2:ℂ)^n‖ by simp, ← norm_mul, mul_sub, mul_inv_cancel_left₀ (by simp)]
  exact h

end DigitPhase

end OAI.NumberTheory.Transcendence.Schanuel
