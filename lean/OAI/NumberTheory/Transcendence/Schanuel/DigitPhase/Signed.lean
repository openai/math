module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
Signed phase query on a fractional digit band.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

open OAI.NumberTheory.Transcendence.Arith Complex
open scoped ComplexConjugate

/-- `true`: native; `false`: conjugated. -/
def twist : Bool → ℂ ≃+* ℂ
  | true => RingEquiv.refl ℂ
  | false => conjAe.toRingEquiv

@[simp] theorem twist_true (z : ℂ) : twist true z = z := rfl
@[simp] theorem twist_false (z : ℂ) : twist false z = conj z := rfl

variable (s : Bool)

@[simp] theorem twist_real (x : ℝ) : twist s x = (x : ℂ) := by cases s <;> simp
@[simp] theorem norm_twist (x : ℂ) : ‖twist s x‖ = ‖x‖ := by cases s <;> simp

theorem twist_mem {z : ℂ} (hz : z ∈ gaussian) : twist s z ∈ gaussian := by
  cases s
  · obtain ⟨z,rfl⟩ := hz
    exact ⟨star z, GaussianInt.toComplex_star z⟩
  · exact hz

/-- Gaussian integers in any fixed bounded set form a finite set. -/
theorem finite_gaussian (B : ℝ) :
    {z | z ∈ gaussian ∧ ‖z‖ ≤ B}.Finite := by
  let N := ⌈B⌉
  have h := Set.finite_Icc (-N) N
  refine ((h.prod h).image (fun p => (p.1 : ℂ) + p.2 * I)).subset ?_
  rintro z ⟨hz,hB⟩
  obtain ⟨a,b,e⟩ := mem_gaussian.mp hz
  have hr : |(a : ℝ)| ≤ N := by
    simpa [e] using (abs_re_le_norm z).trans (hB.trans (Int.le_ceil _))
  have hi : |(b : ℝ)| ≤ N := by
    simpa [e] using (abs_im_le_norm z).trans (hB.trans (Int.le_ceil _))
  exact ⟨(a,b), ⟨abs_le.mp (by exact_mod_cast hr), abs_le.mp (by exact_mod_cast hi)⟩, e.symm⟩

variable {n : ℕ}

def color (x : Line n) : ℂ := twist s x.frac

theorem frac_eq (x : Line n) : x.frac = (x.1.frac : ℂ) + I * x.2.frac := by
  apply Complex.ext <;> simp [Line.frac]

theorem color_eq (x : Line n) : color s x = x.1.frac + twist s I * x.2.frac := by
  simp [color, frac_eq]

theorem color_le (x : Line n) : ‖color s x‖ ≤ 2 := by
  simp only [color, norm_twist]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  change |x.1.frac| + |x.2.frac| ≤ 2
  rw [abs_of_nonneg x.1.frac_nonneg, abs_of_nonneg x.2.frac_nonneg]
  linarith [x.1.frac_lt_one, x.2.frac_lt_one]

@[simp] theorem color_zero : color s (0 : Line n) = 0 := by simp [color_eq]

private theorem bit_add_mem (x y : Bits n) :
    ((x+y).frac : ℂ) - (x.frac + y.frac) ∈ gaussian := by
  rcases Bits.frac_add x y with h|h
  · rw [h, ofReal_add, sub_self]; exact gaussian.zero_mem
  · rw [← ofReal_add, ← h, ofReal_add, ofReal_one, sub_add_cancel_left]
    exact gaussian.neg_mem gaussian.one_mem

theorem color_add_mem (x y : Line n) :
    color s (x+y) - (color s x + color s y) ∈ gaussian := by
  convert gaussian.add_mem (bit_add_mem x.1 y.1)
    (gaussian.mul_mem (twist_mem s I_mem_gaussian) (bit_add_mem x.2 y.2)) using 1
  simp [color_eq]
  ring

theorem color_sub_mem (x y : Line n) :
    color s (x-y) - (color s x - color s y) ∈ gaussian := by
  convert gaussian.neg_mem (color_add_mem s (x-y) y) using 1
  rw [sub_add_cancel]
  ring

theorem color_chart_symm (a b : ℕ) (h : n = a+b) (x : Line a × Line b) :
    color s ((Line.chart a b h).symm x) = color s x.1 / 2^b + color s x.2 := by
  rw [color_eq]
  change ((((Bits.chart a b h).symm (x.1.1, x.2.1)).frac : ℝ) : ℂ) +
    twist s I * ((((Bits.chart a b h).symm (x.1.2, x.2.2)).frac : ℝ) : ℂ) = _
  rw [Bits.chart_symm_frac, Bits.chart_symm_frac, color_eq, color_eq]
  push_cast
  ring

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
