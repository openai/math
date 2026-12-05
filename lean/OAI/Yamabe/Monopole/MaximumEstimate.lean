module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace OAI

/-!
# Arithmetic in the spinor maximum estimate
-/

@[expose] public section
noncomputable section
namespace Yamabe.Monopole.Equation

def maximumBound (C : ℝ) := 2 * C + C * (33 / 4 * C + 128 * C ^ 2) ^ 2

def maxBound (C : ℝ) := 1 + C * maximumBound C

def energyBound (C : ℝ) := maximumBound C + 2 * C ^ 2

theorem one_le_maximumBound {C : ℝ} (hC : 1 ≤ C) : 1 ≤ maximumBound C := by
  unfold maximumBound
  exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (by positivity)

theorem le_maxBound {C : ℝ} (hC : 1 ≤ C) : C ≤ maxBound C := by
  unfold maxBound
  linear_combination C * one_le_maximumBound hC

theorem one_le_energyBound {C : ℝ} (hC : 1 ≤ C) : 1 ≤ energyBound C :=
  le_add_of_le_of_nonneg (one_le_maximumBound hC) (by positivity)

namespace MaximumBounds
variable {C k r n m h : ℝ}

/-- Absorb error terms in Weitzenböck. `k` = kinetic density, `r` = scalar
curvature times interpolation multiplier, `n` = spinor norm, `m` = moment
pairing, `h` = Laplacian of norm squared. -/
theorem weitzenbock (hC : 1 ≤ C) (hk : 0 ≤ k) (hr : -C ≤ r)
    (hw : k + (r / 4) * n ^ 2 + m ≤
      h / 2 + 8 * C * n ^ 2 + 16 * C * n * √k)
    (hq : n ^ 4 ≤ C * m + C ^ 2) :
    k + n ^ 4 / C ≤ h + maximumBound C := by
  have hc : 0 < C := by positivity
  field_simp
  unfold maximumBound
  linear_combination 2*C*hw + C*n^2*hr/2 + 2*hq +
    C * sq_nonneg (√k - 16*C*n) + C * Real.sq_sqrt hk +
    sq_nonneg (n^2 - C*(33/4*C + 128*C^2))

theorem bound (hC : 1 ≤ C) (hk : 0 ≤ k) (hh : h ≤ 0)
    (hw : k + n ^ 4 / C ≤ h + maximumBound C) :
    n ≤ maxBound C := by
  by_cases hn : n ≤ 1
  · exact hn.trans (hC.trans (le_maxBound hC))
  have h₁ : n ≤ n ^ 4 := le_self_pow₀ (not_le.mp hn).le (by decide)
  have hc : 0 < C := by positivity
  field_simp at hw
  unfold maxBound
  linear_combination h₁ + C*hk + C*hh + hw

variable {F b : ℝ}

/-- In the ordinary case, scale the coercive bound to remove its
constant term. -/
theorem scale (hf : ∀ t : ℝ, (t*n)^4 ≤ C*(t^2*F)^2 + C^2) :
    n^4 ≤ C*F^2 := by
  by_contra! h
  have hd : 0 < n^4 - C*F^2 := sub_pos.mpr h
  obtain ⟨t, ht⟩ := exists_gt (max 1 (C^2 / (n^4 - C*F^2)))
  have h₁ := (max_lt_iff.mp ht).1
  have h₂ := (div_lt_iff₀ hd).mp
    (((max_lt_iff.mp ht).2).trans_le (show t ≤ t^4 from le_self_pow₀ h₁.le (by decide)))
  apply lt_irrefl (0 : ℝ)
  linear_combination h₂ + hf t

theorem rough_energy (hC : 1 ≤ C) (hF : F^2 ≤ C^2) (hb : 1 ≤ b)
    (hw : k + n^4 / C ≤ h + maximumBound C) :
    k + (n^4 + F^2)/(4*C) + F^2 ≤ h + energyBound C * b := by
  apply le_trans _ (add_le_add le_rfl (le_mul_of_one_le_right
    (zero_le_one.trans (one_le_energyBound hC)) hb))
  have hc : 0 < C := by positivity
  unfold energyBound
  field_simp at hw ⊢
  linear_combination 4*hw + 8*C*hF + F^2*hC +
    3*sq_nonneg (n^2) + 3*C*sq_nonneg F

theorem ordinary_energy (hC : 1 ≤ C) (hk : 0 ≤ k)
    (hw : k + (r / 4) * n^2 + F^2 = h / 2)
    (hq : n^4 ≤ C * F^2)
    (hb : 0 ≤ b) (hr : (max (-r) 0)^2 ≤ C*b) :
    k + (n^4 + F^2)/(4*C) + F^2 ≤ h + energyBound C * b := by
  have hc : 0 < C := by positivity
  field_simp
  unfold energyBound
  have hm : 0 ≤ maximumBound C := zero_le_one.trans (one_le_maximumBound hC)
  linear_combination 8*C*hw + 4*C*hk + 2*hq + F^2*hC + C*sq_nonneg F +
    sq_nonneg (n^2 - C*max (-r) 0) + 2*C*n^2*le_max_left (-r) 0 +
    C^2*hr + 7*C^3*hb + 4*C*b*hm

end MaximumBounds
end Yamabe.Monopole.Equation

end

end

end OAI
