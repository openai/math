module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Pool
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Snow
import OAI.NumberTheory.Langlands.RankedMoments

/-! Uniform Φ error for the drum's plate. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open _root_.MeasureTheory

def sunrise (m : ℝ) := 1 + 2 * (300 + 3*m)

namespace Drum

variable {R : Arith} {K : GField} (d : Drum R K)
    {m : ℝ} (hm : 0 ≤ m)
include hm

private theorem dawn_age (y : ℝ) (hy : y ∈ Set.Icc 0 d.w) :
    d.w * d.I.moment * y +
      (300 + 3*m) * d.I.lower * d.I.len * Real.log (2/d.I.len) * y^2 ≤
    sunrise m * (d.I.lower * d.w^2) := by
  have h₁ := d.pos
  have h₂ := d.I.lower_pos
  have h₃ := hy.1
  rw [mul_assoc ((300 + 3*m) * d.I.lower) d.I.len]
  calc
    _ ≤ d.w * d.I.lower * d.w + (300 + 3*m) * d.I.lower * 2 * d.w^2 := by
      apply add_le_add
      · gcongr
        · exact d.moment
        · exact hy.2
      · exact mul_le_mul (mul_le_mul_of_nonneg_left (snowLog d.I.len_pos) (by positivity))
          (by gcongr; exact hy.2) (sq_nonneg _) (by positivity)
    _ = _ := by unfold sunrise; ring

theorem dawn {S : Static} {A : Alphabet} {x : S.Flag A}
    (hx : x ∈ Ages (S.Cut A) d.w) (c : ℝ) :
    d.w * d.I.moment * (∫ y, y ∂x.law) +
      (c + (300 + 3*m) * d.I.lower * d.I.len * Real.log (2/d.I.len)) * (∫ y, y^2 ∂x.law) ≤
    sunrise m * (d.I.lower * d.w^2) + c * x.pair x := by
  have i₁ : Integrable (fun y => y) x.law := x.l2.l1
  have i₂ : Integrable (fun y => y^2) x.law := x.l2
  rw [add_mul, add_comm (c * _), ← add_assoc, Score.pair_self_eq_integral]
  refine add_le_add ?_ le_rfl
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i₁.const_mul _) (i₂.const_mul _)]
  apply le_trans (integral_mono_ae ((i₁.const_mul _).add (i₂.const_mul _))
    (integrable_const _) (((x.realizes.inRange_iff _ _).mp hx).mono (d.dawn_age hm)))
  rw [integral_const, Score.law_real_univ, S.rk_top, S.rank_eq, one_smul]

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
