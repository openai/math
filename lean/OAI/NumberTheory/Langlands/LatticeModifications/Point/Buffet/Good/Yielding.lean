module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Picnic
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good.Courses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Pow

/-! Discount on the warranted worth. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good

variable {b : Buffet} (g : b.Good)
include g

lemma discount_le : discount b.n b.δ ≤ 1 := by
  unfold Point.discount
  have h := g.δ
  rw [div_le_one (by positivity)]
  exact (pow_le_one₀ g.mild (by linarith only [h,sq_nonneg b.δ])).trans (by linarith only [h])

lemma net :
    1-(2*b.n+1)*(2*b.δ) ≤ discount b.n b.δ * (1-b.δ)^b.n := by
  have h := g.δ
  have w := g.tiny
  have nn : 0 ≤ 1-2*b.δ := by linarith
  have z : 1-2*b.δ ≤ 1-b.δ-b.δ^2 := by nlinarith
  have bern : 1-(2*b.n+1)*(2*b.δ) ≤ (1-2*b.δ)^(2*b.n+1) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -(2*b.δ)) (2*b.n+1)
  refine bern.trans ?_
  rw [show 2*b.n+1=b.n+1+b.n by omega,pow_add,pow_succ,discount,div_eq_mul_inv]
  refine mul_le_mul ?_ (pow_le_pow_left₀ nn (by linarith) _) (pow_nonneg nn _)
    (mul_nonneg (pow_nonneg g.mild _) (by positivity))
  refine mul_le_mul (pow_le_pow_left₀ nn z _) ?_ nn (pow_nonneg g.mild _)
  rw [← one_div,le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg b.δ]

lemma earned {e G harvest stake}
    (pos : 0 ≤ harvest) (scale : harvest ≤ b.B^b.n * G)
    (grew : (2*b.n+1)*(2*(b.B⁻¹*G)) ≤ e) (e0 : 0 ≤ e)
    (stake_low : discount b.n b.δ * ((1-b.δ)^b.n * harvest - e) ≤ stake) :
    harvest - 2*e ≤ stake := by
  have gain := mul_le_mul_of_nonneg_right g.net pos
  rw [sub_mul,one_mul,mul_assoc _ (_^_)] at gain
  have loss : (2*b.n+1)*(2*b.δ)*harvest ≤ e := by
    have p := g.δ
    refine (mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ (2*b.n+1)*(2*b.δ))).trans ?_
    rw [mul_assoc,mul_assoc 2 b.δ,← mul_assoc b.δ,g.power]
    exact grew
  linarith only [gain,loss,stake_low,mul_le_mul_of_nonneg_right g.discount_le e0]

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Good
