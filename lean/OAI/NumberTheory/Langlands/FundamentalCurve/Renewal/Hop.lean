module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI

/-!
# A concentration hop

The slope-theoretic inequality used for concentration of horizontal
families, for one step (plus and minus) at a time.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Arith
open scoped Ac

/--
The four corners are bundles `A` (before), `X` and `Y` (after a step,
in both directions), and `P` common upper bound for `X⊗Y` and `A⊗A`.
Pencil injections/surjections give monotonicity on deviation. Consequently
deviation at X is bounded via deviation at A and the degree increment.
-/
theorem hop [DeviationAPI] {R : Arith} [Compatible R] (A X Y P : R.Bundle)
    (r jump : ℝ) (hr : 0 < r)
    (hA : A.rank = r) (hY : Y.rank = r)
    (hmean : X.avg + Y.avg = A.avg + A.avg)
    (hj : P.deg - (A.avg + A.avg) * P.rank = r^2 * jump)
    {f : Mor (X.tensor Y).obj (P.bip P).obj}
    {g : Mor ((A.tensor A).bip (A.tensor A)).obj P.obj}
    (hf : f.Monic) (hg : g.Epic) :
    X.dAbs X.avg / r ≤ 8 * (A.dAbs A.avg / r) + 4 * jump := by
  simp only [X.dAbs_avg, A.dAbs_avg]
  have h₁ := (X.dPlus_tensor_ge Y X.avg).trans ((X.tensor Y).dPlus_monic (P.bip P) hf _)
  rw [hY, P.dPlus_bip, hmean] at h₁
  have h₂ := ((A.tensor A).bip _).dNeg_epic P hg (A.avg + A.avg)
  rw [Bundle.dNeg_bip] at h₂
  conv at h₂ => lhs; rw [Bundle.dNeg, hj]
  have h₃ := A.dNeg_tensor_le A A.avg A.avg
  rw [hA, A.dNeg_avg] at h₃
  rw [div_le_iff₀ hr, add_mul, mul_assoc, div_mul_cancel₀ _ hr.ne']
  apply le_of_mul_le_mul_left _ hr
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
