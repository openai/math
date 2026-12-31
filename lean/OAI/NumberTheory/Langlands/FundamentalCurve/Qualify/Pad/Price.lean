module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Gap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Tensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Degree and rank under padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith
open scoped Ac

namespace Pad

variable {R : Arith} {E D : R.Bundle} (p : Pad E D)
variable {X : E.Cut}

theorem d_pad (h : E.Rational X) : D.d (p.pad X) = ((E.rd X * p.rank : ℝ) : EReal) := by
  rw [pad, Bundle.d_map_iso, ← (h.left_cyl _).coe_rd, h.rd_left_cyl,
    (R.neutral_ofN _).deg, zero_mul, zero_add]
  rfl

theorem rd_pad (h : E.Rational X) : D.rd (p.pad X) = E.rd X * p.rank := by
  rw [Bundle.rd, p.d_pad h, EReal.toReal_coe]

theorem bot : p.pad ⊥ = ⊥ := by rw [pad, AF.sub_bot, Mor.push_bot]

theorem rank_pad (X : E.Cut) : rk (p.pad X) = rk X * p.rank := by
  have e := p.dist_pad ⊥ X
  rw [p.bot] at e
  change rdist _ _ = rdist _ _ * _ at e
  rw [rdist_of_le bot_le, rdist_of_le bot_le] at e
  erw [Sb.rk_bot, Sb.rk_bot, sub_zero, sub_zero] at e
  exact e

theorem rational (h : E.Rational X) : D.Rational (p.pad X) := by
  rw [← Bundle.d_ne_bot, p.d_pad h]
  exact EReal.coe_ne_bot _

theorem degree : D.deg = E.deg * p.rank := by
  rw [← Bundle.rd_top, ← p.top, p.rd_pad (Bundle.rational_top _), Bundle.rd_top]

end Pad
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
