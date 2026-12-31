module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony
public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark

/-!
# Budgeting panel discrepancy

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak



/-- Factor for pricing the discrepancy allowance.
Use if bill supplied (otherwise discrepancy already zero). -/
def Budget.margin (B : Budget) (D : ℕ) :=
  4 * |(tariff D).bill B.tag B.r|

theorem Budget.margin_nonneg (B : Budget) (D : ℕ) :
    0 ≤ B.margin D :=
  mul_nonneg (by norm_num) (abs_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
