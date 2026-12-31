module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Rep
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local
public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Paper 7, smooth proper varieties: statement

`cor:varieties`. Use the representation on rational étale cohomology,
coefficients extended to the algebraic closure.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

/-- Both the absolute value formula (including algebraicity; all complex
conjugates) and the two integrality conclusions. Arithmetic degree. -/
def CohomWeight {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {l : ℕ} [Fact l.Prime] (i : ℕ) (D : WD (QpBar l) (LocalWeil K)) : Prop :=
  ∀ (g : LocalWeil K), 0 < deg g →
  ∀ (j : ℤ), ∀ x ∈ (D.gr j).roots g,
    HasAllNorm x ((resCard K : ℝ) ^ ((-(deg g : ℝ)) * ((i : ℝ) + j) / 2)) ∧
    IsIntegral ℤ x⁻¹ ∧
    IsIntegral ℤ ((resCard K : QpBar l) ^ (deg g * (i : ℤ)) * x)

/-- Weight–monodromy for smooth proper varieties. -/
class WeightForVarieties [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData] : Prop where
  weight {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (X : Var K) (l : ℕ) [Fact l.Prime] (i : ℕ) :
    (X.rep l i).LocalGeometric ∧ CohomWeight i (X.rep l i).localWD

end OAI.NumberTheory.Langlands.WeightMonodromy
