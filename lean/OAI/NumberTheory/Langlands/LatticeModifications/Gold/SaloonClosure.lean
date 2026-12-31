module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Saloon
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Salary.PlaneSalary

/-!
# Fixed-contact interpolation
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

theorem saloon : Saloon := by
  intro F _ _ S p l y P I M _ r c j a wages Λ _ _ _ b m price w
  exact w.centered wages.powder.plane

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
