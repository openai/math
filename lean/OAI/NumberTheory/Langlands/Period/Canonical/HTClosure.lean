module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.ArithmeticGeometry.Langlands.HT
public import OAI.ArithmeticGeometry.Langlands.Sen.InertiaAPI
public import OAI.ArithmeticGeometry.Langlands.Sen.TateAPI
public import OAI.NumberTheory.Langlands.PeriodDuality
import OAI.NumberTheory.Langlands.HTProof
import OAI.NumberTheory.Langlands.FiniteInertia
import OAI.NumberTheory.Langlands.DRDualityProof
import OAI.NumberTheory.Langlands.StDualityProof
import OAI.ArithmeticGeometry.Langlands.Sen.TateZeroClosure

/-!
# Filtered periods and duality: closure

Specialize the proofs, which use Tate and Sen theory.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Canonical

open ArithmeticGeometry.Langlands

public section

scoped instance tateH0 : Sen.TateH0 := by
  exact Sen.tateH0

scoped instance filLift : PeriodFilLift := by
  exact periodFilLift

scoped instance ht : HTComparison := by
  exact htComparison

scoped instance finiteInertia [Sen.InertiaAPI] : PeriodFiniteInertia := by
  exact periodFiniteInertia

scoped instance drDual : DRDuality := by
  exact drDuality

scoped instance stDual : StDuality := by
  exact stDuality

end

end OAI.NumberTheory.Langlands.Period.Canonical
