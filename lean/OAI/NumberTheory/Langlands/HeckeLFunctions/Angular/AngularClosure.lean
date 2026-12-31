module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Angular.AngularZeros
import OAI.NumberTheory.Langlands.HeckeLFunctions.ZerosAndOpenStrip

/-!
# Angular L-function on Q(i): zero theorem
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Angular

open _root_.NumberField InfinitePlace
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  (v : InfinitePlace K)

theorem law : Law v := by
  obtain ⟨_, h⟩ := hecke_analytic (eta v) (unitary v)
  exact law_of_analytic v h

end OAI.NumberTheory.Langlands.HeckeLFunctions.Angular
