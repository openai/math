module

public import OAI.ArithmeticGeometry.Langlands.SemistableExtension
public import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.GroupTheory.Langlands.GC.LocalClosure
import OAI.NumberTheory.Langlands.Duality.LocalP.Inputs
import OAI.NumberTheory.Langlands.Duality.LocalP.Semistable

/-! Semistable extension theorem before p-adic monodromy. -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Canonical

open ArithmeticGeometry.Langlands GroupTheory.Langlands

public scoped instance semistableExtension : SemistableExtension := by
  have := GC.localPT
  have := Duality.LocalP.inputs
  exact Duality.LocalP.semistable

end OAI.NumberTheory.Langlands.Period.Canonical
