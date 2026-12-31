module

public import OAI.NumberTheory.Langlands.RS.RSFinitePoles
public import OAI.NumberTheory.Langlands.RS.LowerTests
import OAI.NumberTheory.Langlands.RS.WeakFE

/-! Closure for Rankin poles. -/

public section

namespace OAI.NumberTheory.Langlands.RS

variable (F : Type) [Field F] [NumberField F]

theorem haveFiniteUpper : FiniteUpper F := by
  exact (haveFinite F).2.1

theorem haveFiniteLower (h : LowerTests F) : FiniteLower F := by
  exact (haveFinite F).2.2 h

end OAI.NumberTheory.Langlands.RS
