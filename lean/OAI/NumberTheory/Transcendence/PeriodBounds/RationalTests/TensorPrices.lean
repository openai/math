module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Prices

/-!
## Arithmetic tensor prices: objective

Statement for *Arithmetic estimates* Theorem A.1.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open ExactCosts

public class Stock : Prop where
  available (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] :
    Nonempty (Prices K)

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
