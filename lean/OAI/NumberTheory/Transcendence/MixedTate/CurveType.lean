module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Defs

/-!
A common source of the quantitative results over curve periods in papers 2
and 4. The measure here is strong enough for fixed degree (linear dependence
of log-distance bound on height), arbitrary algebraic coefficients and
growing degree.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

def CurveType : Prop := Arith.LinearHybridDiophantineType Curves.periodField

end OAI.NumberTheory.Transcendence.MixedTate
