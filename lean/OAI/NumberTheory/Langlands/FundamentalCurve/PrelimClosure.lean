module

public import OAI.NumberTheory.Langlands.Prelim
import OAI.NumberTheory.Langlands.Base.CollectionClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem prelimTheory : PrelimTheory := by
  exact ⟨fun B _ => (Base.collected B).1⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
