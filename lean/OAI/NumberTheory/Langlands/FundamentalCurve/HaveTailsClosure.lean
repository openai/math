module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
import OAI.NumberTheory.Langlands.FundamentalCurve.TailsVia
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem haveTails : HaveTails := by
  exact @haveTails_of enoughLocal

end OAI.NumberTheory.Langlands.FundamentalCurve
