module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem haveWave : HaveWave := by
  exact @haveWave_of haveLevelWave haveSC

end OAI.NumberTheory.Langlands.FundamentalCurve
