module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
import OAI.NumberTheory.Langlands.FundamentalCurve.Pure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePureJumpClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem haveNoDiffusion : HaveNoDiffusion := by
  exact @haveNoDiffusion_of haveLevelWave havePureJump

end OAI.NumberTheory.Langlands.FundamentalCurve
