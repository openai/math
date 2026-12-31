module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
import OAI.NumberTheory.Langlands.WaveCount
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveConj.OrbitClosureConj

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem haveSC : HaveSC := by
  have h : HaveConj := HaveConj.proved
  exact @haveSC_of haveLevelWave h

end OAI.NumberTheory.Langlands.FundamentalCurve
