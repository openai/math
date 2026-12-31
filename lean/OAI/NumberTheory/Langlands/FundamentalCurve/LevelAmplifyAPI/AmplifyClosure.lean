module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRecovery
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseRestoreAPI.Restore

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem LevelAmplifyAPI.proved : LevelAmplifyAPI := by
  exact @levelAmplify_of_apis Qualify.RealizeAPI.proved LevelCoverAPI.proved TransitionAPI.proved
    PhaseRestoreAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
