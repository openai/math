module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseRestoreAPI.RestoreAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelRestore
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure

/-!
# Closure: PhaseRestoreAPI
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem PhaseRestoreAPI.proved : PhaseRestoreAPI := by
  exact @phaseRestoreAPI Jet.MotionAPI.proved Jet.SetupAPI.proved Arith.HaveTiltTrick.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
