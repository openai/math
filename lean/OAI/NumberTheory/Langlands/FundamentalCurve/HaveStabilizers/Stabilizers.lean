module

public import OAI.NumberTheory.Langlands.Stabilizers
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StabAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAPI.Scene
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.MomentClosure
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveTiltTrick.proved SceneAPI.proved HaveCompact.proved HaveSpectrum.proved artinLevelAPI
  SlopeKit.proved EvalPointKit.proved prelimTheory haveGroupingKit archTheory

public theorem HaveStabilizers.proved : HaveStabilizers := by
  exact { exists_labels T := T.exists_labels }

end OAI.NumberTheory.Langlands.FundamentalCurve
