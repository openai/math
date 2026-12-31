module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageAward
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.MotionSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.AwardProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.TempoProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FCClosureOutlook
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.FixedAPI.FixedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeAPI.ParadeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.ParadeLiftAPI.ParadeLiftAPI
import OAI.NumberTheory.Langlands.ED.SkewAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SaturationAPI.SaturationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI

/-!
# Closing awards on the ED spine
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections Arith

variable [Division] [Division.Laws] [PencilExtension.{0}] [HaveMotionSpectrum] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]

attribute [local instance]
  HaveTiltTrick.proved
  modesTheory haveWave
  SaturationAPI.proof Renewal.StageAPI.proof ParadeAPI.proof ParadeLiftAPI.proof
  FixedAPI.proof SkewAPI.proof SetupPricesAPI.proof

public theorem awards_spine : Awards T := by
  let := metronome T (fun q => outlook_spine _) inferInstance B.exists_ec
  exact awards T

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
