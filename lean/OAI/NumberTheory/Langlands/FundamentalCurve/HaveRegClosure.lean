module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveReg
import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Finish
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Calibration
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveTailsClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem Tower.calibrated [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    Reg.Calibrated T.K := by
  have : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.artinComparison
  have : ArtinLevelAPI := artinLevelAPI
  obtain ⟨D,hc,-,hs,h⟩ := T.time_calibration
  exact (h _ Reg.bump_smooth Reg.bump_hasCompactSupport).trans (Reg.trace_bump D hc hs)

public theorem HaveReg.proved : HaveReg := by
  have : EnoughLocal := enoughLocal
  have : HaveTails := haveTails
  have result {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
      Reg.Absolute T.K ∧ Reg.Laws T.K := Reg.finish T.K T.calibrated
  exact
    { absolute := fun T _ => (result T).1
      laws := fun T _ => (result T).2
      cutoff := fun T _ => Reg.hasCutoff T.K
      archMass := fun T _ => Reg.archMass T.K }

end OAI.NumberTheory.Langlands.FundamentalCurve
