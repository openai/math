module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeparationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFinite
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.Rank
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.OC.WindowProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Writers
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.InstrumentProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ChorusReady
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.WoundChorus
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.WindsProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.MixerProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Dial.DialStop

/-!
# Separation closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith OC

theorem separationClosure [HaveSun] [HaveFinite] [EN.ReadingComparisonResults]
    [AxesAPI] [WireAPI] [RankAPI] [PathAPI] [AdeleBoxBound] :
    HaveSeparation := by
  intro B _ _ _ s r
  let := rawAPI
  let := proveWinAPI
  have sings := (winds _).sings (reefProof r) (fun ha => AxesAPI.law r ha.le)
    (hasMixer _) (fun i _ => Dial.stopping i)
  exact separation_of_decodes (writers B)
    (sings.decodes (fun _ ha => (AxesAPI.law r ha.le).rank))

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
