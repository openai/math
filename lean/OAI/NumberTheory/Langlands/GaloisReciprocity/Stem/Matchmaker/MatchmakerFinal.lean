module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Matchmaker
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Forge.Hearth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Liner
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SpindleWireAPI.SpindleWireClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WireMatch.WireMatchClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WarmAPI.WarmClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Stem

open ArithmeticIntersections Arith Mixed FundamentalCurve Winding

/-- Atlas arithmetic match, via Epoch and WireMatch. -/
theorem Matchmaker.proved : Matchmaker := by
  let := WarmAPI.proved
  let := SpindleWireAPI.proved
  let := Finish.avgHubAPI
  let := Finish.dualSpindleAPI
  let := HaveCanSpec.proved
  let := HaveTiltTrick.proved
  let := TapeMap.LabelAPI.proved
  let := AtlasAmplifyAPI.proved
  exact Forge.matchmaker (Forge.blaze_of (@WarmAPI.warm _))
    (by intro _ T _ _; exact Liner.lining T)
    (by intro _ _ _ hs F _ hw; exact SpindleWireAPI.spindleWire hs hw F)
    WireMatch.proved

end OAI.NumberTheory.Langlands.GaloisReciprocity.Stem
