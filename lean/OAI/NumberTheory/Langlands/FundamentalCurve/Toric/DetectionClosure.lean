module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DetectionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PickReturn
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Knot.KnotProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Rake
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearChain
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearJetProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxProof

/-!
# Detection closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

theorem detectionClosure [HaveCanSpec] [RawAPI] [AxesAPI] [StampAPI] [TwistAPI] :
    HaveDetection := by
  intro B _ _ s r G _ _ S σ ok
  have L {w} (hw : 0 < w) := AxesAPI.law r hw.le
  have tr {w} (hw : 0 < w) := TwistAPI.translation (L hw) ok
  have shear := (Rake.of_jet r S L ok (fun h c => (tr h c).toTwistLaw) (shearJet r)).shears
  exact pick_return (Knot.pickers r Knot.knots) shear L tr
    (fun h => StampAPI.printed h (L h) (AxesAPI.local_law r _) ok)
    B.weight_prime (fun p => taxKit p)
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
