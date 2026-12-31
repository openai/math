module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.Rank
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Grouping
import OAI.NumberTheory.Langlands.OC.WindowProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Extract
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sample
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.PricesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Aligned
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Flight
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.CrossProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ValuationProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.FrobLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawClosure

/-!
# Extraction closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp ArithmeticIntersections OC

variable [Arith.HaveCanSpec] [Arith.HaveGroupingKit]
  [WireAPI] [RankAPI] [PathAPI] [AdeleBoxBound]

theorem axesClosure : AxesAPI := by
  let := rawAPI
  let := proveWinAPI
  let := sideAPI
  let := proveGroupGapAPI
  exact axesAPI

theorem extractClosure [TwistAPI] : ExtractAPI := by
  have : SectorTwist := by
    constructor
    intro R u ι _ v g t
    let := Fintype.ofFinite ι
    rw [Arith.manyTwist_apply, g.twist t]
  let := axesClosure
  let := rawAPI
  let := proveWinAPI
  let := sideAPI
  let := proveGroupGapAPI
  let := crossAPI
  let := openAPI (fun _ => inferInstance)
  let := proveWindowAPI
  let := loadProof
  let := landingProof
  let := pricesProof
  let := sampleProof
  exact extractProof

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
