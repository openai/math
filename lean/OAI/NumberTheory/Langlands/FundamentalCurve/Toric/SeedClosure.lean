module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedAPI.Seed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.StampAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.Rank
public import OAI.NumberTheory.Langlands.PlacesBoxBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFinite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.Optimization.Langlands.Thermal.Packing
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedJoin
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DetectionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeparationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ExtractClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawClosure

/-!
# Seed closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open Optimization.Langlands

open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp ArithmeticIntersections Arith OC

theorem seedClosure [TwistAPI] [StampAPI]
    [HaveGroupingKit]
    [WireAPI] [RankAPI] [PathAPI] [AdeleBoxBound]
    [HaveSun] [HaveFinite] [EN.ReadingComparisonResults]
    (pack : Thermal.Packing.{0}) :
    SeedAPI := by
  let := axesClosure
  let := rawAPI
  exact seedJoin pack separationClosure detectionClosure

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
