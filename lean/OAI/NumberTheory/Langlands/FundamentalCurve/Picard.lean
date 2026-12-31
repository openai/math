module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Assemble
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Splitter
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Twists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.CategoryTheory.Langlands.WitnessClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SplitLevelAPI.SplitClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ContinuationClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.SimultaneousClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Phase
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.GlobalClosure
import OAI.NumberTheory.Langlands.Explicit.Uniqueness
import OAI.NumberTheory.Langlands.ArtinClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSlice.Slice
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldAPIClosure

/-! Closure: Picard and Weil assembly. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands ArithmeticIntersections

attribute [local instance]
  Arith.EvalRank.proved
  Arith.HaveCanSpec.proved
  Arith.HaveTiltTrick.proved
  Arith.haveGroupingKit
  KernelAPI.proved
  OptimizationAPI.proved
  HaveTapeSource.proved
  Transverse.BaseTailsAPI.proved
  Transverse.BaseStrongAPI.proved
  witnessAPI
  artinLevelAPI
  TowerAPI.proved
  SplitLevelAPI.proved
  LevelSplitAPI.proved
  HaveStabCompat.proved
  HaveRestoration.proved
  PNT.heckePNT
  localReciprocity
  globalWeilLaws weilComparison weilLocalization
  Explicit.uniqueness
  artinTheory
  HaveSlice.proved
  haveWave
  Wave.fieldAPI

public theorem Picard.proved : HavePicard ∧ HavePicardTrace ∧ HaveWeilMap := by
  refine Picard.assemble (fun _ => Picard.recognize)
    (fun T => Picard.splitter T (Picard.lens _) Jet.PhaseTheorem.proved Sensors.havePicard)

public theorem havePicard : HavePicard :=
  Picard.proved.1

end OAI.NumberTheory.Langlands.FundamentalCurve
