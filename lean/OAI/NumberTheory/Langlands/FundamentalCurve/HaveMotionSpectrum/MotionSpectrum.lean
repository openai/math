module

public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.RunAPI
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension

import OAI.NumberTheory.Langlands.MotionAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.RunAPI.Run
import OAI.NumberTheory.Langlands.FundamentalCurve.BesselAPI.BesselAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SaturationAPI.SaturationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.ClosureFocusAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.ActionAPI
import OAI.NumberTheory.Langlands.Base.BaseScalar

/-! Closure: HaveMotionSpectrum. -/

open OAI.NumberTheory.Langlands.ArithmeticIntersections OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance]
  haveWave
  RunAPI.proved
  BesselAPI.proof
  SaturationAPI.proof
  modesTheory
  FocusAPI.proof
  SetupPricesAPI.proof
  Jet.SetupAPI.proved
  OptimizationAPI.proved
  heightAPI

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED

public theorem HaveMotionSpectrum.proved
    [Division] [Division.Laws] [PencilExtension.{0}] [AttainmentAPI] :
    HaveMotionSpectrum := by
  exact haveMotionSpectrum (fun B _ => B.heightScalar_valid)

end OAI.NumberTheory.Langlands.FundamentalCurve
