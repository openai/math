module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveIntegral

import OAI.NumberTheory.Langlands.FundamentalCurve.IntegralAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.VolumeGeometry.GeometryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Integrality
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ExactWavesProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSetupAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup

/-! Closure: integrality of wave multiplicities. -/

open OAI.NumberTheory.Langlands.ArithmeticIntersections OAI.NumberTheory.Langlands.FundamentalCurve

attribute [local instance]
  HaveTapeTransfer.proved
  modesTheory
  KernelAPI.proved
  VolumeGeometry.proved
  MatrixVolume.integralityTheorem
  haveWave
  exactWavesTheory
  LevelSetupAPI.proof
  SetupPricesAPI.proof
  Jet.SetupAPI.proved

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem HaveIntegral.proved : HaveIntegral := by
  exact haveIntegral

end OAI.NumberTheory.Langlands.FundamentalCurve
