module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveResidual.Residual
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchGate
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchSupply
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveUnaryGates.proved : HaveUnaryGates := by
  constructor
  intro B _ _ T _ _ L
  have := HaveSpectrum.proved
  have := EvalPointKit.proved B.R
  have := Arith.TotalOnKit.proved B.R
  have := Arith.SlopeTensor.proved B.R
  have := HaveResidual.proved
  have := spot_proved B.R
  have := HaveLevelScores.proved
  have := HaveCompression.proved
  have := Transverse.BaseStrongOpAPI.proved
  have := Shadow.Rung.stations L L.structured
  have := Shadow.Dial.normal (L := L)
  have : T2Space L.ground.Pt := inferInstanceAs (T2Space L.CompactPt)
  exact Shadow.Latch.gates L.frame_good (Shadow.Latch.profile L.compress
    (Transverse.BaseStrongOpAPI.strong B) L.structured)
