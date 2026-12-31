module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Paid
import OAI.NumberTheory.Langlands.FundamentalCurve.Pay
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI.Generic
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotJetAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BandAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.KernelDeterminationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidPrepClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDepthPair.DepthPair
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet

attribute [local instance]
  GenericAPI.proved SlotJetAPI.proved SetupAPI.proved PacketAPI.proved KernelAPI.proved
  SingleLevelActionAPI.proved BandAPI.proved KernelDeterminationAPI.proved
  HaveLieSpectrum.proved contactTheory braidPrepTheory prelimTheory ResolutionAPI.proved_false
  SlopeTensor.proved TotalOnKit.proved HaveDepthPair.proved TransitionAPI.proved scalarLevelAPI
  artinLevelAPI PNT.primeTheorem HaveTiltTrick.proved haveGroupingKit

public theorem HavePaid.proved : HavePaid := by
  exact { tight k v _ _ hs ht := pay k v hs ht }

end OAI.NumberTheory.Langlands.FundamentalCurve
