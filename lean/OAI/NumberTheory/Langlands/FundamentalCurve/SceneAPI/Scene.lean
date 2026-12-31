module

public import OAI.NumberTheory.Langlands.SceneAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAssembly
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

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet

attribute [local instance]
  GenericAPI.proved SlotJetAPI.proved SetupAPI.proved PacketAPI.proved KernelAPI.proved
  SingleLevelActionAPI.proved BandAPI.proved KernelDeterminationAPI.proved
  HaveLieSpectrum.proved contactTheory braidPrepTheory

public theorem SceneAPI.proved : SceneAPI := by
  exact sceneAPI

end OAI.NumberTheory.Langlands.FundamentalCurve
