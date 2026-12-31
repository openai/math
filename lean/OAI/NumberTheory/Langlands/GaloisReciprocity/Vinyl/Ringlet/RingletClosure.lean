module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet.RingletTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverRealizationAPI.RealizeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.OC.BaseClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.OC.TransportClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeparationTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stabilize
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.StockClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Reverse component closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet

open ArithmeticIntersections Arith FundamentalCurve

/-- Reverse component recognition. -/
theorem component : Component := by
  have := HaveTiltTrick.proved
  have := HaveCanSpec.proved
  have := separationTransport
  have := OC.baseAPI
  have := OC.transport
  have := ExistsECAPI.proved
  have := EvalRank.proved
  have := EvalMPAPI.proved
  have := TapeMap.PhaseAPI.proved
  apply relay
  have := HaveStabCompat.proved
  have := HaveSpectrum.proved
  have := EvalGapKit.proved
  have := TangentAPI.proved
  have := Fwd.stock
  have := HaveComponent.proved
  have := HaveTower.proved
  have := TowerAPI.proved
  have := SingleLevelActionAPI.proved
  have := Jet.SetupAPI.proved
  have := Jet.MotionAPI.proved
  have := KernelAPI.proved
  have := OptimizationAPI.proved
  have := HaveTapeSource.proved
  have := CoverRealizationAPI.proved
  intro B _ G _ _ _ _ _ _ m _ L t ht l hl
  have := IsLie.isCompactLie G
  obtain ⟨T,_⟩ := HaveTower.valid B
  exact pointwise T (Fwd.Pose.stabilizedCore T) m (serves T ht hl hl.source_good.optimizerLaws)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
