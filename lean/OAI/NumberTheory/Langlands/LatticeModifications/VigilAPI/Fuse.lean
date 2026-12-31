module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.PayAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.VigilAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.LatticeModifications.VigilProof
import OAI.NumberTheory.Langlands.LatticeModifications.DepositPay
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.EscrowAPI.EscrowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunnyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.QuotedFundingAPI.QuoteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DrawShadowAPI.CanvasClosure

/-! Ward finale modulo shared APIs. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Teller PIT Wall.Counter

public theorem VigilAPI.fuse
    [DG.RoofLaw]
    [Test.TariffProof.Supply] [Probe.PencilAPI] [Probe.ComparisonAPI] [Probe.PricingAPI]
    [Probe.FundingAPI]
    [CanvasLaw] [CastLaw] [Test.PushLaw] [Test.TariffLaw] [CoinLaw]
    [AngleLaw] [BerthLaw] [DepositLaw]
    [Lab.BookLaw] [Price.InitialAPI] [SealLaw] :
    VigilAPI ∧ PayAPI := by
  let := GlimmerAPI.proved
  let := ReliefAPI.byGlimmer
  let := Test.QuotedFundingAPI.proved
  let := DrawShadowAPI.proved
  let := EscrowAPI.proved
  let := PayAPI.proved
  exact ⟨VigilAPI.proved,inferInstance⟩

end OAI.NumberTheory.Langlands.LatticeModifications
