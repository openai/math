module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff

/-! Finite tests on a strictly positive tester stencil
work for *every* pencil. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open DG Lab

class QuotedFundingAPI : Prop where
  funded [Probe.FundingAPI]
    {ι σ : Type} [Fintype σ] {S : Test ι} {n : ℕ}
    {g : σ → ℕ} {s : Stencil σ ι} {C : DGCat.{0}} [Stable C]
    {P : Price C.triCat} {u} {Q} (α : S.Pencil g s) :
    S.Rich n → s.Full → (∀ j, S.cone.Pos (qr (s.dir j))) → P.Complete →
    u ∈ Probe.upper → S.QuotedAt P (s.route u) Q →
    Probe.Funded g (Probe.gauge g) (α.evals C) P Q u

end OAI.NumberTheory.Langlands.LatticeModifications.Test
