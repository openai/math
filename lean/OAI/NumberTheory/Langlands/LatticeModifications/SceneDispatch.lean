module

public import OAI.NumberTheory.Langlands.Marquee
public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import OAI.NumberTheory.Langlands.BulkTail
import OAI.NumberTheory.Langlands.UFProject

/-! # Pack lemma -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG Probe

namespace Metal

theorem compact [Price.Brody] [BUP.Law] [PricingAPI] [ComparisonAPI] [FundingAPI]
    {I σ : Type} (U : UFrame I) [U.CI] [Fintype σ] {M : I → Metal}
    (m : ∀ i, (M i).Good) (d : σ → ℕ)
    {w : σ → ℂ} (h : w ∈ upper) : Compact U m d w := by
  let P : BUP.Firms (fun i => (M i).C) :=
    fun i => ⟨(M i).price,(m i).complete⟩
  have n : (bup U M).MatchesNow P.plain := matchesNow ..
  have t := n.panel_rational d h
  exact ⟨t, (n.reports_rational h t).shows⟩

end Metal

theorem dispatch [Price.InitialAPI] [PricingAPI] [BUP.Law] [Lab.BookLaw]
    [Price.Brody] [ComparisonAPI] [FundingAPI]
    [RoofLaw] [SubLine.PatchAPI.{0}] :
    PackLaw where
  initial := inferInstance
  pricing := inferInstance
  ultra := inferInstance
  book := inferInstance
  compact := @fun _ _ _ _ _ _ _ _ m d _ h => Metal.compact _ m d h
  bulk := @fun _ _ U _ _ M _ x h => (Metal.matchesNow U M).tail_bulk x h

end OAI.NumberTheory.Langlands.LatticeModifications
