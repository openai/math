module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.QuotedFundingAPI.QuoteAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
import OAI.NumberTheory.Langlands.Probe.Pencil.PencilCompare

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open Probe.Pencil

public theorem QuotedFundingAPI.proved
    [DG.RoofLaw] [TariffProof.Supply] [Probe.PencilAPI]
    [Probe.ComparisonAPI] [Probe.PricingAPI] :
    QuotedFundingAPI := by
  constructor
  intro _ ι σ _ S n g s C _ P u Q α rich full pos hp hu q
  let p : {p : Price C.triCat // p.Complete} := ⟨P,hp⟩
  have a := TariffProof.positive rich α.staged full pos
  have e : eyes α.arm C = α.evals C := by
    funext x
    rw [eyes, beam, α.arm_ob]
  have m := a.model p
  rw [e] at m
  rw [q full pos α m u hu rfl, ← e]
  exact a.funded p hu

end OAI.NumberTheory.Langlands.LatticeModifications.Test
