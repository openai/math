module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Limit
import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Continuity
import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Change
import OAI.NumberTheory.Langlands.Tensor.Price.Compare
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-!
# Scores under reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

open Filter
open scoped Topology

theorem scoredReduction_of_score [ScoreAPI] : ScoredReduction := by
  intro X K L R _ _ _ _ _ p q τ f g hp _ h α _ A σ hσ t
  refine ⟨h.law.score_le_of_ring hp _ _ h.eval_le t hσ, ?_⟩
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ τ, (p.rescale r⁻¹).Law τ :=
    pos.mono fun _ hr => ⟨_, (hp.along _).scale (inv_pos.mpr hr)⟩
  have lim : Tendsto (fun r : ℝ => (p.rescale r⁻¹).score A (f ∘ t) σ) (𝓝[>] 0)
      (𝓝 (q.score A (g ∘ t) σ)) := by
    refine tendsto_score ?_ he h.law hσ t
    intro _ _ B u
    simp only [Price.rescale_eval, inv_inv]
    exact h.tendsto_eval B u
  refine lim.congr' (pos.mono fun r hr => ?_)
  simpa only [inv_inv] using rescale_score hp (inv_pos.mpr hr) (f ∘ t) hσ

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
