module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Limit
import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.Tensor.Dilate
import OAI.NumberTheory.Langlands.Tensor.Price.Compare

/-!
# Scores under dilations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

open Filter
open scoped Topology

variable [ScoreAPI] {X Y K α : Type} [Field K] [Finite α]
  {τ : Tariff K} {p : Price X K}

theorem along_score (hp : p.Law τ) (f : Y → X) {A : Format Y α}
    (t : α → K) {σ} (hσ : A.LocalSum σ) :
    (p.along f).score A t σ = p.score (A.map f) t σ := by
  refine eq_of_forall_ge_iff fun b => ?_
  rw [(hp.along f).score.sector_id _ hσ b, hp.score.sector _ _ hσ b]
  simp only [Price.along_eval, Format.map_pi]

variable [SMul ℝ X] {r : ℝ} {A : Format X α} {σ : α → ℝ}

theorem rescale_score (hp : p.Law τ) (hr : 0 < r) (t : α → K) (hσ : A.LocalSum σ) :
    (p.rescale r).score A t σ =
      ↑r * p.score (A.map (r⁻¹ • ·)) t (fun i => r⁻¹ * σ i) := by
  rw [← along_score hp _ _ (hσ.mul _), ← Price.scale_score _ hr]
  simp only [Price.rescale, mul_inv_cancel_left₀ hr.ne']

theorem homogeneous_score (hp : p.Law τ) (hh : p.Homogeneous)
    (hr : 0 < r) (t : α → K) (hσ : A.LocalSum σ) :
    p.score (A.map (r • ·)) t (fun i => r * σ i) = ↑r * p.score A t σ := by
  rw [← along_score hp _ _ (hσ.mul _), hh r hr]
  exact Price.scale_score _ hr _ _ _

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
