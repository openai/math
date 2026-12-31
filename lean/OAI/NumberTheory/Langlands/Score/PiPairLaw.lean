module

public import OAI.NumberTheory.Langlands.PiScoreLaw
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Joint law for scores on a product
-/

public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Score

open Combinatorics.Langlands

variable {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
  [∀ i, Ranked (L i)] [∀ i, CutOK (L i)] [Fintype ι]

theorem pairLaw_eq_sum (F G : Score (∀ i, L i)) :
    F.pairLaw G = ∑ i, (F.coord i).pairLaw (G.coord i) := by
  refine F.pairLaw_unique G ⟨inferInstance, fun s t => ?_⟩
  rw [measureReal_def, Measure.finsetSum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), rk_pi]
  exact Finset.sum_congr rfl (fun i _ =>
    (F.coord i).pairLaw_real_Ici_prod_Ici (G.coord i) s t)

end OAI.NumberTheory.Langlands.Score
