module

public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration

/-!
# Indicators generate the score cone
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Score2

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

lemma ind_dist_sq_eq_rdist (x y : L) : dist (ind x) (ind y) ^ 2 = rdist x y := by
  exact sq_dist_ind ..

lemma cont_ind [MetricSpace L] [RankMetric L] : Continuous (ind : L → Score2 L) := by
  simpa using continuous_dilate_ind (L := L) zero_le_one

/-- For a cone containing the constants, it suffices for density to
contain indicators of a rank-dense collection of cuts. -/
theorem dense_of_ind_dense [MetricSpace L] [RankMetric L] {s : Set (Score2 L)}
    (hc : GeoConvex s) (hs : ∀ x ∈ s, ∀ t, 0 < t → x.scale t ∈ s)
    (hk : ∀ a, constant a ∈ s)
    (hi : Dense {x | ind x ∈ s}) : Dense s := by
  refine dense_of_ind hc (fun a => subset_closure (hk a)) (fun i t ht => ?_)
  rcases ht.eq_or_lt with rfl | ht'
  · rw [zero_dilate]; exact subset_closure (hk 0)
  · exact hi.induction (fun x h => subset_closure (by rw [dilate_eq]; exact hs _ h t ht'))
      (isClosed_closure.preimage (continuous_dilate_ind ht)) i

end Score2

end OAI.NumberTheory.Langlands
