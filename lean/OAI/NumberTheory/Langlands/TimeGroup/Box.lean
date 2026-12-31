module

public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
import OAI.NumberTheory.Langlands.LieAlg.LieExp

/-! Boxes are closed. -/

public section
namespace OAI.NumberTheory.Langlands.TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem expBox_mono {r s : ℝ} (h : r ≤ s) : expBox (G := G) r ⊆ expBox s :=
  fun _ ⟨ht,X,hX,he⟩ ↦ ⟨ht.trans h, X, hX.trans h, he⟩

variable [IsMatrixLie G]

theorem one_mem_expBox {r : ℝ} (h : 0 ≤ r) : (1 : TimeGroup G) ∈ expBox r :=
  ⟨by simpa, 0, by simpa, LieAlg.exp_zero⟩

theorem isClosed_expBox (r : ℝ) : IsClosed (expBox (G := G) r) := by
  have ht : IsClosed {z : TimeGroup G | |z.1.toAdd| ≤ r} :=
    isClosed_le (by fun_prop) continuous_const
  suffices h : IsClosed {g : G | ∃ X, ‖X‖ ≤ r ∧ LieAlg.exp X = g} from
    ht.inter (h.preimage continuous_snd)
  have hh := ((isCompact_closedBall (0 : LieAlg G) r).image LieAlg.continuous_exp).isClosed
  simpa only [Set.image, Metric.mem_closedBall, dist_zero_right] using hh

end OAI.NumberTheory.Langlands.TimeGroup
