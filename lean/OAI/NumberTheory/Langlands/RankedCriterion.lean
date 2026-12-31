module

public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.MetricSpace.Cauchy

/-! Monotone criterion for completeness in a ranked lattice. -/

namespace OAI.NumberTheory.Langlands

open Filter Topology RankMetric

variable {α : Type*} [Lattice α] [Ranked α] [MetricSpace α] [RankMetric α]

private def spanTail (x : ℕ → α) (n : ℕ) : ℕ → α
| 0 => x n
| k+1 => x n ⊔ spanTail x (n+1) k

/-- For lattice completeness in rank metric it's enough to converge ascending and descending
chains. We pass to a fast subsequence and take finite tail joins, yielding an asymptotically
close descending chain. -/
public theorem RankMetric.complete_of_chains
    (up : ∀ x : ℕ → α, Monotone x → ∃ a, Tendsto x atTop (𝓝 a))
    (dn : ∀ x : ℕ → α, Antitone x → ∃ a, Tendsto x atTop (𝓝 a)) :
    CompleteSpace α := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨e, anti, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨φ, hφ, fast⟩ := hu.subseq_mem fun n =>
    Metric.dist_mem_uniformity (sub_pos.mpr (anti (Nat.lt_succ_self n)))
  let x := u ∘ φ
  change ∀ n, dist (x (n+1)) (x n) < e n - e (n+1) at fast
  have inc (n) : Monotone (spanTail x n) := by
    refine monotone_nat_of_le_succ fun k => ?_
    induction k generalizing n with
    | zero => exact le_sup_left
    | succ k ih => exact sup_le_sup_left (ih _) _
  choose y hy using fun n => up _ (inc n)
  have fall : Antitone y := by
    refine antitone_nat_of_succ_le fun n => ?_
    exact le_of_tendsto_of_tendsto' (hy (n+1)) ((hy n).comp (tendsto_add_atTop_nat 1))
      fun k => le_sup_right
  obtain ⟨a, ha⟩ := dn _ fall
  refine ⟨a, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop (ha.congr_dist ?_)⟩
  refine squeeze_zero (fun _ => dist_nonneg) (g := e) ?_ zero
  intro n
  refine le_of_tendsto' ((hy n).dist (tendsto_const_nhds (x := x n))) fun k => ?_
  induction k generalizing n with
  | zero => simpa [spanTail] using (pos n).le
  | succ k ih =>
    have h := (le_add_of_nonneg_right dist_nonneg).trans
      (dist_sup_add_dist_inf (x n) (spanTail x (n+1) k) (x n) (x n))
    rw [sup_idem, dist_self, zero_add] at h
    exact h.trans <| (dist_triangle _ (x (n+1)) _).trans <|
      (add_le_add (ih _) (fast n).le).trans (add_sub_cancel ..).le

end OAI.NumberTheory.Langlands
