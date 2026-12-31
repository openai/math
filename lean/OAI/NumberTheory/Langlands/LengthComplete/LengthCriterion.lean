module

public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.RankedCriterion

namespace OAI.NumberTheory.Langlands

open Filter Topology
open scoped Ac

variable {C : Ac} [Abel C] [Measured C]

/-- Get length completeness by taking approximate colimits of quotients and approximate
limits of subobjects, both measured on just one side. -/
public theorem LengthComplete.of_chains
    (direct : ∀ (X : ℕ → C) (f : ∀ n, Mor (X n) (X (n+1))), (∀ n, (f n).Epic) →
      ∃ (Y : C) (g : ∀ n, Mor (X n) Y),
        (∀ n, f n ≫ₐ g (n+1) = g n) ∧ Tendsto (fun n => (len C).sb (g n).ker) atTop (𝓝 0))
    (inverse : ∀ (X : ℕ → C) (f : ∀ n, Mor (X (n+1)) (X n)), (∀ n, (f n).Monic) →
      ∃ (Y : C) (g : ∀ n, Mor Y (X n)),
        (∀ n, g (n+1) ≫ₐ f n = g n) ∧ Tendsto (fun n => len C (g n).range.quot) atTop (𝓝 0)) :
    LengthComplete C := by
  refine lengthComplete_iff.mpr fun X => RankMetric.complete_of_chains ?_ ?_
  · intro S h
    obtain ⟨Y, g, comm, t⟩ := direct _ _ fun n => Sb.quotOfLE_epic (h (Nat.le_succ n))
    refine ⟨((S 0).proj ≫ₐ g 0).ker, tendsto_iff_dist_tendsto_zero.mpr (t.congr' ?_)⟩
    refine Eventually.of_forall fun n => ?_
    have e : (S 0).proj ≫ₐ g 0 = (S n).proj ≫ₐ g n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [ih, ← comm n, ← Mor.seq_assoc, Sb.proj_quotOfLE]
    have le := (S n).proj.ker_le_seq (g n)
    rw [Sb.ker_proj] at le
    dsimp only
    rw [e, Sb.dist_eq, Length.sbDist, sup_eq_right.mpr le, inf_eq_left.mpr le,
      Mor.ker_seq, Length.sb_pull, Sb.ker_proj, Mor.epic_iff_range.mp (S n).proj_epic,
      inf_top_eq, add_sub_cancel_right]
  · intro S h
    obtain ⟨Y, g, comm, t⟩ := inverse (fun n => (S n).obj) _
      fun n => Sb.ofLE_monic (h (Nat.le_succ n))
    refine ⟨(g 0 ≫ₐ (S 0).incl).range, tendsto_iff_dist_tendsto_zero.mpr (t.congr' ?_)⟩
    refine Eventually.of_forall fun n => ?_
    have e : g 0 ≫ₐ (S 0).incl = g n ≫ₐ (S n).incl := by
      induction n with
      | zero => rfl
      | succ n ih => rw [ih, ← comm n, Mor.seq_assoc, Sb.ofLE_incl]
    have le := (g n).range_seq_le (S n).incl
    rw [Sb.range_incl] at le
    dsimp only
    rw [e, Sb.dist_eq, Length.sbDist, sup_eq_left.mpr le, inf_eq_right.mpr le,
      Mor.range_seq, Length.sb_push_monic _ (S n).incl_monic, eq_sub_iff_add_eq',
      Length.sb_add_quot]
    rfl

end OAI.NumberTheory.Langlands
