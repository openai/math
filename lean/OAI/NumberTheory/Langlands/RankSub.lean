module

public import OAI.NumberTheory.Langlands.DegreeAlgebra
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Closed sublattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

/-- A bounded sublattice, closed for the rank metric. -/
structure IsRankSub (s : Set L) : Prop where
  bot_mem : ⊥ ∈ s
  top_mem : ⊤ ∈ s
  sup_mem : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s
  inf_mem : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s
  closed : letI := Ranked.metricSpace L; IsClosed s

theorem IsRankSub.isClosed {s : Set L} (hs : IsRankSub s)
    [m : MetricSpace L] [RankMetric L] : IsClosed s := by
  cases (metric_eq_ranked (m := m))
  exact hs.closed

namespace Degree

open scoped Classical in
/-- Degree imposing the constraint to lie in s. -/
def barrier {s : Set L} (hs : IsRankSub s) : Degree L where
  toFun x := if x ∈ s then 0 else ⊥
  bot := ite_eq_left hs.bot_mem
  top_ne_bot := by simp [hs.top_mem]
  bounded := ⟨0, fun _ => by split <;> simp⟩
  supermod := by
    intro x y
    by_cases hx : x ∈ s
    · by_cases hy : y ∈ s
      · simp [hx, hy, hs.sup_mem hx hy, hs.inf_mem hx hy]
      · simp [hx, hy]
    · simp [hx]
  usc := by
    let := Ranked.metricSpace L
    intro x t ht
    dsimp only at ht ⊢
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx] at ht
      exact Filter.Eventually.of_forall fun _ => by split; exact ht; exact bot_le.trans_lt ht
    rw [ite_eq_right hx] at ht
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds (show x ∈ sᶜ from hx)] with y hy
    rwa [ite_eq_right (show y ∉ s from hy)]

open scoped Classical in
theorem barrier_apply {s : Set L} (hs : IsRankSub s) (x : L) :
    barrier hs x = if x ∈ s then 0 else ⊥ := rfl

@[simp] theorem total_barrier {s : Set L} (hs : IsRankSub s) :
    (barrier hs).total = 0 := by
  apply EReal.coe_eq_coe_iff.mp
  simp [barrier_apply, hs.top_mem]

end Degree
end OAI.NumberTheory.Langlands
