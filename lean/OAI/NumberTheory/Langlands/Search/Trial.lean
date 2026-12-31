module

public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Data.EReal.Operations

/-!
# Trial inequality for sampled degrees

Used in P1 fixed:pairing (and P7). A way of expressing and passing to the limit
the necessary consequences of minimization on the whole register, without
taking suprema, capping the optimizer at continuity levels, or evaluating integrals
depending on two varying cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Trial inequality for a base degree `d`, an extra charge `q`, and a candidate slope
distribution `p`. Given a cut `v` and a strike, we find a trial subcut `u` with control
on the price increment by integrating the clipped `p` inside `v`.

If `p` is HN on an ambient lattice, the inequality follows because HN upon
restriction is dominated by restricted HN. In the limit we will also get Trial. -/
def Trial (d : L → EReal) (q : L → ℝ) (p : Score L) : Prop :=
  ∀ t v, ∃ u ≤ v, d v + ↑(q v) ≤
    (d u + ↑(q u)) + ↑((p ⊓ .constant t).pair (.ind v) - t * rk u)

variable {d : L → EReal} {q : L → ℝ} {p : Score L}

/-- High strike where augmented trial costs are already nonpositive.
For a bound no less than the top score this gives majorization by pairing with p.
Also useful with a lower bound strike and capped revenue as charge. -/
theorem Trial.high (h : Trial d q p) (t) (ht : ∀ u, d u + q u ≤ ↑(t * rk u))
    (v) : d v + q v ≤ ↑((p ⊓ .constant t).pair (.ind v)) := by
  obtain ⟨u, _, hu⟩ := h t v
  refine hu.trans ((add_le_add_left (ht u) _).trans ?_)
  rw [← EReal.coe_add, add_sub_cancel]

theorem trial_increment : Trial d q p ↔
    ∀ t v, ∃ u ≤ v, d v + ↑(q v - q u) ≤
      d u + ↑((p ⊓ .constant t).pair (.ind v) - t * rk u) := by
  unfold Trial
  refine forall_congr' fun t => forall_congr' fun v => exists_congr fun u =>
    and_congr_right fun _ => ?_
  symm
  rw [← (EReal.addLECancellable_coe (q u)).add_le_add_iff_right]
  rw [add_assoc, ← EReal.coe_add, sub_add_cancel, add_right_comm (d u)]

end OAI.NumberTheory.Langlands.Search
