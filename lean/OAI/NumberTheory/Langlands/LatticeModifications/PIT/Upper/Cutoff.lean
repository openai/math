module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open Supply

variable {I : Type} (M : Machine I) {s : Station I}


open Filter

/-- Permanent last marker gives a final stamp with payment 1. -/
theorem cutoff (w : WellStocked s.U s.K s.F) :
    ∃ t : Stamp M, t.Final s := by
  obtain ⟨l,d⟩ := w.has_heading
  let m := fun i => (l i).last s.F
  have h : FinalMarker s.U s.K s.F m := d.leading.finalMarker
  choose a k using fun i => (M.bench i).has_rank _ (inv_pos.mpr (s.unit_pos m i)).le
  refine ⟨⟨m,a⟩, ⟨⟨?_,?_⟩, ?_, h.roleSpare, ?_⟩, fun A v g => h.later A g v.valid⟩
  · exact h.valid.mono fun _ h => h.2
  · exact h.valid.mono fun _ h => h.1.2.2
  · filter_upwards [h.valid,d.1.eventually (eventually_ge_atTop s.batch)] with i f n
    exact ⟨f.1,fun _ => n⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards with i
    show 1 = s.unit m i * (M.bench i).rank (a i)
    rw [k, mul_inv_cancel₀ (s.unit_pos m i).ne']

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
