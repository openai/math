module

public import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Measure of a cut split by a meter
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open MeasureTheory Set Filter Topology
open scoped ENNReal RankMetric

variable {α S : Type*} [Lattice α] [BoundedOrder α] [Ranked α] [MeasurableSpace S]
  {m : Meter α S} {x : α}

lemma meter_cut (h : m.Splits x) (z : rk (⊥ : α) = 0) :
    ∃ μ : Measure S, ∀ s, MeasurableSet s → μ s = ENNReal.ofReal (rk (x ⊓ m.cell s)) := by
  let := Ranked.metricSpace α
  let r (s) := rk (x ⊓ m.cell s)
  have nn (s) : 0 ≤ r s := z ▸ rk_mono bot_le
  have add {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (d : Disjoint s t) :
      r (s ∪ t) = r s + r t := by
    dsimp only [r]
    rw [h.inf_cell_union hs ht, ← add_zero (rk _), ← z,
      ← ((m.cell_disjoint hs ht d).mono (inf_le_right (a := x))
        (inf_le_right (a := x))).eq_bot, rk_sup_add_rk_inf]
  refine ⟨Measure.ofMeasurable (fun s _ => ENNReal.ofReal (r s))
    (by simp [r, z, m.cell_empty]) ?_, Measure.ofMeasurable_apply⟩
  intro f hf pair
  have ha (n) : MeasurableSet (accumulate f n) := .iUnion fun _ => .iUnion fun _ => hf _
  have lim := m.tendsto_cell_iUnion ha monotone_accumulate
  rw [iUnion_accumulate] at lim
  have lim' := ENNReal.tendsto_ofReal (continuous_rk.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).inf_nhds lim))
  refine tendsto_nhds_unique lim' (((ENNReal.tendsto_nat_tsum _).comp
    (tendsto_add_atTop_nat 1)).congr ?_)
  intro n
  change (∑ i ∈ Finset.range (n+1), ENNReal.ofReal (r (f i))) =
    ENNReal.ofReal (r (accumulate f n))
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    have dis : Disjoint (accumulate f n) (f (n+1)) :=
      disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun le =>
        pair (Nat.lt_succ_of_le le).ne
    rw [Finset.sum_range_succ, ih, accumulate_succ, add (ha _) (hf _) dis,
      ENNReal.ofReal_add (nn _) (nn _)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
