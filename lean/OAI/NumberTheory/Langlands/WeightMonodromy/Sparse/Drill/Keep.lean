module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Ban
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Grown

import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.RelA.RelABasic

/-!
# Keeping permitted edges

The edge family is still balanced after deleting total weight loss.
We record also a one-sided property of the slot layout with respect
to the high vertices.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Restr Incidence

private theorem restrict_balanced {L : Type*} [Lattice L] [BoundedOrder L]
    {ι : Type*} [Fintype ι] {r : L → ℝ} {V : ι → L} {m : ι → ℝ} {ε δ}
    (h : Balanced r V m ε)
    (P : ι → Prop) [DecidablePred P] (hl : ∑ i with ¬ P i, m i ≤ δ) :
    Balanced r (fun i : Subtype P => V i) (fun i => m i) (ε + δ) := by
  have h0 : 0 ≤ ∑ i with ¬ P i, m i := Finset.sum_nonneg (fun i _ => h.nonneg i)
  refine ⟨fun i => h.nonneg i, ?_, ?_⟩
  · have he : ∑ i with P i, m i = ∑ i : Subtype P, m i :=
      Finset.sum_subtype _ (by simp) _
    rw [← he, abs_le]
    obtain ⟨h₁, h₂⟩ := abs_le.mp h.total
    have he' := Finset.sum_filter_add_sum_filter_not Finset.univ P m
    constructor <;> linarith only [h₁, h₂, he', hl, h0]
  · intro s
    have he := h.error (s.map (Function.Embedding.subtype P))
    rw [Finset.sup_map, Finset.sum_map] at he
    exact he.trans (le_add_of_nonneg_right (h0.trans hl))

variable {d : Drill} (hd : d.Valid)
include hd

namespace Valid

open Classical in
theorem balanced_kept {g : d.K₀.G} {E} (hg : d.Grown g E) (ban) :
    Balanced d.ℓ.sb
      (fun k : {k : (d.low g).Vert × d.high.Vert // d.Permit g ban k.1 k.2} =>
        E k.val.1 k.val.2)
      (fun k => d.flows g k.val.1 k.val.2)
      (d.error + d.loss ban) :=
  restrict_balanced hg.edges _ (hd.lost g ban)

theorem slot_supported :
    d.slot.Supported (fun i => d.U (d.proj i)) := by
  intro i
  change (bipro.split _).block i ≤ (d.p.slotPack d.z d.Q d.a d.b).asRel.pull _
  rw [RelA.asRel_pull, ← Mor.push_le_iff, bipro.split_block, ← Mor.range_seq,
    PlaceDiagram.slotPack, bipro.incl_desc]
  exact hd.point_le_U _

end Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
