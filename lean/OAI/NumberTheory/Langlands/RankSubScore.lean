module

public import OAI.NumberTheory.Langlands.Score.ProjectionDefs
import OAI.NumberTheory.Langlands.RankHomLimit

/-! # Flags over closed sublattices -/

public section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {s : Set L}

namespace IsRankSub

open Topology.Langlands

open scoped RankMetric

variable (hs : IsRankSub s)
include hs

theorem sSup_mem {u : Set L} (h : u ⊆ s) : sSup u ∈ s := by
  classical
  let := Ranked.metricSpace L
  rw [sSup_eq_iSup' u]
  apply hs.isClosed.mem_of_tendsto (tendsto_finset_sup _)
  apply Filter.Eventually.of_forall
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact hs.bot_mem
  | @insert x t _ ih =>
    rw [Finset.sup_insert]; exact hs.sup_mem (h x.property) ih

theorem sInf_mem {u : Set L} (h : u ⊆ s) : sInf u ∈ s := by
  classical
  let := Ranked.metricSpace L
  rw [sInf_eq_iInf' u]
  apply hs.isClosed.mem_of_tendsto (tendsto_finset_sup (L := Lᵒᵈ) (Subtype.val : u → L))
  apply Filter.Eventually.of_forall
  intro t
  change t.inf Subtype.val ∈ s
  induction t using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact hs.top_mem
  | @insert x t _ ih =>
    rw [Finset.inf_insert]; exact hs.inf_mem (h x.property) ih

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ s) : ⨆ i, f i ∈ s :=
  hs.sSup_mem (Set.range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ s) : ⨅ i, f i ∈ s :=
  hs.sInf_mem (Set.range_subset_iff.mpr h)

omit [CutOK L] in
theorem over_constant (c : ℝ) : (Score.constant c).Over s := by
  intro t
  rw [Score.ge_constant]
  split
  · exact hs.top_mem
  exact hs.bot_mem

omit [CutOK L] in
theorem over_zero : (0 : Score L).Over s := hs.over_constant 0

end IsRankSub

namespace Score

variable (hs : IsRankSub s) {F G : Score L}
include hs

theorem over_iff_gt : F.Over s ↔ ∀ t, F.gt t ∈ s := by
  constructor
  · intro h t
    rw [gt]
    exact hs.iSup_mem fun a => hs.iSup_mem fun _ => h a
  · intro h t
    rw [F.ge_eq_iInf_gt]
    exact hs.iInf_mem fun a => hs.iInf_mem fun _ => h a

namespace Over

theorem sup (hf : F.Over s) (hg : G.Over s) : (F ⊔ G).Over s :=
  fun t => hs.sup_mem (hf t) (hg t)

theorem inf (hf : F.Over s) (hg : G.Over s) : (F ⊓ G).Over s :=
  fun t => hs.inf_mem (hf t) (hg t)

theorem map (hf : F.Over s) (φ : ℝ → ℝ) (hφ : Monotone φ) :
    (F.map φ hφ).Over s := by
  rw [over_iff_gt hs]
  intro t; rw [gt_map]
  exact hs.iSup_mem fun a => hs.iSup_mem fun _ => hf a

theorem addConst (hf : F.Over s) (a : ℝ) : (F.addConst a).Over s := hf.map hs _ _

theorem scale (hf : F.Over s) (a : ℝ) : (F.scale a).Over s := hf.map hs _ _

theorem map2 (hf : F.Over s) (hg : G.Over s)
    (φ : ℝ × ℝ → ℝ) (hφ : Monotone φ) : (F.map2 G φ hφ).Over s := by
  rw [over_iff_gt hs]
  intro t; rw [gt_map2]
  exact hs.iSup_mem fun _ => hs.iSup_mem fun _ => hs.inf_mem (hf _) (hg _)

theorem add (hf : F.Over s) (hg : G.Over s) : (F + G).Over s := hf.map2 hs hg _ _

end Over

end Score

end OAI.NumberTheory.Langlands
