module

public import OAI.NumberTheory.Langlands.RankedGrid

/-!
# Countable operations on upper events of a grid
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set Filter

variable {Ω ι : Type*} [Preorder Ω] [MeasurableSpace Ω] {s : ι → Set Ω}

namespace UpperEvent

theorem iUnion [Countable ι] (h : ∀ i, UpperEvent (s i)) : UpperEvent (⋃ i, s i) :=
  ⟨.iUnion fun i => (h i).meas, isUpperSet_iUnion fun i => (h i).upper⟩

theorem iInter [Countable ι] (h : ∀ i, UpperEvent (s i)) : UpperEvent (⋂ i, s i) :=
  ⟨.iInter fun i => (h i).meas, isUpperSet_iInter fun i => (h i).upper⟩

theorem biUnion_finset (h : ∀ i, UpperEvent (s i)) (u : Finset ι) :
    UpperEvent (⋃ i ∈ u, s i) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i _ _ ih => rw [Finset.set_biUnion_insert]; exact (h i).union ih

theorem biInter_finset (h : ∀ i, UpperEvent (s i)) (u : Finset ι) :
    UpperEvent (⋂ i ∈ u, s i) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i _ _ ih => rw [Finset.set_biInter_insert]; exact (h i).inter ih

end UpperEvent

namespace Grid

variable {L : Type*} [CompleteLattice L] [Ranked L] (G : Grid Ω L)

theorem cut_le_cut_iff {s t} (hs : UpperEvent s) (ht : UpperEvent t) :
    G.cut s ≤ G.cut t ↔ s ≤ᵐ[G.law] t := by
  rw [← gap_eq_zero, G.gap_cut hs ht, measureReal_eq_zero_iff, ae_le_set]

theorem cut_biUnion_finset [CutOK L] (h : ∀ i, UpperEvent (s i)) (u : Finset ι) :
    G.cut (⋃ i ∈ u, s i) = u.sup (fun i => G.cut (s i)) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i _ _ ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert,
      G.cut_union (h i) (.biUnion_finset h _), ih]

theorem cut_biInter_finset (h : ∀ i, UpperEvent (s i)) (u : Finset ι) :
    G.cut (⋂ i ∈ u, s i) = u.inf (fun i => G.cut (s i)) := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i _ _ ih =>
    rw [Finset.set_biInter_insert, Finset.inf_insert,
      G.cut_inter (h i) (.biInter_finset h _), ih]

variable [Countable ι]

theorem cut_iUnion [CutOK L] (h : ∀ i, UpperEvent (s i)) :
    G.cut (⋃ i, s i) = ⨆ i, G.cut (s i) := by
  symm
  refine eq_of_le_of_rk_ge (iSup_le fun i => G.cut_mono (h i) (.iUnion h)
    (subset_iUnion _ _)) ?_
  rw [G.rk_cut (.iUnion h), iUnion_eq_iUnion_finset]
  have hm : Monotone (fun u : Finset ι => ⋃ i ∈ u, s i) :=
    fun _ _ h => iUnion₂_subset fun i hi => fun _ hx => mem_iUnion₂.mpr ⟨i, h hi, hx⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top G.law _)).comp
    (tendsto_measure_iUnion_atTop hm)
  refine le_of_tendsto ht (.of_forall fun u => ?_)
  change G.law.real (⋃ i ∈ u, s i) ≤ _
  rw [← G.rk_cut (.biUnion_finset h _), G.cut_biUnion_finset h]
  exact rk_mono (Finset.sup_le fun _ _ => le_iSup (fun i => G.cut (s i)) _)

theorem cut_iInter (h : ∀ i, UpperEvent (s i)) :
    G.cut (⋂ i, s i) = ⨅ i, G.cut (s i) := by
  refine eq_of_le_of_rk_ge (le_iInf fun i => G.cut_mono (.iInter h) (h i)
    (iInter_subset _ _)) ?_
  rw [G.rk_cut (.iInter h), iInter_eq_iInter_finset]
  have hm : Antitone (fun u : Finset ι => ⋂ i ∈ u, s i) :=
    fun _ _ h => subset_iInter₂ fun i hi => iInter₂_subset i (h hi)
  have ht := (ENNReal.tendsto_toReal (measure_ne_top G.law _)).comp
    (tendsto_measure_iInter_atTop (fun u =>
      (UpperEvent.biInter_finset h u).meas.nullMeasurableSet) hm ⟨∅, measure_ne_top _ _⟩)
  refine ge_of_tendsto ht (.of_forall fun u => ?_)
  change _ ≤ G.law.real (⋂ i ∈ u, s i)
  rw [← G.rk_cut (.biInter_finset h _), G.cut_biInter_finset h]
  exact rk_mono (Finset.le_inf fun _ _ => iInf_le _ _)

end OAI.NumberTheory.Langlands.Grid
