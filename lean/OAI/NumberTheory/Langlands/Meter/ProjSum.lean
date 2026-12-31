module

public import OAI.NumberTheory.Langlands.Meter.Proj
public import OAI.NumberTheory.Langlands.MeterScore
public import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Projection compatibility from flags

Sum convergence here is in rank distance on endomorphisms.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Meter

open Set Filter MeasureTheory
open scoped Ac Topology

variable {C : Ac} [Abel C] [Measured C] {X Y : C}
  {S : Type*} [MeasurableSpace S] (m : Meter (Sb X) S)

lemma proj_norm_measure {a : Set S} (ha : MeasurableSet a) :
    ‖m.proj a‖ = m.measure.real a := by
  change rk (m.proj a).range = _
  simp [Sb.rk_bot, measureReal_apply _ ha]

lemma proj_add_disjoint {a b : Set S} (ha : MeasurableSet a) (hb : MeasurableSet b)
    (h : Disjoint a b) : m.proj (a ∪ b) = m.proj a + m.proj b := by
  rw [m.proj_union ha hb, disjoint_iff_inter_eq_empty.mp h, proj_empty, sub_zero]

lemma proj_dist_nested {a b : Set S} (ha : MeasurableSet a) (hb : MeasurableSet b)
    (h : a ⊆ b) :
    dist (m.proj a) (m.proj b) = m.measure.real b - m.measure.real a := by
  have e := m.proj_add_disjoint (hb.diff ha) ha disjoint_sdiff_left
  rw [sdiff_union_of_subset h] at e
  rw [dist_comm, dist_eq_norm, e, add_sub_cancel_right, m.proj_norm_measure (hb.diff ha)]
  exact measureReal_sdiff h ha

lemma proj_hasSum {ι : Type*} [Countable ι] {a : ι → Set S} (ha : ∀ i, MeasurableSet (a i))
    (hw : Pairwise (Function.onFun Disjoint a)) :
    HasSum (fun i => m.proj (a i)) (m.proj (⋃ i, a i)) := by
  classical
  let b (s : Finset ι) := ⋃ i ∈ s, a i
  have hb (s) : MeasurableSet (b s) := .iUnion fun _ => .iUnion fun _ => ha _
  have eq (s) : ∑ i ∈ s, m.proj (a i) = m.proj (b s) := by
    induction s using Finset.induction_on with
    | empty => simp [b]
    | @insert i s hi ih =>
      have e : b (insert i s) = a i ∪ b s := by simp [b]
      have d : Disjoint (a i) (b s) := disjoint_iUnion_right.mpr fun j =>
        disjoint_iUnion_right.mpr fun hj => hw (ne_of_mem_of_not_mem hj hi).symm
      rw [e, Finset.sum_insert hi, ih, m.proj_add_disjoint (ha _) (hb _) d]
  have mono : Monotone b := fun _ _ h => biUnion_subset_biUnion_left h
  have hlim : Tendsto (fun s => m.measure.real (b s)) atTop (𝓝 (m.measure.real (⋃ s, b s))) :=
    (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_iUnion_atTop mono)
  have e : (⋃ s, b s) = ⋃ i, a i := by
    ext; simp [b]
    exact ⟨fun ⟨_,_,_,h⟩ => ⟨_,h⟩, fun ⟨i,h⟩ => ⟨{i},i,by simp,h⟩⟩
  rw [← e]
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [eq, proj_dist_nested _ (hb _) (.iUnion hb) (subset_iUnion _ _)] using
    hlim.const_sub (m.measure.real (⋃ s, b s))

lemma intertwines_on (n : Meter (Sb Y) S) (f : Mor X Y)
    {P : Set (Set S)} (hp : MeasurableSpace.generateFrom P = ‹_›)
    (pi : IsPiSystem P)
    (h : ∀ a ∈ P, m.proj a ≫ₐ f = f ≫ₐ n.proj a)
    (a) : m.proj a ≫ₐ f = f ≫ₐ n.proj a := by
  by_cases ha : MeasurableSet a
  · refine MeasurableSpace.induction_on_inter hp.symm pi (C := fun a _ => m.proj a ≫ₐ f =
      f ≫ₐ n.proj a) (by simp) h ?_ ?_ a ha
    · intro a ha ih
      rw [m.proj_compl ha, n.proj_compl ha, Mor.sub_seq, Mor.seq_sub, ih]
      simp
    · intro g hw hg ih
      have u := Mor.lipschitzWith_seq.continuous.tendsto (m.proj (⋃ i, g i), f) |>.comp
        ((m.proj_hasSum hg hw).prodMk_nhds tendsto_const_nhds)
      have v := Mor.lipschitzWith_seq.continuous.tendsto (f, n.proj (⋃ i, g i)) |>.comp
        (tendsto_const_nhds.prodMk_nhds (n.proj_hasSum hg hw))
      refine tendsto_nhds_unique u ?_
      simpa only [Function.comp_def, Mor.sum_seq, Mor.seq_sum, ih] using v
  simp [proj_not_meas _ ha]

variable [LengthComplete C]

lemma intertwines_flags (m : Meter (Sb X) ℝ) (n : Meter (Sb Y) ℝ) (f : Mor X Y)
    (high : ∀ t, f.push (m.score.ge t) ≤ n.score.ge t)
    (low : ∀ t, f.push (m.negScore.ge t) ≤ n.negScore.ge t)
    (a) : m.proj a ≫ₐ f = f ≫ₐ n.proj a := by
  have strict (t) : f.push (m.negScore.gt t) ≤ n.negScore.gt t := by
    refine Mor.push_le_iff.mpr (iSup₂_le fun s hs => Mor.push_le_iff.mp ?_)
    exact (low s).trans (n.negScore.ge_le_gt hs)
  refine intertwines_on m n f (borel_eq_generateFrom_Ici ℝ).symm isPiSystem_Ici ?_ a
  rintro _ ⟨t,rfl⟩
  refine proj_natural _ _ measurableSet_Ici ?_ ?_
  · exact Mor.push_le_iff.mp (by simpa using high t)
  · have e : f.push (m.cell (Ici t)ᶜ) ≤ n.cell (Ici t)ᶜ := by simpa using strict (-t)
    exact Mor.push_le_iff.mp e

end OAI.NumberTheory.Langlands.Meter
