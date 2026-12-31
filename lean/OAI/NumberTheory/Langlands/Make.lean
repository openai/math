module

public import OAI.NumberTheory.Langlands.Resid
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Building a residue logarithm

A criterion using an image preserving sums, with rank prescribed by atoms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands Probability.Langlands

open _root_.MeasureTheory Filter Topology Set

variable {R : Type*} [CompleteLattice R] [Ranked R] [CutOK R]

omit [CutOK R] in
private theorem rk_iInf_le {ι : Type*} [LinearOrder ι] [(atTop (α := ι)).IsCountablyGenerated]
    [Nonempty ι] (p : R) (s : ι → ℝ) (hs : Monotone s) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ i, rk p ≤ μ.real (Ici (s i))) :
    rk p ≤ μ.real (⋂ i, Ici (s i)) := by
  have t : Tendsto (fun i => μ.real (Ici (s i))) atTop (𝓝 (μ.real (⋂ i, Ici (s i)))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop
      (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr (hs h))
      ⟨Classical.ofNonempty, measure_ne_top μ _⟩)
  exact ge_of_tendsto' t h

theorem Score.via_tail (g : ℝ → R) (hg : Antitone g)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (h : μ.real univ = rk (⊤ : R))
    (hμ : ∀ t, rk (g t) = μ.real (Ici t)) :
    ∃ a : Score R, a.ge = g ∧ a.law = μ := by
  suffices hh : ∃ a : Score R, a.ge = g by
    obtain ⟨a,rfl⟩ := hh
    exact ⟨a, rfl, a.law_unique ⟨inferInstance, fun t => (hμ t).symm⟩⟩
  refine ⟨⟨g, fun t => ?_, ?_, ?_⟩, rfl⟩
  · apply eq_of_le_of_rk_ge (le_iInf₂ fun _ ht => hg ht.le)
    have e : Ici t = ⋂ s : Iio t, Ici s.val := by
      ext x
      simp only [mem_Ici, mem_iInter]
      refine ⟨fun h s => s.prop.le.trans h, fun h => ?_⟩
      by_contra! hl
      obtain ⟨y,hxy,hyt⟩ := exists_between hl
      exact hxy.not_ge (h ⟨y,hyt⟩)
    rw [hμ t, e]
    refine rk_iInf_le (R := R) _ (fun s : Iio t => s.val) (fun _ _ h => h) μ (fun s => ?_)
    rw [← hμ]
    exact rk_mono (iInf₂_le _ s.prop)
  · apply eq_of_le_of_rk_ge le_top
    rw [← h]
    have t : Tendsto (fun s => μ.real (Ici s)) atBot (𝓝 (μ.real univ)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Ici_atBot μ)
    exact le_of_tendsto' t fun s => (hμ s).ge.trans (rk_mono (le_iSup _ _))
  · symm
    apply eq_of_le_of_rk_ge bot_le
    have e : (⋂ s : ℝ, Ici s) = ∅ := by
      ext x
      simpa using exists_gt x
    rw [rk_bot, ← measureReal_empty (μ := μ), ← e]
    exact rk_iInf_le _ id monotone_id μ fun s => (rk_mono (iInf_le _ s)).trans (hμ s).le

open BT

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}

theorem gap_image_limit (o x : X) (t : ℝ) :
    Tendsto (fun d => gap (o ⊓ shift x (-t)) (shift o (-d)) / d) (𝓝[>] 0)
      (𝓝 ((displacement o x).real (Ici t))) := by
  have hd := (callSecants_callPayoff (integrable_displacement o x)).left t
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  have ht : Tendsto (fun d => t - d) (𝓝[>] 0) (𝓝[<] t) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Tendsto id (𝓝[>] 0) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := t)).sub h
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d) using sub_lt_self t hd
  rw [← neg_neg ((displacement o x).real (Ici t))]
  refine (hd.comp ht).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  rw [Function.comp_apply, slope_def_field, callPayoff_displacement, callPayoff_displacement,
    sub_right_comm, sub_self, zero_sub, div_neg, neg_neg]
  congr 1
  have eq (s : ℝ) : gap (shift x (-t)) (shift o s) = gap x (shift o (s+t)) := by
    rw [gap_shift_left, shift_shift, neg_neg]
  rw [show t - d = -d + t by ring, ← eq, ← zero_add t, ← eq, shift_zero, zero_add]
  have H : shift o (-d) ≤ o := by simpa using shift_mono_right o (neg_nonpos.mpr hd.le)
  rw [inf_comm o, gap, gap, gap, inf_assoc, inf_eq_right.mpr H]
  ring

theorem Resid.from_ratio (f : Iic o → R)
    (hf : ∀ u v, f (u ⊔ v) = f u ⊔ f v)
    (hr : ∀ u : Iic o, Tendsto (fun d => gap u.val (shift o (-d)) / d)
      (𝓝[>] 0) (𝓝 (rk (f u))))
    (h : BT.mass X = rk (⊤ : R)) :
    ∃ A : Resid o R, A.image = f := by
  let g (x : X) (t : ℝ) := f ⟨o ⊓ shift x (-t), inf_le_left⟩
  have e (x : X) (t : ℝ) : rk (g x t) = (displacement o x).real (Ici t) := by
    exact tendsto_nhds_unique (hr ⟨_,inf_le_left⟩) (gap_image_limit ..)
  have hm : Monotone f := fun u v h =>
    sup_eq_right.mp (by rw [← hf, sup_eq_right.mpr h])
  have hex (x : X) : ∃ a : Score2 R, a.ge = g x := by
    have ha : Antitone (g x) := fun _ _ ht =>
      hm (inf_le_inf le_rfl (shift_mono le_rfl (neg_le_neg ht)))
    obtain ⟨a,ha,hμ⟩ := Score.via_tail _ ha _ ((displacement_univ o x).trans h) (e x)
    refine ⟨⟨a, ?_⟩, ha⟩
    rw [Score.L2, hμ]
    exact (memLp_displacement o x).integrable_sq
  choose a ha using hex
  exact ⟨⟨f, hf, a, fun x t => congrFun (ha x) t,
    fun x t => (congrArg _ (congrFun (ha x) t)).trans (e x t)⟩,rfl⟩

end OAI.NumberTheory.Langlands
