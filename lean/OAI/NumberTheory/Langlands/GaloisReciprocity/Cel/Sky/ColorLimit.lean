module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Color
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Dawn
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Thin
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Weak
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slot
import Mathlib.MeasureTheory.Measure.Support

/-! Limits of dawns. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

section

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [MetricSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}
  {L : Lens l e A I}

private theorem measure_ext {μ ν : Measure (TimeGroup C)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : Page C A, (∫ x, (f x).val ∂μ) ≤ ∫ x, (f x).val ∂ν) :
    μ = ν := by
  have le (f : BoundedContinuousFunction (TimeGroup C) ℝ) :
      (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    let n := ‖f‖ + 1
    let c := A.val / (2*n)
    have hn : 0 < n := by unfold n; positivity
    have hc : 0 < c := div_pos A.pos (by positivity)
    have ce : c * (2*n) = A.val := div_mul_cancel₀ _ (by positivity)
    have prop x : c * (f x + n) ∈ Level A := by
      obtain ⟨hl, hr⟩ := abs_le.mp (show |f x| ≤ n from
        (f.norm_coe_le_norm x).trans (le_add_of_nonneg_right (by norm_num)))
      constructor
      · exact mul_nonneg hc.le (by linarith)
      · exact (mul_le_mul_of_nonneg_left (by linarith : f x + n ≤ 2*n) hc.le).trans ce.le
    have e : (∫ x, c * (f x + n) ∂μ) ≤ ∫ x, c * (f x + n) ∂ν :=
      h ⟨fun x => ⟨_, prop x⟩, by fun_prop⟩
    rw [integral_const_mul, integral_const_mul, integral_add (f.integrable _) (integrable_const _),
      integral_add (f.integrable _) (integrable_const _)] at e
    simpa [hc] using (mul_le_mul_iff_right₀ hc).mp e
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => (le f).antisymm ?_
  simpa [integral_neg] using le (-f)

private lemma lane_cost (f : Page C A) (i : ℤ) :
    (clip l e {i} f).mass =
      e.val * ∫ z, (f (l.stamp z)).val ∂laneLaw K e i := by
  have eq : (clip l e {i} f).toFun = (tube K (band e i)).indicator
      (fun z => (f (l.stamp z)).val) := by
    ext z
    simp [clip_apply, box, Set.indicator]
  rw [Profile.mass, eq, integral_indicator (tube_meas band_meas), laneLaw,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr e.pos.le),
    smul_eq_mul, mul_inv_cancel_left₀ e.pos.ne']

private theorem limit_exists (h : Rises L) : ∃ m, Color L m := by
  obtain ⟨d, δ, hd⟩ := h.thins
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : ↑p ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _
  obtain ⟨m, hm⟩ := exists_weak p (fun n => (d n).law)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i hi
    have := (Measure.isProbabilityMeasure_map_iff (μ := m.toMeasure)
      (f := lane i) lane_cont.measurable.aemeasurable).mpr inferInstance
    have := (Measure.isProbabilityMeasure_map_iff (μ := laneLaw K e i)
      l.stamp_cont.measurable.aemeasurable).mpr inferInstance
    refine measure_ext (A := A) fun f => (mul_le_mul_iff_right₀ e.pos).mp ?_
    have ha : Continuous (fun z => (f z).val) := by fun_prop
    rw [integral_map lane_cont.measurable.aemeasurable ha.aestronglyMeasurable,
      integral_map l.stamp_cont.measurable.aemeasurable ha.aestronglyMeasurable, ← lane_cost,
      ← one_mul (clip l e {i} f).mass]
    refine le_of_tendsto_of_tendsto ((weak_test hm (ha.comp lane_cont)).const_mul _)
      ((hd.ratio.mul ((Profile.continuous_mass.tendsto _).comp
        (hd.wall_limit f (Finset.singleton_subset_iff.mpr hi)))).mono_left hp)
      (Eventually.of_forall fun n => (d n).lane_bound f hi)
  · intro i hi j hj
    filter_upwards [Measure.support_mem_ae] with t ht
    rw [← (L.J.closed j).closure_eq, Metric.closure_eq_iInter_cthickening]
    refine Set.mem_iInter₂.mpr fun ε he => ?_
    have hc : IsClosed {t : Tape e C | (t.2 i, t.2 (i+j)) ∈
        Metric.cthickening ε (L.J.edge j)} :=
      Metric.isClosed_cthickening.preimage (by fun_prop)
    exact Measure.support_subset_of_isClosed hc
      (weak_closed hm hc ((hd.links hi j hj he).filter_mono hp)) ht
  · intro H hH f g
    have tfee := ((L.continuous_fee H).tendsto _).comp
      (((hd.wall_limit f (by rfl)).prodMk_nhds (hd.wall_limit g (by rfl))).mono_left hp)
    have tpred := (weak_test hm (continuous_play (I := I) f g)).const_mul e.val
    have tr := hd.ratio.mono_left hp
    have ha := le_of_tendsto_of_tendsto tfee (tr.mul tpred)
      (Eventually.of_forall fun n => ((d n).quote f g hH).2)
    have hb := le_of_tendsto_of_tendsto tpred (tr.mul tfee)
      (Eventually.of_forall fun n => ((d n).quote f g hH).1)
    rw [one_mul] at ha hb
    exact ha.antisymm hb

end

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}
  {L : Lens l e A I}

theorem Rises.color (h : Rises L) : ∃ m, Color L m := by
  let := TopologicalSpace.metrizableSpaceMetric C
  exact limit_exists h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
