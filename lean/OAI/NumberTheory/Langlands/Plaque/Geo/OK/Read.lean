module

public import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Correlation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuous readings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaque.Geo.OK

open _root_.MeasureTheory Filter _root_.Topology Set MulOpposite

variable {J D H : Type} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [Nonempty D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false

variable {G : Geo J D H} {s t : Set D} {K : Subgroup J} (ok : G.OK)

include ok

local notation "W" => G.plaques.weights
lemma ae_continuous (x : W) :
    ∀ᵐ d ∂G.μ, ContinuousAt x.val d := by
  refine G.plaques.weight_test (fun x ↦ ∀ᵐ d ∂G.μ, ContinuousAt x.val d)
    ?_ (Eventually.of_forall fun _ ↦ continuousAt_const) ?_ ?_ ?_ x
  · apply IsSeqClosed.isClosed
    intro y z hy e
    have h (i) : ∀ᵐ d ∂G.μ, ContinuousAt (y i).val d := hy i
    refine (ae_all_iff.mpr h).mono fun d hd ↦ Metric.tendsto_nhds.mpr fun ε he ↦ ?_
    obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp e (ε/3) (by positivity)).exists
    have b (d) : dist ((y i).val d) (z.val d) < ε/3 := by
      rw [dist_eq_norm] at hi ⊢
      exact (Plaques.norm_apply_le _ _).trans_lt hi
    filter_upwards [Metric.tendsto_nhds.mp (hd i) (ε/3) (by positivity)] with d' h'
    refine (dist_triangle4 _ ((y i).val d') ((y i).val d) _).trans_lt ?_
    linarith [b d, (dist_comm _ _).trans_lt (b d')]
  · intro s h
    have hn := ((ok.matches.small _).mp h).null
    filter_upwards [compl_mem_ae_iff.mpr hn] with d hd
    by_cases hcl : d ∈ closure s
    · have i : d ∈ interior s := by_contra fun h => hd ⟨hcl,h⟩
      apply (continuousAt_const (y := (1:ℂ))).congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp i] with d' hd'
      simp [Plaques.chip_val,Plaques.ind_apply,hd']
    · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      have i : sᶜ ∈ 𝓝 d := by rwa [← mem_interior_iff_mem_nhds, interior_compl]
      filter_upwards [i] with d' hd'
      simp [Plaques.chip_val,Plaques.ind_apply,show d' ∉ s from hd']
  · exact fun _ _ hx hy => (hx.and hy).mono fun _ h => h.1.add h.2
  · exact fun _ _ hx => hx.mono fun _ h => continuousAt_const.smul h


lemma preserving_shift (g : H) : MeasurePreserving (G.shift · g) G.μ G.μ := by
  rw [show (G.shift · g) = (G.view · (g,1,1)) from funext fun _ ↦ (ok.as_shift ..).symm]
  exact ok.invariant _

def reading (g : H) : W →L[ℂ] W →L[ℂ] ℂ :=
  letI := ok.prob
  ok.meas.kernel G.μ measurable_id (ok.preserving_shift g).measurable

lemma reading_apply (g : H) (x y : W) :
    ok.reading g x y = ∫ d, x.val d * y.val (G.shift d g) ∂G.μ := rfl

lemma continuous_reading (x y : W) :
    Continuous (fun g => ok.reading g x y) := by
  let := ok.prob
  refine continuous_iff_continuousAt.mpr fun g => continuousAt_of_dominated
    (Eventually.of_forall fun _ => (ok.meas.kernel_int _ measurable_id
      (ok.preserving_shift _).measurable x y).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => Plaques.Meas.pointwise ..)
    (integrable_const (‖x‖*‖y‖)) ?_
  refine ((ok.preserving_shift g).quasiMeasurePreserving.ae (ok.ae_continuous y)).mono fun d hd => ?_
  exact continuousAt_const.mul (hd.comp ((ok.continuous_shift.comp
    (continuous_const.prodMk continuous_id')).continuousAt))


lemma small_right (h : s ∈ G.plaques.small) (g : H) :
    (G.shift · g⁻¹) ⁻¹' s ∈ G.plaques.small := by
  rw [show (G.shift · g⁻¹) = (G.view · (g⁻¹,1,1)) from funext fun _ ↦ (ok.as_shift ..).symm]
  exact (ok.matches.small _).mpr (ok.small_move ((ok.matches.small _).mp h) _)

lemma fixed_right (h : Plaques.Fixed K s) (g : H) :
    Plaques.Fixed K ((G.shift · g⁻¹) ⁻¹' s) := by
  intro j hj
  ext d
  simp only [mem_preimage,ok.shift_smul]
  exact Set.ext_iff.mp (h j hj) _

lemma reading_eq_selfKernel (g : H) (x y x' : W)
    (h : ∀ d, x'.val d = x.val (G.shift d g⁻¹)) :
    ok.reading g x y = ok.selfKernel x' y := by
  rw [reading_apply,selfKernel_apply,← ok.right_invariant _ (g⁻¹,1,1)]
  simp [ok.as_shift,h,ok.shift_shift,ok.shift_one]

lemma reading_chip (g : H) (h : s ∈ G.plaques.small) (y : W) :
    ok.reading g (G.plaques.chip h) y =
      ok.selfKernel (G.plaques.chip (ok.small_right h g)) y := by
  exact ok.reading_eq_selfKernel _ _ _ _ fun _ => rfl

lemma integral_reading (Ω : Jordan G.ν) (x y : W) :
    (∫ g in (Ω : Set H), ok.reading g x y ∂G.ν) = ok.offsetKernel Ω x y :=
  (ok.offsetKernel_apply ..).symm

end OAI.NumberTheory.Langlands.Plaque.Geo.OK
