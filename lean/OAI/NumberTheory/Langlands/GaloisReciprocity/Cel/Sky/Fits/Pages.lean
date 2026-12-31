module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Color
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! Approximate Borel cell profiles under a roof by continuous pages. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}

lemma Fits.pages {f : Profile K} (hf : Fits e A I f) (hr : Reads l.mark f) :
    ∃ u : ℕ → Page C A, ∀ᵐ x ∂kappa K,
      Tendsto (fun n => clip l e I (u n) x) atTop (𝓝 (f x)) := by
  let := TopologicalSpace.metrizableSpaceMetric K
  let := TopologicalSpace.metrizableSpaceMetric C
  let : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  choose k hk using l.onto
  let g (y : TimeGroup C) := f (y.1, k y.2)
  have eq : g ∘ l.stamp = f.toFun :=
    funext fun x => hr _ _ _ (hk _)
  have hm := l.stamp_cont.measurable
  have hg : Measurable g :=
    (hm.measurable_comp_iff_of_surjective (fun y => ⟨(y.1, k y.2),
      Prod.ext rfl (hk _)⟩)).mp (eq.symm ▸ f.measurable)
  let μ := (kappa K).restrict (tube K (box e I))
  have : IsFiniteMeasure μ :=
    ⟨by simp [μ, kappa_tube, volume_box]; finiteness⟩
  have hl : MemLp g 1 (μ.map l.stamp) := .of_bound hg.aestronglyMeasurable A.val
    (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (f.nonneg _)]
      exact hf.bound _)
  obtain ⟨ε,-,hε,tε⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < 1 by simp)
  choose p hp _ using fun n => hl.exists_boundedContinuous_eLpNorm_sub_le (by simp) (hε n).1.ne'
  have ht : TendstoInMeasure (μ.map l.stamp) (fun n => (p n : _ → ℝ)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds tε (fun _ => bot_le) (fun n => by rw [eLpNorm_sub_comm]; exact hp n))
  obtain ⟨ns,-,hns⟩ := ht.exists_seq_tendsto_ae
  have hns' := (ae_restrict_iff' (tube_meas box_meas)).mp (ae_of_ae_map hm.aemeasurable hns)
  let proj := Set.projIcc _ _ A.pos.le
  refine ⟨fun n => ⟨fun y => proj (p (ns n) y), continuous_projIcc.comp
    (p (ns n)).continuous⟩, ?_⟩
  filter_upwards [hns'] with x hx
  simp_rw [clip_apply]
  by_cases hs : x.1.toAdd ∈ box e I
  · simp only [ite_eq_left hs]
    specialize hx ((mem_tube ..).mpr hs)
    rw [show g (l.stamp x) = f x from congrFun eq x] at hx
    have hproj : (proj (f x)).val = f x := by
      unfold proj
      rw [Set.projIcc_of_mem _ (show f x ∈ Level A from ⟨f.nonneg _, hf.bound _⟩)]
    exact hproj ▸ ((continuous_subtype_val.comp continuous_projIcc).tendsto _).comp hx
  · simp only [ite_eq_right hs, hf.supp x hs]
    exact tendsto_const_nhds

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
