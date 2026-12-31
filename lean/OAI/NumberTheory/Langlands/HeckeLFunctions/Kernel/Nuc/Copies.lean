module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Gauges
public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# Time mode copy sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open Analysis.Langlands
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

def copy (f : TimeGroup K → ℂ) (m : TimeMode K) : Op m.1 :=
  transform f m.1 (warp.symm m.2)

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma xi_apply (m : TimeMode K) (z x) :
    xi m.1 (warp.symm m.2) z x = m.act z x := by
  change (mode m.1 (warp.symm m.2)).act z x = _
  rw [TimeMode.act_apply, m.act_apply]
  change ((timeChar (-warp (warp.symm m.2)) z.1) • m.1.act z.2) x = _
  rw [warp.apply_symm_apply]

variable {V : HilbRep (TimeGroup K)} {f : TimeGroup K → ℂ}

lemma emb_copy (d : V.TimeDecomp) (hf : Test f) (i : d.Index) (x) :
    d.emb i (copy f i.1 x) = V.timeAverage f (d.emb i x) := by
  let L : Op i.1.1 →L[ℂ] V :=
    (d.emb i).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ _ x)
  rw [V.timeAverage_apply hf.cont hf.supp]
  change L (copy f i.1) = _
  rw [copy, transform, ← L.integral_comp_comm ((transform_view _).int hf _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [map_smul]
  congr 1
  change d.emb i (xi _ _ _ x) = _
  rw [xi_apply, d.emb_act]

variable [Wave K]

lemma sample_tsum (ρ : UDual K) (h : FrequencyBound (Wave.freq ρ)) :
    (ρ.dim : ℝ≥0∞) * samplePrice f ρ =
      ∑' τ, Wave.freq ρ {τ} * fee f ρ (warp.symm τ) := by
  have hd : (ρ.dim : ℝ≥0) ≠ 0 := by exact_mod_cast (dim_pos ρ).ne'
  rw [samplePrice, samples, lintegral_smul_measure, warp.symm.measurableEmbedding.lintegral_map]
  rw [show (ρ.dim : ℝ≥0∞) = ↑(ρ.dim : ℝ≥0) by simp, ← smul_eq_mul, ← ENNReal.smul_def,
    smul_smul, mul_inv_cancel₀ hd, one_smul]
  conv_lhs => rw [h.eq_sum]
  rw [lintegral_sum_measure]
  simp [lintegral_smul_measure]

lemma copy_sum (h : ∀ ρ : UDual K, FrequencyBound (Wave.freq ρ))
    (V : HilbRep (TimeGroup K)) [Wave.Realizes V] :
    (∑' i : (Wave.decomp V).Index, eTraceNorm (copy f i.1)) = sampleGauge K f := by
  refine (ENNReal.tsum_sigma (fun (m : TimeMode K) (_ : Fin ((Wave.decomp V).mult m)) =>
    eTraceNorm (copy f m))).trans ?_
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Wave.freq_eq_mult]
  refine (ENNReal.tsum_prod (f := fun (ρ : UDual K) (τ : ℝ) =>
    Wave.freq ρ {τ} * eTraceNorm (copy f (ρ,τ)))).trans ?_
  exact tsum_congr fun ρ => (sample_tsum ρ (h ρ)).symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
