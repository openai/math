module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AllTests
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceBound
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.PoleTrace
import OAI.LieTheory.Langlands.Jet
import OAI.NumberTheory.Langlands.Schatten.Trace
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.NumberTheory.Langlands.LieCompact
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# The spectral side is a central distribution
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open LieTheory.Langlands

open _root_.MeasureTheory TimeGroup Schatten

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (V : HilbRep (TimeGroup K))

@[expose] public def traceRHS (f : TimeGroup K → ℂ) : ℂ :=
  poleIntegral f - trace (V.timeAverage f)

variable {f g : TimeGroup K → ℂ}

private lemma pole_int (hf : CylTest f) :
    Integrable (fun z ↦ poleDensity z.1.toAdd * f z) (kappa K) := by
  let g : TimeGroup K → ℂ := fun z ↦ poleDensity z.1.toAdd
  have hg : Continuous g := poleDensity_continuous.comp
    (show Continuous (fun z : TimeGroup K ↦ z.1.toAdd) by fun_prop)
  change Integrable (g * f) (kappa K)
  exact (show Continuous (g * f) from hg.mul hf.continuous).integrable_of_hasCompactSupport
    hf.hasCompactSupport.mul_left

public lemma pole_integrable (hf : CylTest f) :
    Integrable (fun z : TimeGroup K =>
      (Complex.exp (z.1.toAdd / 2) + Complex.exp (-z.1.toAdd / 2)) * f z) (kappa K) :=
  pole_int hf

private lemma conj_int (u : TimeGroup K) (a : TimeGroup K → ℂ) :
    (∫ z, a (u*z*u⁻¹) ∂kappa K) = ∫ z, a z ∂kappa K :=
  (integral_mul_left_eq_self (fun z ↦ a (z*u⁻¹)) _).trans (integral_mul_right_eq_self _ _)

variable [Wave K] [Laws K] [Realizes V]

private lemma rhs_add (hf : CylTest f) (hg : CylTest g) :
    traceRHS V (f+g) = traceRHS V f + traceRHS V g := by
  have h := hf.add hg
  have he : V.timeAverage (f+g) = V.timeAverage f + V.timeAverage g := by
    ext v
    rw [add_apply, V.timeAverage_apply h.continuous h.hasCompactSupport,
      V.timeAverage_apply hf.continuous hf.hasCompactSupport,
      V.timeAverage_apply hg.continuous hg.hasCompactSupport]
    simp only [Pi.add_apply, add_smul]
    exact integral_add (V.integrable_timeAverage hf.continuous hf.hasCompactSupport v)
      (V.integrable_timeAverage hg.continuous hg.hasCompactSupport v)
  unfold traceRHS
  rw [he, (time_traceClass V hf).trace_add (time_traceClass V hg)]
  simp only [poleIntegral_density, Pi.add_apply, mul_add, integral_add (pole_int hf) (pole_int hg)]
  abel

private lemma rhs_smul (c : ℂ) (hf : CylTest f) :
    traceRHS V (c • f) = c * traceRHS V f := by
  have h := hf.const_smul c
  have he : V.timeAverage (c • f) = c • V.timeAverage f := by
    ext v
    rw [smul_apply, V.timeAverage_apply h.continuous h.hasCompactSupport,
      V.timeAverage_apply hf.continuous hf.hasCompactSupport]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]
  unfold traceRHS
  rw [he, (time_traceClass V hf).trace_smul c, mul_sub, poleIntegral_density,
    poleIntegral_density]
  simp only [Pi.smul_apply, mul_smul_comm, integral_smul]
  rfl

private lemma rhs_central (u : TimeGroup K) (hf : CylTest f) :
    traceRHS V (fun z ↦ f (u*z*u⁻¹)) = traceRHS V f := by
  have h := (hf.comp_mul_right u⁻¹).comp_mul_left u
  unfold traceRHS
  congr 1
  · rw [poleIntegral_density, poleIntegral_density]
    refine Eq.trans ?_ (conj_int u _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Prod.fst_mul, Prod.fst_inv, mul_comm u.1, mul_inv_cancel_right]
  · have he (p : TimeMode K) :
        (∫ z, f (u*z*u⁻¹) * p.char z⁻¹ ∂kappa K) = ∫ z, f z * p.char z⁻¹ ∂kappa K := by
      refine Eq.trans ?_ (conj_int u _)
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      have hi : p.char (u*z*u⁻¹)⁻¹ = p.char z⁻¹ := by
        rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
        exact p.urep.char_conj _ _
      simp only [hi]
    have h₁ := hasSum_time_trace V h
    simp only [he] at h₁
    exact h₁.unique (hasSum_time_trace V hf)

public theorem traceRHS_dist (q : LieQuotient K) :
    IsCentralDistribution (fun f ↦ traceRHS V (f ∘ map q.proj)) where
  add hf hg := rhs_add V (cylTest_map hf q.proj) (cylTest_map hg q.proj)
  smul c _ hf := rhs_smul V c (cylTest_map hf q.proj)
  central u f hf := by
    obtain ⟨z, rfl⟩ := map_surjective q.proj_surjective u
    simpa only [Function.comp_def, map_mul, map_inv] using rhs_central V z (cylTest_map hf q.proj)
  bounded {s} hs := by
    obtain ⟨m,B,h⟩ := trace_bound V q.proj q.proj_surjective hs
    let t := map q.proj ⁻¹' s
    have ht : IsCompact t := (isProperMap_map q.proj).isCompact_preimage hs
    obtain ⟨C,hc⟩ := ht.exists_bound_of_continuousOn (poleDensity_continuous.comp
      (show Continuous (fun z : TimeGroup K ↦ z.1.toAdd) by fun_prop)).continuousOn
    refine ⟨m, |C| * (kappa K).real t + B, fun f hf hfs ↦ ?_⟩
    obtain ⟨hi,hb⟩ := h hf (closure_minimal hfs hs.isClosed)
    rw [add_mul]
    refine (norm_sub_le ..).trans (add_le_add ?_ (hi.norm_trace_le.trans hb))
    rw [poleIntegral_density, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := t)
      (fun z hz ↦ by rw [Function.comp_apply, Function.notMem_support.mp
        (mt (@hfs (map q.proj z)) hz), mul_zero]),
      mul_right_comm]
    refine norm_setIntegral_le_of_norm_le_const ht.measure_lt_top fun z hz ↦ ?_
    rw [norm_mul]
    exact mul_le_mul ((hc z hz).trans (le_abs_self _))
      (norm_le_smoothNorm (hf.smooth.isC _) hf.hasCompactSupport _) (norm_nonneg _) (abs_nonneg _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
