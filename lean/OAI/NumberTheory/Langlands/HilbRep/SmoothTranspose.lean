module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.HilbRep.Paired
public import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.SmoothOrder
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.LieTheory.Langlands.IBP
import OAI.LieTheory.Langlands.Bump
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Transposition of smooth intertwiners

For Hermitian paired Hilbert representations, smooth intertwiners
have smooth adjoints, by integration by parts. No moderate growth
or admissibility is required.

Key step: to transpose T, for smooth y
represent ⟨y,T x⟩ as the integral of b(g)⟨g·y,T (g·x)⟩ with b a smooth
bump. By finite-order decomposition and integration by parts (see
`exists_test_operator`, using endomorphism-valued test functions),
this extends continuously in x to the Hilbert space. Riesz gives
a Hilbert-valued adjoint, necessarily continuous by barrelledness,
then landing in smooth vectors by equivariance.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ContDiff

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory LieTheory.Langlands MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]

section Test

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [Measure.IsHaarMeasure μ]
  (π : HilbRep G)
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {k : G → Y →L[ℂ] Y}

omit [IsMatrixLie G] [CompleteSpace Y] [Measure.IsHaarMeasure μ] in
private lemma integrable_eval [hμ : IsHaarMeasureForMapOrZero μ] (hc : Continuous k) (hs : HasCompactSupport k)
    {f : G → Y} (hf : Continuous f) : Integrable (fun g => k g (f g)) μ := by
  let := hμ.haar
  exact (hc.clm_apply hf).integrable_of_hasCompactSupport hs.smul_right

private lemma exists_test_dρs (hk : Langlands.Smooth k) (hs : HasCompactSupport k)
    (xs : List (LieAlg G)) (A : π →L[ℂ] Y) :
    ∃ B : π →L[ℂ] Y, ∀ v : π.Smooth,
      B v = ∫ g, k g (A (π.dρs xs (π.sρ g v))) ∂μ := by
  let T g := (rightItr xs k g).comp (A.comp (π.ρ g))
  have hi (x) : Integrable (fun g => T g x) μ :=
    integrable_eval μ (hk.smooth_rightItr xs).continuous (hs.rightItr xs)
      (A.continuous.comp (π.continuous_ρ x))
  refine ⟨((-1 : ℝ) ^ xs.length) • pointInt μ T, fun v => ?_⟩
  have hn : (xs.reverse.length : WithTop ℕ∞) ≤ ∞ := by
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_le_coe.mpr le_top
  have : IsBoundedSMul (Y →L[ℂ] Y) Y :=
    IsBoundedSMul.of_norm_smul_le fun T x => T.le_opNorm x
  have h := integral_smul_rightItr (μ := μ) xs.reverse (hk.of_le hn) hs
    ((π.orbit_clm_smooth (A.comp π.sVal) v).of_le hn)
  rw [π.rightItr_orbit_clm, List.reverse_reverse, List.length_reverse] at h
  rw [smul_apply, pointInt_apply hi]
  exact h.symm

/-- Integrating a smooth-space CLM against a smooth test gives a Hilbert-space CLM. -/
lemma exists_test_operator (T : π.Smooth →L[ℂ] Y)
    (hk : Langlands.Smooth k) (hs : HasCompactSupport k) :
    ∃ B : π →L[ℂ] Y, ∀ v : π.Smooth,
      B v = ∫ g, k g (T (π.sρ g v)) ∂μ := by
  obtain ⟨s, A, hA⟩ := π.exists_eq_sum_dρs T
  choose B hB using fun xs => exists_test_dρs μ π hk hs xs (A xs)
  refine ⟨∑ xs ∈ s, B xs, fun v => ?_⟩
  simp only [sum_apply, hB, hA, map_sum]
  refine (integral_finsetSum s (fun xs _ => ?_)).symm
  exact integrable_eval μ hk.continuous hs
    (((A xs).comp (π.sVal.comp (π.dρs xs))).continuous.comp (π.continuous_sρ v))

end Test

open InnerProductSpace
open ContinuousLinearMap (toSpanSingleton compL)

variable {π π' σ σ' : HilbRep G}
  {e : π' ≃ₗᵢ[ℂ] π} {f : σ' ≃ₗᵢ[ℂ] σ}

omit [IsMatrixLie G] in
private lemma smooth_bmul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : G → ℝ} (hb : Langlands.Smooth b) {a : G → σ} (ha : Langlands.Smooth a)
    (J : σ →L[ℝ] Y) : Langlands.Smooth (fun g => b g • J (a g)) :=
  hb.smul (ha.clm J)

private lemma exists_adjoint_point (hσ : σ'.Paired σ f)
    (T : π.Smooth →L[ℂ] σ)
    (h : ∀ g x, T (π.sρ g x) = σ.ρ g (T x))
    (y : σ'.Smooth) :
    ∃ z : π, ∀ x : π.Smooth, ⟪z, (x : π)⟫_ℂ = ⟪f y, T x⟫_ℂ := by
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨b, hb, hs, -, -, hb'⟩ := exists_smooth_nonneg_integral_one μ
    (x := 1) Filter.univ_mem
  let L : σ →L[ℝ] (σ →L[ℂ] ℂ) :=
    { toFun := innerSL ℂ
      map_add' := map_add _
      cont := (innerSL ℂ).continuous
      map_smul' := by
        intro r z
        simp only [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal] }
  let v := f y
  by_cases hv : v = 0
  · exact ⟨0, fun x => by rw [show f (y : σ') = 0 from hv, inner_zero_left, inner_zero_left]⟩
  let D : σ →L[ℂ] ℂ := (⟪v, v⟫_ℂ)⁻¹ • innerSL ℂ v
  have hD : D v = 1 := inv_mul_cancel₀ (inner_self_ne_zero.mpr hv)
  let J := compL ℂ σ ℂ σ (toSpanSingleton ℂ v)
  let k g := b g • J (L (f (σ'.ρ g y)))
  let R : σ →L[ℝ] (σ →L[ℂ] σ) := (J.restrictScalars ℝ).comp L
  have hk : Langlands.Smooth k := smooth_bmul hb
    (y.property.clm (f.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)) R
  obtain ⟨B, hB⟩ := π.exists_test_operator μ T hk hs.smul_right
  refine ⟨(toDual ℂ π).symm (D.comp B), fun x => ?_⟩
  rw [toDual_symm_apply]
  change D (B x) = _
  rw [hB]
  have he (g) : k g (T (π.sρ g x)) =
      b g • (toSpanSingleton ℂ v) ⟪f y, T x⟫_ℂ := by
    change b g • (toSpanSingleton ℂ v) ⟪f (σ'.ρ g y), T (π.sρ g x)⟫_ℂ = _
    rw [h, hσ]
  simp_rw [he]
  rw [integral_smul_const, hb', one_smul]
  change D ((⟪f y, T x⟫_ℂ) • v) = _
  rw [map_smul, hD, smul_eq_mul, mul_one]

private lemma continuous_of_smooth_inner (U : σ'.Smooth →ₗ[ℂ] π)
    (h : ∀ x : π.Smooth, Continuous (fun y => ⟪U y, (x : π)⟫_ℂ)) :
    Continuous U := by
  let q := (normSeminorm ℂ π).comp U
  suffices hq : Continuous q by
    refine continuous_of_continuousAt_zero U ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hh := hq.tendsto 0
    rw [map_zero] at hh
    exact hh
  refine q.continuous_of_lowerSemicontinuous
    (lowerSemicontinuous_iff_isClosed_preimage.mpr fun c => ?_)
  have he : q ⁻¹' Set.Iic c =
      {y | 0 ≤ c} ∩ ⋂ x : π.Smooth, {y | ‖⟪U y, (x : π)⟫_ℂ‖ ≤ c * ‖(x : π)‖} := by
    ext y
    rw [Set.mem_inter_iff, Set.mem_iInter]
    change ‖U y‖ ≤ c ↔ _
    constructor
    · exact fun hy => ⟨(norm_nonneg _).trans hy, fun x => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hy (norm_nonneg _))⟩
    · rintro ⟨hc, hx⟩
      have hall (x : π) : ‖⟪U y, x⟫_ℂ‖ ≤ c * ‖x‖ := π.denseRange_sVal.induction_on x
        (isClosed_le ((innerSL ℂ (U y)).continuous.norm)
          (continuous_const.mul continuous_norm)) hx
      let L := toDual ℂ π (U y)
      simpa only [L, LinearIsometryEquiv.norm_map] using L.opNorm_le_bound hc hall
  rw [he]
  exact (isClosed_le continuous_const continuous_const).inter
    (isClosed_iInter fun x => isClosed_le (h x).norm continuous_const)

/-- Transpose of a smooth intertwiner. -/
lemma exists_smooth_transpose (hπ : π'.Paired π e) (hσ : σ'.Paired σ f)
    (T : π.Smooth →L[ℂ] σ.Smooth)
    (h : ∀ g x, T (π.sρ g x) = σ.sρ g (T x)) :
    ∃ U : σ'.Smooth →L[ℂ] π'.Smooth,
      (∀ g y, U (σ'.sρ g y) = π'.sρ g (U y)) ∧
      ∀ y x, ⟪e (U y : π'), (x : π.Smooth).val⟫_ℂ = ⟪f (y : σ'), (T x : σ)⟫_ℂ := by
  choose z hz using exists_adjoint_point hσ (σ.sVal.comp T)
    (fun g x => congrArg Smooth.val (h g x))
  change ∀ y x, ⟪z y, (x : π.Smooth).val⟫_ℂ = ⟪f y, (T x : σ)⟫_ℂ at hz
  have he {a b : π} (h : ∀ x : π.Smooth, ⟪a, (x : π)⟫_ℂ = ⟪b, (x : π)⟫_ℂ) : a = b :=
    ext_inner_right ℂ fun x => π.denseRange_sVal.induction_on x
      (isClosed_eq (innerSL ℂ a).continuous (innerSL ℂ b).continuous) h
  let L : σ'.Smooth →ₗ[ℂ] π :=
    { toFun := z
      map_add' := fun y y' => he (fun x => by
        rw [inner_add_left, hz, hz, hz, Smooth.val_add, map_add, inner_add_left])
      map_smul' := fun c y => he (fun x => by
        rw [inner_smul_left, hz, hz, Smooth.val_smul, map_smul, inner_smul_left]
        rfl) }
  have hc : Continuous L := by
    refine continuous_of_smooth_inner _ (fun x => ?_)
    change Continuous fun y => ⟪z y, (x : π)⟫_ℂ
    simp_rw [hz]
    exact (f.continuous.comp σ'.sVal.continuous).inner continuous_const
  let R := e.symm.toLinearIsometry.toContinuousLinearMap.comp (⟨L, hc⟩ : σ'.Smooth →L[ℂ] π)
  have hp (y) (x : π.Smooth) :
      ⟪e (R y), (x : π)⟫_ℂ = ⟪f y, (T x : σ)⟫_ℂ :=
    (congrArg (fun v => ⟪v, (x : π)⟫_ℂ) (e.apply_symm_apply (z y))).trans (hz y x)
  have hr (g) (y) : R (σ'.sρ g y) = π'.ρ g (R y) := by
    refine e.injective (he (fun x => ?_))
    rw [hp, hπ.inner_left]
    change ⟪f (σ'.ρ g y), (T x : σ)⟫_ℂ = ⟪e (R y), (π.sρ g⁻¹ x : π)⟫_ℂ
    rw [hp, h, hσ.inner_left]
    rfl
  obtain ⟨U, hU⟩ := π'.exists_smooth_lift R (fun y => by
    simp_rw [← hr]; exact σ'.orbit_clm_smooth R y)
  refine ⟨U, fun g y => Smooth.ext ?_, fun y x => by rw [hU, hp]⟩
  exact (hU _).trans ((hr g y).trans (congrArg (π'.ρ g) (hU y).symm))

end OAI.NumberTheory.Langlands.HilbRep
