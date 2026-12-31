module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumTransfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Differentiate
public import OAI.NumberTheory.Langlands.Spectral
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveProfile

/-!
# Proof of the transfer principle

Use as source the regular representation. Mass in this representation
is given by the supremum of smoothed energies. These are transferable
using the arena with evaluation, since the smoothed spectral vectors
are integrals of a common field inside the arena.
-/

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Source MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {a a' : ℝ → MGL n (Adele F) → ℂ}

local notation "G" => MGL n (Adele F)
local notation "μ" => autoMeasure n F

section

variable [IsFiniteMeasure (autoMeasure n F)]

private lemma wave_l2 (ha : IsWave a) (t : ℝ) : IsAutoL2 (fun g => conj (a t g)) := by
  have hc : Continuous fun g => conj (a t g) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).star
  obtain ⟨C, h⟩ := ha.rapid {t} isCompact_singleton 0
  exact ⟨hc, fun γ g => by rw [ha.rat], fun u g => by rw [ha.split],
    MemLp.of_bound hc.aestronglyMeasurable C (.of_forall fun g => by simpa using h t rfl g)⟩

variable (D : RegularData n F)

private abbrev regularSource : Source G := ⟨D.rep, D.unitary⟩

omit [IsFiniteMeasure (autoMeasure n F)] in
private lemma regular_norm {f} (hf : IsAutoL2 f) :
    ‖D.ofFn f‖ₑ ^ 2 = ∫⁻ g, ‖f g‖ₑ ^ 2 ∂μ := by
  have h : ‖D.ofFn f‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂μ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (D.ofFn f)).symm.trans ?_
    rw [D.inner hf hf, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun g => by
      beta_reduce
      rw [Complex.conj_mul', Complex.ofReal_pow])
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h,
    ofReal_integral_eq_lintegral_ofReal hf.memLp.norm.integrable_sq
      (.of_forall fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [NeZero n] [Levels F n] [HaveAutoGrowth]

private lemma regular_mass {S : AutoApprox n F} {ι : Type} {A : Arena (regularSource D) ι}
    (e : Evaluator D.r S A) (ha : IsWave a) :
    (⨆ i, A.original.energy μ (e.field a i)) =
      ∫⁻ t, ∫⁻ g, ‖a t g‖ₑ ^ 2 ∂μ := by
  let y t := D.ofFn (fun g => conj (a t g))
  refine ((e.profile D.split A.original ha).energy_eq (y := y) ?_).trans ?_
  · intro t v
    have h := D.inner (wave_l2 ha t) (D.isAutoL2 v)
    rw [D.ofFn_form] at h
    change scalarWave a ((e.eval A.original).form v) t = ⟪D.ofFn _, D.rep.aVal v⟫_ℂ
    rw [h]
    simp only [scalarWave, AutoRealization.form_apply, e.source, starRingEnd_self_apply]
  · exact lintegral_congr fun t => by simpa using regular_norm D (wave_l2 ha t)

private lemma transfer (S : AutoApprox n F) (hp : (regularSource D).HasTransfer)
    (ha : IsWave a) (ha' : IsWave a')
    (ht : Sampling (fun φ =>
      (∫⁻ t, ‖scalarWave a φ t‖ₑ ^ 2) ≤ ∫⁻ t, ‖scalarWave a' φ t‖ₑ ^ 2)) :
    (∫⁻ t, ∫⁻ g, ‖a t g‖ₑ ^ 2 ∂μ) ≤ ∫⁻ t, ∫⁻ g, ‖a' t g‖ₑ ^ 2 ∂μ := by
  obtain ⟨ι, A, hA, e⟩ := evaluator D.r S hp
  rw [← regular_mass D e.some ha, ← regular_mass D e.some ha']
  exact e.some.compare D.split hA ha ha' ht

end

section

private def scale (p : ℝ) (C : ℝ≥0∞) (t : ℝ) : ℂ :=
  (Real.sqrt (C.toReal * Real.exp (p*t)) : ℝ)

private def weight (a : ℝ → G → ℂ) (p : ℝ) (C : ℝ≥0∞) (t : ℝ) (g : G) : ℂ :=
  scale p C t * a t g

private lemma wave_weight (ha : IsWave a) (p : ℝ) (C : ℝ≥0∞) : IsWave (weight a p C) := by
  have hc : Continuous (scale p C) := by unfold scale; fun_prop
  refine ⟨(hc.comp continuous_fst).mul ha.continuous,
    fun t γ g => by unfold weight; rw [ha.rat],
    fun t u g => by unfold weight; rw [ha.split], fun T hT d => ?_⟩
  obtain ⟨K, hK⟩ := ha.rapid T hT d
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B * K, fun t ht g => ?_⟩
  rw [weight, norm_mul, mul_assoc]
  have := qheight_pos (centered g)
  have : 0 ≤ B := (norm_nonneg _).trans (hB t ht)
  exact mul_le_mul (hB _ ht) (hK _ ht g) (by positivity) this

variable {C : ℝ≥0∞}

private lemma scale_sq (hC : C ≠ ⊤) (p t : ℝ) (z : ℂ) :
    ‖scale p C t * z‖ₑ ^ 2 = C * (‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (p*t))) := by
  rw [enorm_mul, mul_pow, ← ofReal_norm (scale ..), scale, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hC, mul_assoc]
  rw [mul_comm _ (‖z‖ₑ ^ 2)]

private lemma weight_mass (hC : C ≠ ⊤) (p : ℝ) :
    (∫⁻ t, ∫⁻ g, ‖weight a p C t g‖ₑ ^ 2 ∂μ) = C * mass μ a p := by
  simp only [weight, scale_sq hC, lintegral_const_mul' _ _ hC, mass]

private lemma weight_scalar (hC : C ≠ ⊤) (p : ℝ) (φ : G → ℂ) :
    (∫⁻ t, ‖scalarWave (weight a p C) φ t‖ₑ ^ 2) = C * lineEnergy (scalarWave a φ) p := by
  simp only [scalarWave, weight, mul_assoc, integral_const_mul, scale_sq hC,
    lintegral_const_mul' _ _ hC, lineEnergy]

end

/-- Spectrum transfer, given abstract arena transfer. -/
public theorem spectrumTransfer [NeZero n] [IsFiniteMeasure (autoMeasure n F)]
    [Levels F n] [HaveAutoGrowth] [HaveRegular] [HaveAutoApprox]
    (hTransfer : ∀ P : Source G, P.HasSoftApprox → P.HasTransfer) :
    SpectrumTransfer F n := by
  obtain ⟨D⟩ := HaveRegular.exists_data n F
  obtain ⟨S⟩ := HaveAutoApprox.exists_data n F
  intro a a' p p' C ha ha' hC hmass P hP
  by_contra hn
  apply hmass.not_ge
  rw [← weight_mass hC, ← one_mul (mass μ a p), ← weight_mass ENNReal.one_ne_top]
  refine transfer D S (hTransfer _ (softApprox _ S)) (wave_weight ha ..) (wave_weight ha' ..) ?_
  intro π hu hir hs r hr
  obtain ⟨ι, hc, b, v, hv, h⟩ := hP π hu hir hs r hr
  refine ⟨ι, hc, b, v, hv, fun i g => ?_⟩
  beta_reduce
  rw [weight_scalar ENNReal.one_ne_top, one_mul, weight_scalar hC]
  exact le_of_not_gt fun hlt => hn ⟨_, h i g,
    (ha.good (P := ⟨π, hu⟩) hs r _).2, (ha'.good (P := ⟨π, hu⟩) hs r _).2, hlt⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
