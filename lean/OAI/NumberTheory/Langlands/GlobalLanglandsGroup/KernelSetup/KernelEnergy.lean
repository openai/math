module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Kernel
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Mix
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.EnergyLemmas
import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transfer between kernel energies

Associate to `f : ℝ → X → V` its energy in each Hilbert realization `M`:
the integral over `t` of the squared norm of `∫ x, M (f t x)`.

To compare such energies (or their limits), it suffices to test on the **extreme kernels**.
Indeed squared norms can be written in terms of kernel coordinates. Provided
the images are continuous and suitably bounded, the energy is given by
integration against a spectral measure on kernels carried by extreme points.
(The measure represents the given kernel; Choquet, using second countability.)
-/

open scoped ENNReal InnerProductSpace Topology
open Set Filter MeasureTheory

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup

variable {A V ι X : Type} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
  [AddCommGroup V] [Module ℂ V] {S : KernelSetup A V ι} {B : ℝ}
  [TopologicalSpace X]

/-- Hypotheses checked on cyclic models. -/
structure Wave (S : KernelSetup A V ι) (B : ℝ) (f : ℝ → X → V) : Prop where
  cont_cyclic (M : S.Model) (h : M.kernel ∈ S.kernels B)
      (hd : DenseRange M.asVec) :
      Continuous fun p : ℝ × X => M.asVec (f p.1 p.2)
  bound_cyclic : ∀ T : Set ℝ, IsCompact T →
    ∃ C, ∀ M : S.Model, M.kernel ∈ S.kernels B → DenseRange M.asVec →
      ∀ t ∈ T, ∀ x, ‖M.asVec (f t x)‖ ≤ C

theorem Model.norm_eq {M N : S.Model} (h : M.kernel = N.kernel) (v : V) :
    ‖M.asVec v‖ = ‖N.asVec v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (M.asVec v)), ← M.kernel_re, h,
    N.kernel_re, Real.sqrt_sq (norm_nonneg _)]

namespace Wave

open MeasureTheory.Langlands

variable {f : ℝ → X → V}

theorem cont (w : S.Wave B f) (M : S.Model) (hM : M.kernel ∈ S.kernels B) :
    Continuous fun p : ℝ × X => M.asVec (f p.1 p.2) := by
  obtain ⟨N, eq, hd⟩ := IsKernel.exists_model hM
  rw [continuous_iff_continuousAt]
  intro p
  have h := (w.cont_cyclic N (eq ▸ hM) hd).continuousAt (x := p)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  simpa only [← map_sub, Model.norm_eq eq] using h

theorem bound (w : S.Wave B f) {T : Set ℝ} (ht : IsCompact T) :
    ∃ C, ∀ M : S.Model, M.kernel ∈ S.kernels B →
      ∀ t ∈ T, ∀ x, ‖M.asVec (f t x)‖ ≤ C := by
  obtain ⟨C, h⟩ := w.bound_cyclic _ ht
  refine ⟨C, fun M hM t ht x => ?_⟩
  obtain ⟨N, eq, hd⟩ := IsKernel.exists_model hM
  rw [← Model.norm_eq eq]
  exact h N (eq ▸ hM) hd t ht x

variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  (μ : Measure X) [IsFiniteMeasure μ]

theorem integrable (w : S.Wave B f) (M : S.Model) (hM : M.kernel ∈ S.kernels B) (t : ℝ) :
    Integrable (fun x => M.asVec (f t x)) μ := by
  obtain ⟨C, h⟩ := w.bound (isCompact_singleton (x := t))
  exact Integrable.of_bound
    (((w.cont M hM).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    C (.of_forall (h M hM t rfl))

variable (w : S.Wave B f)
include w

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
private lemma pair_cont (K : S.kernels B) :
    Continuous fun p : ℝ × X × X => (K.val (f p.1 p.2.1) (f p.1 p.2.2)).re := by
  obtain ⟨K, h⟩ := K
  obtain ⟨M, rfl, -⟩ := IsKernel.exists_model h
  exact Complex.continuous_re.comp
    (((w.cont M h).comp (continuous_fst.prodMk continuous_snd.fst)).inner
      ((w.cont M h).comp (continuous_fst.prodMk continuous_snd.snd)))

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
private lemma pair_bound {T : Set ℝ} (ht : IsCompact T) :
    ∃ C, ∀ t ∈ T, ∀ K : S.kernels B, ∀ x y : X,
      ‖(K.val (f t x) (f t y)).re‖ ≤ C := by
  obtain ⟨C, hC⟩ := w.bound ht
  refine ⟨C*C, ?_⟩
  rintro t ht ⟨K, h⟩ x y
  obtain ⟨M, rfl, -⟩ := IsKernel.exists_model h
  have bx := hC _ h t ht x
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul bx (hC _ h t ht y) (norm_nonneg _) ((norm_nonneg _).trans bx)))

private lemma pair_int (K : S.kernels B) (t : ℝ) :
    Integrable (fun p : X × X => (K.val (f t p.1) (f t p.2)).re) (μ.prod μ) := by
  obtain ⟨C, h⟩ := w.pair_bound (isCompact_singleton (x := t))
  exact Integrable.of_bound
    ((w.pair_cont K).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable C
    (.of_forall fun _ => h t rfl K _ _)

private def nrg (_ : S.Wave B f) (K : S.kernels B) (t : ℝ) : ℝ :=
  ∫ p : X × X, (K.val (f t p.1) (f t p.2)).re ∂prodOrZero μ μ

private lemma nrg_eq (M : S.Model) (h : M.kernel ∈ S.kernels B) (t : ℝ) :
    w.nrg μ ⟨M.kernel, h⟩ t = ‖∫ x, M.asVec (f t x) ∂μ‖ ^ 2 := by
  let I := ∫ x, M.asVec (f t x) ∂μ
  have eq (z : M.H) : (∫ x, (⟪z, M.asVec (f t x)⟫_ℂ).re ∂μ) = (⟪I, z⟫_ℂ).re := by
    rw [← inner_conj_symm I z, Complex.conj_re]
    exact (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)).integral_comp_comm
      (w.integrable μ M h t)
  rw [nrg, prodOrZero_eq_prod, integral_prod _ (w.pair_int μ ⟨M.kernel, h⟩ t)]
  change (∫ x, ∫ y, (⟪M.asVec (f t x), M.asVec (f t y)⟫_ℂ).re ∂μ ∂μ) = _
  simp_rw [eq]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) I

private lemma nrg_nonneg (K : S.kernels B) (t : ℝ) : 0 ≤ w.nrg μ K t := by
  obtain ⟨K, h⟩ := K
  obtain ⟨M, rfl, -⟩ := IsKernel.exists_model h
  rw [w.nrg_eq μ M h]
  exact sq_nonneg _

private def total (w : S.Wave B f) (ν : Measure ℝ) (K : S.kernels B) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (w.nrg μ K t) ∂ν

private lemma total_eq (ν : Measure ℝ) (M : S.Model) (h : M.kernel ∈ S.kernels B) :
    w.total μ ν ⟨M.kernel, h⟩ = ∫⁻ t, ‖∫ x, M.asVec (f t x) ∂μ‖ₑ ^ 2 ∂ν := by
  unfold total
  simp_rw [w.nrg_eq μ M h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [SecondCountableTopology (S.kernels B)]

section
variable [MeasurableSpace (S.kernels B)] [BorelSpace (S.kernels B)]

private lemma pair_meas :
    Measurable (Function.uncurry fun (K : S.kernels B) (p : ℝ × X × X) =>
      (K.val (f p.1 p.2.1) (f p.1 p.2.2)).re) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun _ => Complex.continuous_re.comp ((continuous_apply _).comp
      ((continuous_apply _).comp continuous_subtype_val)))
    (fun K => (w.pair_cont K).measurable)

private lemma nrg_meas :
    Measurable (Function.uncurry fun K t => ENNReal.ofReal (w.nrg μ K t)) := by
  unfold nrg
  rw [prodOrZero_eq_prod]
  refine Measurable.ennreal_ofReal (StronglyMeasurable.integral_prod_right ?_).measurable
  exact (w.pair_meas.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.prodMk measurable_snd))).stronglyMeasurable

variable (ν : Measure ℝ) [SFinite ν]

private lemma total_meas : Measurable (w.total μ ν) :=
  (w.nrg_meas μ).lintegral_prod_right

/-- Energy decomposes over the spectral measure, by Fubini. -/
private lemma total_mean {K₀ : S.kernels B} {ρ : Measure (S.kernels B)} [IsFiniteMeasure ρ]
    (mean : ∀ l : (V → V → ℂ) →L[ℝ] ℝ, (∫ K, l K.val ∂ρ) = l K₀.val) :
    (∫⁻ K, w.total μ ν K ∂ρ) = w.total μ ν K₀ := by
  unfold total
  rw [lintegral_lintegral_swap (w.nrg_meas μ).aemeasurable]
  refine lintegral_congr fun t => ?_

  have int : Integrable (Function.uncurry fun (K : S.kernels B) (p : X × X) =>
      (K.val (f t p.1) (f t p.2)).re) (ρ.prod (μ.prod μ)) := by
    obtain ⟨C, h⟩ := w.pair_bound (isCompact_singleton (x := t))
    exact Integrable.of_bound
      ((w.pair_meas.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).aestronglyMeasurable) C
      (.of_forall fun _ => h t rfl _ _ _)
  have int' : Integrable (fun K => w.nrg μ K t) ρ := by
    unfold nrg
    rw [prodOrZero_eq_prod]
    exact int.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal int' (.of_forall fun K => w.nrg_nonneg μ K t)]
  refine congrArg ENNReal.ofReal ?_
  unfold nrg
  rw [prodOrZero_eq_prod]
  rw [integral_integral_swap int]
  exact integral_congr_ae (.of_forall fun p => mean
    (Complex.reCLM ∘L ContinuousLinearMap.proj (φ := fun _ => ℂ) (f t p.2) ∘L
      ContinuousLinearMap.proj (f t p.1)))

end

/-- Compare one wave energy with the supremum for another sequence of waves.
Provided energies along the sequence tend to their supremum, we may check on
extreme cyclic models. -/
theorem transfer {g : ℕ → ℝ → X → V} (wg : ∀ n, S.Wave B (g n))
    (ν : Measure ℝ) [SFinite ν]
    (limit : ∀ M : S.Model, DenseRange M.asVec → M.kernel ∈ S.kernels B →
      Tendsto (fun n => ∫⁻ t, ‖∫ x, M.asVec (g n t x) ∂μ‖ₑ ^ 2 ∂ν)
        atTop (𝓝 (⨆ n, ∫⁻ t, ‖∫ x, M.asVec (g n t x) ∂μ‖ₑ ^ 2 ∂ν)))
    (test : ∀ M : S.Model, DenseRange M.asVec →
      M.kernel ∈ (S.kernels B).extremePoints ℝ →
      (∫⁻ t, ‖∫ x, M.asVec (f t x) ∂μ‖ₑ ^ 2 ∂ν) ≤
        ⨆ n, ∫⁻ t, ‖∫ x, M.asVec (g n t x) ∂μ‖ₑ ^ 2 ∂ν)
    (M : S.Model) (h : M.kernel ∈ S.kernels B) :
    (∫⁻ t, ‖∫ x, M.asVec (f t x) ∂μ‖ₑ ^ 2 ∂ν) ≤
      ⨆ n, ∫⁻ t, ‖∫ x, M.asVec (g n t x) ∂μ‖ₑ ^ 2 ∂ν := by
  simp only [← w.total_eq μ ν M h, ← fun n => (wg n).total_eq μ ν M h]
  let : MeasurableSpace (S.kernels B) := borel _
  have : BorelSpace (S.kernels B) := ⟨rfl⟩
  have := isCompact_iff_compactSpace.mp (S.compact_kernels B)
  obtain ⟨ρ, prob, mean, fibers⟩ := choquet (S.kernels B) ⟨_, h⟩

  have sup_mean :
      (∫⁻ K, ⨆ n, (wg n).total μ ν K ∂ρ) = ⨆ n, (wg n).total μ ν ⟨M.kernel, h⟩ := by
    simp only [← fun n => (wg n).total_mean μ ν mean]
    refine le_antisymm (lintegral_le_of_tendsto ?_ (fun n => (wg n).total_meas μ ν)
      (fun n => le_iSup_of_le n le_rfl))
      (iSup_le fun n => lintegral_mono fun _ => le_iSup_of_le n le_rfl)
    rintro ⟨K, hK⟩
    obtain ⟨L, rfl, hd⟩ := IsKernel.exists_model hK
    simp only [fun n => (wg n).total_eq μ ν L hK]
    exact limit L hd hK

  rw [← w.total_mean μ ν mean, ← sup_mean]
  refine lintegral_mono_ae (fibers.mono ?_)
  rintro ⟨K, hK⟩ he
  obtain ⟨L, rfl, hd⟩ := IsKernel.exists_model hK
  simp only [w.total_eq μ ν L hK, fun n => (wg n).total_eq μ ν L hK]
  exact test L hd he

end Wave

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup
