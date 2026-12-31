module

public import OAI.NumberTheory.Langlands.RS.UnfoldAPI
public import OAI.NumberTheory.Langlands.AutVolume
public import OAI.NumberTheory.Langlands.MGL.ThetaAPI
import OAI.NumberTheory.Langlands.MGL.ThetaLemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.Langlands.FastGL

/-!
# Estimates for the global integral on the automorphic quotient

Multiply the absolutely summed theta series against a moderate form
on a log-determinant fiber. There are uniform majorants of arbitrarily
negative exponential slope. Together with finite volume this gives
continuity of fiber integral and Laplace integrability.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands

open _root_.MeasureTheory Filter Topology MGL
open scoped FastGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
local notation "G" => MGL n (Adele F)

@[expose] def fiber (t : ℝ) (g : G) : G :=
  split n F (.ofAdd t) * centered g

lemma fiber_continuous : Continuous (fun p : ℝ × G => fiber p.1 p.2) := by
  unfold fiber
  fun_prop

variable [NeZero n]

lemma detNorm_fiber (t : ℝ) (g : G) : detNorm (fiber t g) = Real.exp t := by
  rw [fiber, map_mul, detNorm_centered, mul_one, detNorm_split]
  rfl

lemma nu_fiber (s : ℂ) (t : ℝ) (g : G) :
    nu s (fiber t g) = Complex.exp (s * t) := by
  rw [nu_apply, detNorm_fiber, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm]

variable {ψ : AddCharacter (Adele F)} {f φ : MGL n (Adele F) → ℂ}
  (hf : StrongThetaSeed ψ f) (hφ : IsModerate φ)

include hf

omit [NeZero n] in
private lemma norm_series (g : G) : ‖nSeries f g‖ ≤ nSeriesAbs f g :=
  norm_tsum_le_tsum_norm (hf.summable g).norm

include hφ

private lemma bound : ∃ B, ∀ σ ≥ B, ∃ C : ℝ, ∀ t g,
    nSeriesAbs f (fiber t g) * ‖φ (fiber t g)‖ ≤ C * Real.exp (-σ * t) := by
  obtain ⟨d,K,hK,hφ⟩ := hφ.qbound
  obtain ⟨B,hB⟩ := hf.decay d
  refine ⟨B, fun σ hσ => ?_⟩
  obtain ⟨C, -, hc⟩ := hB σ hσ
  refine ⟨K*C, fun t g => ?_⟩
  rw [neg_mul, mul_comm σ, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  have h := hc (fiber t g)
  rw [detNorm_fiber, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h
  calc
    _ ≤ nSeriesAbs f (fiber t g) * (K * qheight (fiber t g) ^ d) *
        Real.exp (t * σ) := by
      have := nSeriesAbs_nonneg f (fiber t g)
      gcongr
      exact hφ _
    _ ≤ K*C := by
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h hK.le)

variable [HasFiniteVolume]

omit hf hφ [HasFiniteVolume] in
private lemma dint {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a : ℝ → X → ℂ} (cont : Continuous (fun p : ℝ × X => a p.1 p.2))
    {C B : ℝ} (bound : ∀ t g, ‖a t g‖ ≤ C * Real.exp (-B * t)) :
    (∀ t, Integrable (a t) μ) ∧ Continuous (fun t => ∫ g, a t g ∂μ) := by
  have meas t : Continuous (a t) :=
    cont.comp ((continuous_const (y := t)).prodMk continuous_id)
  constructor
  · intro t
    exact (integrable_const _).mono' (meas t).aestronglyMeasurable
      (Eventually.of_forall (bound t))
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨D,hD⟩ := exists_gt (C * Real.exp (-B * t))
    refine continuousAt_of_dominated (Eventually.of_forall fun t => (meas t).aestronglyMeasurable)
      ?_ (integrable_const D) (Eventually.of_forall fun g =>
        (cont.comp (continuous_id.prodMk (continuous_const (y := g)))).continuousAt)
    have k : Continuous (fun u => C * Real.exp (-B * u)) := by fun_prop
    filter_upwards [k.continuousAt.eventually_lt continuousAt_const hD] with u hu
    exact Eventually.of_forall fun g => (bound u g).trans hu.le

lemma fiber_int : (∀ t, Integrable
    (fun g => nSeries f (fiber t g) * φ (fiber t g)) (autoMeasure n F)) ∧
    Continuous (fold (nSeries f) φ) := by
  obtain ⟨B,hB⟩ := bound hf hφ
  obtain ⟨C,hC⟩ := hB B le_rfl
  apply dint (a := fun t g => nSeries f (fiber t g) * φ (fiber t g))
    ((hf.continuous_nSeries.mul hφ.continuous).comp fiber_continuous) (B := B) (C := C)
  intro t g
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_series hf _) (norm_nonneg _)).trans (hC _ _)

omit [HasFiniteVolume] in
private lemma exp_bound :
    ∀ᶠ s in comap Complex.re atTop, ∃ b : ℝ → ℝ, Integrable b ∧ ∀ t g,
      nSeriesAbs f (fiber t g) * ‖φ (fiber t g) * nu s (fiber t g)‖ ≤ b t := by
  obtain ⟨B,hB⟩ := bound hf hφ
  have tends : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  filter_upwards [tends.eventually (eventually_ge_atTop (B+1))] with s hs
  obtain ⟨C,hC⟩ := hB (s.re - 1) (by linarith)
  obtain ⟨D,hD⟩ := hB (s.re + 1) (by linarith)
  refine ⟨_, (IntegrableOn.integrable_indicator
    ((integrableOn_exp_Iic 0).const_mul C) measurableSet_Iic).add
      (IntegrableOn.integrable_indicator
        ((integrableOn_exp_neg_Ioi 0).const_mul D) measurableSet_Ioi), fun t g => ?_⟩
  rw [norm_mul, norm_nu, detNorm_fiber, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, ← mul_assoc]
  rcases le_or_gt t 0 with h|h
  · refine (mul_le_mul_of_nonneg_right (hC t g) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, show -(s.re - 1) * t + t * s.re = t by ring]
    simp [h, h.not_gt]
  · refine (mul_le_mul_of_nonneg_right (hD t g) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, show -(s.re + 1) * t + t * s.re = -t by ring]
    simp [h, h.not_ge]

@[expose] def sweep (n : ℕ) (F : Type) [Field F] [NumberField F] : Measure (MGL n (Adele F)) :=
  (volume.prod (autoMeasure n F)).map (fun p => fiber p.1 p.2)

lemma fold_right :
    ∀ᶠ s in comap Complex.re atTop,
      Integrable (fun g => nSeriesAbs f g * ‖φ g * nu s g‖) (sweep n F) ∧
      LaplaceIntegrable (fold (nSeries f) φ) s ∧
      laplace (fold (nSeries f) φ) s =
        ∫ g, nSeries f g * (φ g * nu s g) ∂(sweep n F) := by
  filter_upwards [exp_bound hf hφ] with s hs
  obtain ⟨b,hb,h⟩ := hs
  let L := fun g => nSeriesAbs f g * ‖φ g * nu s g‖
  let X := fun g => nSeries f g * (φ g * nu s g)
  let p := fun z : ℝ × G => fiber z.1 z.2
  have hc := hφ.continuous.mul (continuous_nu (n := n) (R := Adele F) (s := s))
  have hL : Continuous L := hf.continuous_nSeriesAbs.mul hc.norm
  have hX : Continuous X := hf.continuous_nSeries.mul hc
  have i : Integrable (L ∘ p) (volume.prod (autoMeasure n F)) := by
    refine (hb.comp_fst _).mono' (hL.comp fiber_continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Function.comp_apply, Real.norm_of_nonneg (show 0 ≤ L (p z) from
      mul_nonneg (nSeriesAbs_nonneg _ _) (norm_nonneg _))]
    exact h _ _
  have j : Integrable (X ∘ p) (volume.prod (autoMeasure n F)) := by
    refine i.mono' (hX.comp fiber_continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    dsimp only [X, L, Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_series hf _) (norm_nonneg _)
  have eq : (fun t : ℝ => Complex.exp (s * t) • fold (nSeries f) φ t) =
      fun t => ∫ g, (X ∘ p) (t,g) ∂(autoMeasure n F) := by
    ext t : 1
    rw [fold, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    dsimp only [Function.comp_apply, p, X]
    rw [nu_fiber, mul_comm, mul_assoc]
    rfl
  exact ⟨(integrable_map_measure hL.aestronglyMeasurable fiber_continuous.aemeasurable).2 i,
    by rw [LaplaceIntegrable, eq]; exact j.integral_prod_left,
    by rw [laplace, eq]
       exact ((integral_map fiber_continuous.aemeasurable hX.aestronglyMeasurable).trans
         (integral_prod (X ∘ p) j)).symm⟩

end OAI.NumberTheory.Langlands.RS
