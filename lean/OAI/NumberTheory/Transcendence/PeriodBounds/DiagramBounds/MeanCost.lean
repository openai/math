module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotGaps
import Mathlib.MeasureTheory.Integral.Prod

/-! Averaging in K3-square. -/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open MeasureTheory VolumeComparison OAI.NumberTheory.Transcendence.Schanuel
open scoped NNReal ENNReal

lemma continuous_pair : Continuous (Function.uncurry pair) := by
  apply continuous_pi
  rintro (_|_)
  · exact continuous_snd
  · exact continuous_fst

lemma pair_preserves :
    MeasurePreserving (Function.uncurry pair) (circleMeasure.prod circleMeasure) (hue Bool) := by
  refine ⟨continuous_pair.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have z : (Function.uncurry pair) ⁻¹' (Set.univ.pi s) = s true ×ˢ s false := by
    ext
    simp [Function.uncurry, pair, and_comm]
  rw [Measure.map_apply continuous_pair.measurable
    (.pi (Set.to_countable _) fun i _ => hs i), z, Measure.prod_prod]
  simp

private lemma ci {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma slices {f : Torus → ℝ} (hf : Continuous f)
    {ε : ℝ} (h : ∀ x : Circle, ∫ w, f (pair x w) ∂circleMeasure ≤ ε) :
    ∫ θ, f θ ∂(hue Bool) ≤ ε := by
  have hi : Integrable (fun x => f (Function.uncurry pair x)) (circleMeasure.prod circleMeasure) :=
    ci (hf.comp continuous_pair)
  rw [← pair_preserves.map_eq, integral_map pair_preserves.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const ε) h).trans ?_
  simp

variable {s : Finset Torus} {a h r : ℝ} {d : Torus → ℝ}

lemma continuous_gap (hd : Continuous d) : Continuous (gap a d) :=
  continuous_const.sub (hd.pow 2)

lemma conditionalMean (hd : Continuous d) (hh : 0 ≤ h) (diag : ∀ θ, -(2*h) ≤ gap a d θ)
    {ν : Measure Circle} [IsProbabilityMeasure ν] (x : Circle)
    (lower : 2*a^2 ≤ (∫ w, d (pair x w)^2 ∂ν) + h) :
    ∫ w, |gap a d (pair x w)| ∂ν ≤ 5*h := by
  have hc : Continuous (pair x) :=
    continuous_pair.comp (show Continuous (fun w => (x,w)) from continuous_const.prodMk continuous_id')
  have hi : Integrable (fun w => d (pair x w)^2) ν := ci ((hd.comp hc).pow _)
  calc
    _ ≤ ∫ w, (2*a^2 + 4*h) - d (pair x w)^2 ∂ν := by
      refine integral_mono (ci (((continuous_gap hd).comp hc).abs))
        ((integrable_const _).sub hi) fun w => ?_
      have lo := diag (pair x w)
      dsimp [Function.comp_def, gap] at *
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := by
      rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
      linarith

lemma haarMean {f : Circle → ℝ} {ν : Measure Circle} [IsProbabilityMeasure ν] {K : ℝ≥0}
    (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) (hk : circleMeasure ≤ (K : ℝ≥0∞) • ν) :
    ∫ w, f w ∂circleMeasure ≤ K * ∫ w, f w ∂ν := by
  refine (integral_mono_measure hk (.of_forall hf₀)
    ((ci hf).smul_measure ENNReal.coe_ne_top)).trans ?_
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

private lemma nearestMean (hd : Continuous d)
    (q : Torus → Torus) (hm : Measurable q)
    (herr : ∀ θ, |d θ ^ 2 - d (q θ)^2| ≤ h) :
    ∫ θ, |gap a d (q θ)| ∂(hue Bool) ≤
      (∫ θ, |gap a d θ| ∂(hue Bool)) + h := by
  have hc : Continuous (fun θ => |gap a d θ|) := (continuous_gap hd).abs
  have hi : Integrable (fun θ => |gap a d θ|) (hue Bool) := ci hc
  have le θ : |gap a d (q θ)| ≤ |gap a d θ| + h :=
    (abs_sub_le (2*a^2) (d θ^2) _).trans (add_le_add le_rfl (herr θ))
  have hj : Integrable (fun θ => |gap a d (q θ)|) (hue Bool) :=
    (hi.add (integrable_const h)).mono'
      (hc.measurable.comp hm).aestronglyMeasurable
      (.of_forall fun θ => (Real.norm_of_nonneg (abs_nonneg _)).le.trans (le θ))
  refine (integral_mono hj (hi.add (integrable_const h)) le).trans ?_
  erw [integral_add hi (integrable_const h)]
  simp

theorem settle {V : Set (Measure Circle)} {K : ℝ≥0}
    (prob : ∀ ν ∈ V, IsProbabilityMeasure ν)
    (covers : ∃ ν ∈ V, circleMeasure ≤ (K : ℝ≥0∞) • ν)
    (hd : Continuous d) (hh : 0 ≤ h) (net : Net s r)
    (close : ∀ θ θ', dist θ' θ ≤ r → |d θ ^ 2 - d θ'^2| ≤ h)
    (upper : ∀ θ ∈ s, -h ≤ gap a d θ)
    (lower : ∀ ν ∈ V, ∀ x, 2*a^2 ≤ (∫ w, d (pair x w)^2 ∂ν) + h) :
    Settlement s (insert circleMeasure V) a d ((6+5*K)*h) := by
  have diag θ : -(2*h) ≤ gap a d θ := by
    obtain ⟨z,hz,w⟩ := net θ
    have c := (abs_le.mp (close _ _ w)).2
    have l := upper z hz
    unfold gap at *
    linarith
  have cond (ν) (hv : ν ∈ V) x :=
    letI := prob ν hv
    conditionalMean hd hh diag x (lower ν hv x)
  have haar x : ∫ w, |gap a d (pair x w)| ∂circleMeasure ≤ K * (5*h) := by
    obtain ⟨ν,hv,le⟩ := covers
    have := prob ν hv
    have cx : Continuous (pair x) :=
      continuous_pair.comp (show Continuous (fun w => (x,w)) from continuous_const.prodMk continuous_id')
    exact (haarMean (((continuous_gap hd).comp cx).abs) (fun _ => abs_nonneg _) le).trans
      (mul_le_mul_of_nonneg_left (cond ν hv x) K.coe_nonneg)
  have c := mul_nonneg K.coe_nonneg hh
  have mean := slices ((continuous_gap hd).abs) haar
  refine ⟨hd, fun θ => le_trans ?_ (diag θ), ?_, mean.trans ?_,
    fun _ hq θ => (close _ _ (net.dist_nearest hq θ)).trans ?_, ?_⟩
  · linarith
  · rintro ν (rfl|hv) x
    · exact (haar x).trans (by linarith)
    · exact (cond ν hv x).trans (by linarith)
  · linarith
  · linarith
  · intro q hq hm
    refine (nearestMean hd q hm (fun θ => close _ _ (net.dist_nearest hq θ))).trans ?_
    refine (add_le_add mean le_rfl).trans ?_
    linarith

private lemma more {x y : ℝ} (y₀ : 0 ≤ y) (g : ℝ) (g₀ : 0 ≤ g)
    (h : x^2 ≤ y^2 + g) : x ≤ y + √g := by
  apply le_of_sq_le_sq _ (add_nonneg y₀ (Real.sqrt_nonneg _))
  rw [add_sq, Real.sq_sqrt g₀]
  exact h.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

theorem Settlement.gratuity {V} {t : ℝ} {fee : Torus → ℝ}
    (H : Settlement s V a d h)
    (hh : 0 ≤ h) (ht : 0 ≤ t*a) (hf : ∀ θ, 0 ≤ fee θ)
    (cost : ∀ θ ∈ s, fee θ ^ 2 ≤ (t*a)^2 + |gap a d θ| + h)
    {e : ℝ} (he : 0 ≤ e) (tiny : 3*h ≤ e^2) :
    MeshError s t a fee e := by
  have nearest q (hq : Nearest s q) :
      Excess (hue Bool) (fun θ => fee (q θ)) (t*a) e := by
    have hi : Integrable (fun θ => |gap a d θ|) (hue Bool) :=
      ci (continuous_gap H.continuous).abs
    have pos θ := add_nonneg (abs_nonneg (gap a d θ)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh)
    refine Excess.of_sqrt (hi.add (integrable_const (2*h))) pos he ?_ ?_
    · erw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
      exact (add_le_add H.mean le_rfl).trans (by linarith)
    · intro θ
      refine more ht _ (pos θ) ((cost _ (hq θ).1).trans ?_)
      have c : |gap a d (q θ)| ≤ |gap a d θ| + h :=
        (abs_sub_le (2*a^2) (d θ^2) _).trans (add_le_add le_rfl (H.mesh q hq θ))
      simp only [Pi.add_apply]
      linarith
  refine ⟨nearest, fun q hq hm => (nearest q hq).integral_sq ht ?_ (fun _ => hf _)⟩
  have hsub : Measurable (fun θ => (⟨q θ,(hq θ).1⟩ : s)) := hm.subtype_mk
  exact ((measurable_of_finite (fun x : s => fee x)).comp hsub).aestronglyMeasurable

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
