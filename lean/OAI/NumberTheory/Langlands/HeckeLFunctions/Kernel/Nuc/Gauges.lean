module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Cycle
public import OAI.NumberTheory.Langlands.Schatten.TC
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Basic

/-!
# Lift sample estimates to mode sums; properties of gauges
-/

@[expose] public section

noncomputable section

/-! ## Compact partial transform and band property -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open MeasureTheory.Langlands
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped FourierTransform

variable {K : Type} [Group K] [TopologicalSpace K]
  (ρ : UDual K)

abbrev Op (ρ : UDual K) := ρ.Space →L[ℂ] ρ.Space

def compactOp (k : K) : Op ρ :=
  LinearMap.toContinuousLinearMap (ρ.act k)

lemma xi_eq (t z) : xi ρ t z = Energy.cis (t * Energy.x z) • compactOp ρ z.2 := by
  rw [xi, TimeMode.act_apply, Energy.x, ← time_cis]
  rfl

@[fun_prop] lemma continuous_compactOp : Continuous (compactOp ρ) := by
  rw [continuous_clm_apply]
  exact ρ.urep.continuous_act

lemma continuous_xi_joint :
    Continuous (fun p : ℝ × TimeGroup K => xi ρ p.1 p.2) := by
  simp_rw [xi_eq, Energy.x]
  have : Continuous Energy.cis := continuous_subtype_val.comp Real.continuous_fourierChar
  fun_prop

lemma continuous_xi (t) : Continuous (xi ρ t) := by
  rw [continuous_clm_apply]; exact (mode ρ t).urep.continuous_act

lemma norm_xi_le (t z) : ‖xi ρ t z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact ((mode ρ t).urep.norm_act _ _).le

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {f : TimeGroup K → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def pane (P : K → E) (f : TimeGroup K → ℂ) (x : ℝ) :=
  ∫ k, f (Multiplicative.ofAdd x,k) • P k⁻¹ ∂haarProb K

structure View (P : K → E) (X : ℝ → TimeGroup K → E)
    (A : (TimeGroup K → ℂ) → ℝ → E) : Prop where
  cp : Continuous P
  cx (t) : Continuous (X t)
  x_eq (t z) : X t z = Energy.cis (t * Energy.x z) • P z.2
  a_eq (f t) : A f t = ∫ z, f z • X t z⁻¹ ∂kappa K

lemma transform_view :
    View (compactOp ρ) (xi ρ) (fun f => transform f ρ) :=
  ⟨continuous_compactOp ρ, continuous_xi ρ, xi_eq ρ, fun _ _ => rfl⟩

variable {P : K → E}

lemma continuous_pane (hp : Continuous P) (hf : Test f) : Continuous (pane P f) := by
  rw [← continuousOn_univ]
  unfold pane
  refine continuousOn_integral_of_compact_support isCompact_univ ?_ (by simp)
  unfold Function.uncurry
  apply Continuous.continuousOn
  have := hf.cont
  fun_prop

lemma inside_pane {T} (h : Box T f) : Sampling.Inside T (pane P f) := by
  intro x hx
  simp_rw [pane, fun k => h (Multiplicative.ofAdd x,k) hx, zero_smul]
  exact integral_zero ..

omit [NormedSpace ℂ E] in
lemma integrable_inside {g : ℝ → E} {T} (hc : Continuous g) (hi : Sampling.Inside T g) :
    Integrable g := by
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 T) ?_)
  intro x hx
  simpa using le_of_not_gt (fun e => hx (hi x e))

lemma integrable_pane (hp : Continuous P) (hf : Test f) : Integrable (pane P f) :=
  let ⟨_,h⟩ := hf.box
  integrable_inside (continuous_pane hp hf) (inside_pane h)

namespace View

variable {X : ℝ → TimeGroup K → E} {A : (TimeGroup K → ℂ) → ℝ → E}
  (h : View P X A)

include h

lemma int (hf : Test f) (t) :
    Integrable (fun z => f z • X t z⁻¹) (kappa K) := by
  apply (hf.cont.smul ((h.cx t).comp continuous_inv)).integrable_of_hasCompactSupport
  exact hf.supp.smul_right

lemma add [CompleteSpace E] {g} (hf : Test f) (hg : Test g) (t) :
    A (f+g) t = A f t + A g t := by
  rw [h.a_eq, h.a_eq, h.a_eq, ← integral_add (h.int hf t) (h.int hg t)]
  simp [add_smul]

lemma smul (c : ℂ) (f t) : A (c • f) t = c • A f t := by
  rw [h.a_eq, h.a_eq, ← integral_smul]
  simp [mul_smul]

lemma ft (hf : Test f) : A f = 𝓕 (pane P f) := by
  ext1 t
  rw [h.a_eq, kappa, integral_prod _ (h.int hf t), Real.fourier_eq]
  change (∫ x : ℝ, ∫ k, f (Multiplicative.ofAdd x, k) • X t (Multiplicative.ofAdd x,k)⁻¹
    ∂haarProb K) = _
  congr 1
  ext1 x
  rw [pane]
  change _ = Energy.cis (-inner ℝ x t) • (_ : E)
  rw [← integral_smul]
  congr 1
  ext1 k
  rw [h.x_eq, smul_comm]
  simp [Energy.x]

lemma cont (hf : Test f) : Continuous (A f) := by
  rw [h.ft hf]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_pane h.cp hf)

end View

lemma pane_mul (m : ℝ → ℂ) (x) :
    pane P (fun z => m z.1.toAdd * f z) x = m x • pane P f x := by
  unfold pane
  rw [← integral_smul]
  simp [mul_smul]

variable {X : ℝ → TimeGroup K → E} {A : (TimeGroup K → ℂ) → ℝ → E}

lemma View.transfer {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (h : View P X A) (L : E ≃L[ℂ] F) :
    View (L ∘ P) (fun t z => L (X t z)) (fun f t => L (A f t)) where
  cp := L.continuous.comp h.cp
  cx t := L.continuous.comp (h.cx t)
  x_eq t z := by rw [h.x_eq, map_smul]; rfl
  a_eq f t := by rw [h.a_eq, ← L.integral_comp_comm]; simp_rw [map_smul]

lemma View.band (h : View P X A) (hf : Test f) {T} (hs : Box T f) :
    Sampling.Band T (A f) :=
  ⟨_,continuous_pane h.cp hf,inside_pane hs,(h.ft hf).symm⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

/-! ## Gauge comparisons -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]

def fee (f : TimeGroup K → ℂ) (ρ : UDual K) (t) :=
  eTraceNorm (transform f ρ t)

lemma measurable_fee {f : TimeGroup K → ℂ} (hf : Test f) (ρ : UDual K) :
    Measurable (fee f ρ) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_eTraceNorm
  intro x y
  have hc := (transform_view ρ).cont hf
  exact continuous_const.inner (hc.clm_apply continuous_const)

variable [Wave K]

def modePrice (f : TimeGroup K → ℂ) (ρ : UDual K) :=
  ∫⁻ t, (weight ρ t : ℝ≥0∞) * fee f ρ t

def samplePrice (f : TimeGroup K → ℂ) (ρ : UDual K) :=
  ∫⁻ t, fee f ρ t ∂samples ρ

def sampleGauge (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Wave K] : Gauge K :=
  fun f => ∑' ρ : UDual K, (ρ.dim : ℝ≥0∞) * samplePrice f ρ

lemma weightedGauge_eq (f : TimeGroup K → ℂ) :
    weightedGauge K f = ∑' ρ : UDual K, (ρ.dim : ℝ≥0∞) * modePrice f ρ := rfl

lemma gauge_add (mw : Sampling.Moderate (weight (K := K)))
    {f g : TimeGroup K → ℂ} (hf : Test f) (hg : Test g) :
    weightedGauge K (f+g) ≤ weightedGauge K f + weightedGauge K g := by
  simp only [weightedGauge_eq]
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro ρ
  rw [← mul_add]
  apply mul_le_mul_right
  unfold modePrice
  rw [← lintegral_add_left]
  swap
  · exact (mw.meas ρ).coe_nnreal_ennreal.mul (measurable_fee hf ρ)
  apply lintegral_mono
  intro t
  dsimp only
  rw [← mul_add]
  apply mul_le_mul_right
  unfold fee
  rw [(transform_view ρ).add hf hg]
  apply eTraceNorm_add_le

lemma gauge_smul (f : TimeGroup K → ℂ) (c : ℂ) :
    weightedGauge K (c • f) = ‖c‖ₑ * weightedGauge K f := by
  simp only [weightedGauge_eq]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ρ
  rw [mul_left_comm ‖c‖ₑ]
  congr 1
  unfold modePrice
  rw [← lintegral_const_mul' _ _ (enorm_ne_top)]
  unfold fee
  simp_rw [(transform_view ρ).smul, eTraceNorm_smul]
  simp [mul_left_comm]

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Wave K] in
private lemma totalize {x y : UDual K → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ ρ, x ρ ≤ c * y ρ) :
    (∑' ρ, ρ.dim * x ρ) ≤ c * ∑' ρ, ρ.dim * y ρ := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun ρ => by rw [mul_left_comm c]; exact mul_le_mul_right (h ρ) _

variable
  (L : ∀ ρ : UDual K, Op ρ ≃L[ℂ] TC ℂ ρ.Space ρ.Space)
  (hl : ∀ ρ x, eTraceNorm x = ‖L ρ x‖ₑ)
  (s : Sampling.Comparison (weight (K := K)) samples)

include hl s

theorem gauge_compare : Compare (weightedGauge K) (sampleGauge K) := by
  constructor
  · intro T
    obtain ⟨c,h⟩ := s.upper T
    refine ⟨c, fun f hf hs => ?_⟩
    rw [weightedGauge_eq]
    refine totalize fun ρ => ?_
    simp_rw [modePrice, samplePrice, fee, hl ρ]
    exact h ρ (((transform_view ρ).transfer (L ρ)).band hf hs)
  · intro T
    obtain ⟨c,h⟩ := s.lower T
    refine ⟨c, fun f hf hs => ?_⟩
    rw [weightedGauge_eq]
    refine totalize fun ρ => ?_
    simp_rw [modePrice, samplePrice, fee, hl ρ]
    exact h ρ (((transform_view ρ).transfer (L ρ)).band hf hs)

open scoped FourierTransform ContDiff

omit hl in
private lemma mode_mul (T : ℝ) (m : ℝ → ℂ) (hm : ContDiff ℝ ∞ m) :
    ∃ c : ℝ≥0, ∀ (ρ : UDual K) {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] [CompleteSpace E] {P X A}, View P X (E := E) A →
      ∀ f : TimeGroup K → ℂ, Test f → Box T f →
      Sampling.weightNorm (weight ρ) (A fun z => m z.1.toAdd * f z) ≤
        c * Sampling.weightNorm (weight ρ) (A f) := by
  obtain ⟨c,h⟩ := s.mul T hm
  refine ⟨c, ?_⟩
  intro ρ E _ _ _ P X A ha f hf hs
  have ht : Test (fun z => m z.1.toAdd * f z) := hf.mul (hm.continuous.comp (by fun_prop))
  rw [ha.ft hf, ha.ft ht]
  rw [show pane P (fun z => m z.1.toAdd * f z) = fun x => m x • pane P f x from
    funext (pane_mul _)]
  exact h ρ (continuous_pane ha.cp hf) (inside_pane hs)

theorem gauge_mul {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m) :
    Dom (weightedGauge K) (fun f => weightedGauge K fun z => m z.1.toAdd * f z) := by
  intro T
  obtain ⟨c,h⟩ := mode_mul s T m hm
  refine ⟨c, fun f hf hs => ?_⟩
  dsimp only
  rw [weightedGauge_eq, weightedGauge_eq]
  refine totalize fun ρ => ?_
  simp_rw [modePrice, fee, hl ρ]
  exact h ρ ((transform_view ρ).transfer (L ρ)) f hf hs

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
