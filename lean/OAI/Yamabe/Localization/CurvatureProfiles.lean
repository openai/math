module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.Operator
public import OAI.Yamabe.Rn.Coordinates
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace OAI

/-!
# Energy accounting and curvature size classes
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Holonomy.CoreEstimates

/-!
## Small energy bookkeeping

A compactness principle: under a qualitative local continuity conclusion
for bounded-energy sequences, energy smallness implies pointwise smallness.
-/
section

open MeasureTheory Filter Set Metric Topology

/-- Energy bound on all compact subsets of a domain. -/
structure SmallEnergy (s : Set E4) (d : E4 → ℝ) (ε : ℝ) : Prop where
  continuous : ContinuousOn d s
  bound : ∀ K, IsCompact K → K ⊆ s → ∫ x in K, d x ≤ ε

namespace SmallEnergy

variable {s : Set E4} {d : E4 → ℝ} {ε : ℝ}

lemma weaken (h : SmallEnergy s d ε) {ε' : ℝ} (hε : ε ≤ ε') : SmallEnergy s d ε' :=
  ⟨h.continuous, fun K hK hs => (h.bound K hK hs).trans hε⟩

lemma bound_of_le (h : SmallEnergy s d ε) {f : E4 → ℝ} (hc : ContinuousOn f s)
    (hle : ∀ x ∈ s, f x ≤ d x)
    (K) (hK : IsCompact K) (hs : K ⊆ s) :
    ∫ x in K, f x ≤ ε :=
  (setIntegral_mono_on
    ((hc.mono hs).integrableOn_compact hK)
    ((h.continuous.mono hs).integrableOn_compact hK) hK.measurableSet
    (fun x hx => hle x (hs hx))).trans (h.bound K hK hs)

end SmallEnergy

abbrev unit : Set E4 := ball 0 1

def zoom (c : E4) (r : ℝ) (x : E4) := c + r • x

lemma zoom_deriv (c : E4) (r : ℝ) (x : E4) :
    HasFDerivAt (zoom c r) (r • ContinuousLinearMap.id ℝ E4) x :=
  (r • ContinuousLinearMap.id ℝ E4).hasFDerivAt.const_add c

lemma zoom_maps (c : E4) {r : ℝ} (hr : 0 < r) :
    MapsTo (zoom c r) unit (ball c r) := by
  intro x hx
  rw [mem_ball, zoom, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (by simpa [unit] using hx)

lemma SmallEnergy.zoomed {c : E4} {r ε : ℝ} (hr : 0 < r) {d f : E4 → ℝ}
    (h : SmallEnergy (ball c r) d ε)
    (hf : ∀ x ∈ unit, f x = r ^ 4 * d (zoom c r x)) :
    SmallEnergy unit f ε := by
  have hc : Continuous (zoom c r) :=
    continuous_iff_continuousAt.mpr fun x => (zoom_deriv ..).continuousAt
  constructor
  · exact (continuousOn_const.mul
      (h.continuous.comp hc.continuousOn (zoom_maps c hr))).congr hf
  intro K hK hs
  have hi : InjOn (zoom c r) K :=
    fun _ _ _ _ he => smul_right_injective _ hr.ne' (add_left_cancel he)
  have hb := h.bound _ (hK.image hc)
    (image_subset_iff.mpr ((zoom_maps c hr).mono_left hs))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (fun x _ => (zoom_deriv c r x).hasFDerivWithinAt) hi] at hb
  have hd : (r • ContinuousLinearMap.id ℝ E4).det = r ^ 4 := by
    change LinearMap.det (r • (LinearMap.id : E4 →ₗ[ℝ] E4)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, Rn.finrank, mul_one]
  rw [hd, abs_of_pos (by positivity : 0 < r ^ 4)] at hb
  exact le_trans (setIntegral_congr_fun hK.measurableSet
    (show EqOn f (fun x => r ^ 4 * d (zoom c r x)) K from
      fun x hx => hf x (hs hx))).le hb

lemma vol_ball (c : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball c r) = r ^ 4 * volume.real unit := by
  unfold Measure.real
  rw [Measure.addHaar_ball volume c hr, ENNReal.toReal_mul, Rn.finrank,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 4)]

/-- A light sequence with a well-defined local limit can't stay bounded
below at the center. -/
private theorem smallEnergy_limit
    {d : ℕ → E4 → ℝ} {ε : ℕ → ℝ} {η : ℝ}
    {l : Filter ℕ} [l.NeBot]
    (hz : Tendsto ε l (𝓝 0))
    (h : ∀ i, SmallEnergy unit (d i) (ε i))
    (hη : 0 < η) (ha : ∀ i, η < d i 0)
    {D : ℝ} (hd : Tendsto (fun p => d p.1 p.2) (l ×ˢ 𝓝 0) (𝓝 D)) :
    False := by
  have h0 : Tendsto (fun i => d i 0) l (𝓝 D) :=
    hd.comp (tendsto_id.prodMk tendsto_const_nhds)
  have hD : η ≤ D := ge_of_tendsto' h0 fun i => (ha i).le
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp
    (hd (Ioi_mem_nhds ((half_lt_self hη).trans_le hD)))
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ht (ball_mem_nhds 0 one_pos))
  let K := closedBall (0 : E4) r
  have hK : IsCompact K := isCompact_closedBall ..
  have hKu : K ⊆ unit := hr'.trans inter_subset_right
  have hp : 0 < volume.real K :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hr).ne' hK.measure_lt_top.ne
  have : volume.real K * (η/2) ≤ 0 := by
    apply ge_of_tendsto hz
    filter_upwards [hs] with i hi
    calc
      _ = ∫ _x in K, η/2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in K, d i x :=
        setIntegral_mono_on
          (continuousOn_const.integrableOn_compact hK)
          (((h i).continuous.mono hKu).integrableOn_compact hK) hK.measurableSet
          (fun x hx => show η/2 ≤ d i x from le_of_lt
            (hst (a := (i, x)) ⟨hi, (hr' hx).1⟩))
      _ ≤ ε i := (h i).bound K hK hKu
  exact not_lt_of_ge this (mul_pos hp (half_pos hη))

/-- Uniform pointwise threshold from local compactness. -/
theorem unit_threshold {P Z : Type} [TopologicalSpace P]
    (valid : P → Z → Prop) (d : P → Z → E4 → ℝ)
    {K : Set P} (hK : IsCompact K) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (regular : ∀ (U : Ultrafilter ℕ) (p : ℕ → P) (p0 : P) (z : ℕ → Z),
      Tendsto p (U : Filter ℕ) (𝓝 p0) →
      (∀ᶠ i in (U : Filter ℕ), valid (p i) (z i) ∧ SmallEnergy unit (d (p i) (z i)) ε₀) →
      ∃ D, Tendsto (fun y => d (p y.1) (z y.1) y.2) ((U : Filter ℕ) ×ˢ 𝓝 0) (𝓝 D))
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ p ∈ K, ∀ z, valid p z → SmallEnergy unit (d p z) ε → d p z 0 ≤ η := by
  by_contra! bad
  obtain ⟨ε, -, hp, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose p hmem z hv hl hb using fun i => bad (ε i) (hp i)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨p0, -, hconv⟩ := hK.ultrafilter_le_nhds' (U.map p)
    (show ∀ᶠ i in (U : Filter ℕ), p i ∈ K from Eventually.of_forall hmem)
  have hlim' := hlim.mono_left (Ultrafilter.of_le atTop)
  obtain ⟨D, hd⟩ := regular U p p0 z hconv ((hlim'.eventually (Iic_mem_nhds hε₀)).mono
    fun i hi => ⟨hv i, (hl i).weaken hi⟩)
  exact smallEnergy_limit hlim' hl hη hb hd

end

/-!
## Leakage estimate

Localize the ambient damped energy estimate (with loss of SD energy where
the coefficient χ is positive). On cold balls χ vanishes. On hot balls,
pay the volume of the ball for this loss.
-/
section

open MeasureTheory Filter Set Metric Topology

namespace SmallEnergy

lemma localize {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {D : X → ℝ} {ε : ℝ}
    (hc : Continuous D) (hn : ∀ x, 0 ≤ D x) (hb : (∫ x, D x ∂μ) ≤ ε)
    {f : E4 → X} {s} (hf : ContinuousOn f s)
    (change_variables : ∀ K, IsCompact K → K ⊆ s →
      ∫ x in f '' K, D x ∂μ = ∫ w in K, D (f w)) :
    SmallEnergy s (D ∘ f) ε := by
  refine ⟨hc.comp_continuousOn hf, ?_⟩
  intro K hK hs
  change ∫ w in K, D (f w) ≤ _
  rw [← change_variables K hK hs]
  exact (setIntegral_le_integral (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall hn)).trans hb

lemma leak {w : E4} {r ε M : ℝ}
    {d D : E4 → ℝ} (h : SmallEnergy (ball w r) D ε)
    (hd : ContinuousOn d (ball w r))
    (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hle : ∀ x ∈ ball w r, d x ≤ 2 * D x + M) :
    SmallEnergy (ball w r) d (2 * ε + r^4 * volume.real unit * M) := by
  refine ⟨hd, ?_⟩
  intro K hK hs
  have hi := ((h.continuous.mono hs).const_mul 2).integrableOn_compact (μ := volume) hK
  have hi' : IntegrableOn (fun _ => M) K volume :=
    continuousOn_const.integrableOn_compact hK
  calc
    _ ≤ ∫ x in K, 2 * D x + M :=
      setIntegral_mono_on ((hd.mono hs).integrableOn_compact hK) (hi.add hi')
        hK.measurableSet (fun x hx => hle x (hs hx))
    _ = 2 * (∫ x in K, D x) + volume.real K * M := by
      rw [integral_add hi hi', integral_const_mul, setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      rw [← vol_ball w hr]
      gcongr
      · exact h.bound K hK hs
      · exact measure_ball_lt_top.ne

end SmallEnergy

def leakage (L R : ℝ) :=
  2 * (2 * Real.exp (-R)) + Real.exp (-R / 2) ^ 4 * volume.real unit * (2 * L^2)

lemma leakage_limit (L : ℝ) : Tendsto (leakage L) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun R => Real.exp (-R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h₂ : Tendsto (fun R => Real.exp (-R / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
  unfold leakage
  simpa using ((h₁.const_mul 2).const_mul 2).add
    (((h₂.pow 4).mul_const (volume.real unit)).mul_const (2 * L^2))

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

structure DensityBounds (μ : Measure X) (sd asd χ : X → ℝ) (L R : ℝ) : Prop where
  sd_cont : Continuous sd
  asd_cont : Continuous asd
  χ_cont : Continuous χ
  χ_bound : ∀ x, χ x ≤ 1
  sd_bound : ∀ x, sd x ∈ Icc 0 L
  sd_int : (∫ x, (1 - χ x) * sd x ^ 2 ∂μ) ≤ Real.exp (-R)
  asd_int : (∫ x, asd x ^ 2 ∂μ) ≤ Real.exp (-R)

variable [CompactSpace X] [T2Space X] [BorelSpace X]

theorem DensityBounds.smallEnergy {μ : Measure X} [IsFiniteMeasure μ]
    {sd asd χ : X → ℝ} {L R : ℝ}
    (h : DensityBounds μ sd asd χ L R)
    {w : E4} {r : ℝ} (hr : 0 < r)
    {f : E4 → X} (hf : ContinuousOn f (ball w r))
    (hcv : ∀ K, IsCompact K → K ⊆ ball w r → ∀ D : X → ℝ,
      ∫ x in f '' K, D x ∂μ = ∫ y in K, D (f y))
    (cold : (∀ y ∈ ball w r, χ (f y) = 0) ∨ r ≤ Real.exp (-R / 2))
    {d : E4 → ℝ}
    (hd : ∀ y ∈ ball w r, d y = (sd (f y) + asd (f y)) ^ 2) :
    SmallEnergy (ball w r) d (leakage L R) := by
  let P := fun x => (1 - χ x) * sd x ^ 2
  have hP : Continuous P :=
    (continuous_const.sub h.χ_cont).mul (h.sd_cont.pow _)
  have hP0 : ∀ x, 0 ≤ P x := fun x =>
    mul_nonneg (sub_nonneg.mpr (h.χ_bound x)) (sq_nonneg _)
  let D := fun x => P x + asd x ^ 2
  have hD : SmallEnergy (ball w r) (D ∘ f) (2 * Real.exp (-R)) := by
    apply SmallEnergy.localize μ (hP.add (h.asd_cont.pow _))
      (fun x => add_nonneg (hP0 x) (sq_nonneg _)) _ hf
      (fun K hK hs => hcv K hK hs _)

    simp only [Pi.add_apply]
    rw [integral_add
      (hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((h.asd_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)), two_mul]
    exact add_le_add h.sd_int h.asd_int
  have hc : ContinuousOn d (ball w r) :=
    (((h.sd_cont.add h.asd_cont).pow 2).comp_continuousOn hf).congr hd
  unfold leakage
  rcases cold with hcold | hsmall
  · refine (hD.leak hc hr.le (le_refl 0) ?_).weaken ?_
    · intro y hy
      simp only [hd y hy, Function.comp_apply, D, P, hcold y hy]
      nlinarith [sq_nonneg (sd (f y) - asd (f y))]
    · rw [mul_zero]
      exact add_le_add_right (by positivity) _
  · refine (hD.leak hc hr.le (by positivity : 0 ≤ 2 * L^2) ?_).weaken ?_
    · intro y hy
      rw [hd y hy, Function.comp_apply]
      unfold D
      have ⟨h0, h1⟩ := h.sd_bound (f y)
      nlinarith [sq_nonneg (sd (f y) - asd (f y)), hP0 (f y)]
    · gcongr

end

/-!
## Compactness to regularity, with rescaling

Abstract format: a family of classes of curvature size functions.
For a given equation these are witnessed by smooth solutions with
bounded spinor.
-/
section

open Filter Set Metric Topology

/-- CurvatureProfiles of candidate curvature size functions on a domain. -/
abbrev CurvatureProfiles := Set E4 → (E4 → ℝ) → Prop

variable {P : Type} [TopologicalSpace P]

/-- Uniform small-energy estimate at arbitrary scales, parameters in
compacts. -/
def ScaleInvariantEstimate (q : P → CurvatureProfiles) : Prop :=
  ∀ {S : Set P}, IsCompact S →
    ∀ {K : Set E4}, IsCompact K →
    ∀ {η : ℝ}, 0 < η →
    ∃ ε > 0, ∀ p ∈ S, ∀ w ∈ K, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ d : E4 → ℝ,
      q p (ball w r) d → SmallEnergy (ball w r) (fun x => d x ^ 2) ε →
      d w * r ^ 2 ≤ η

/-- Compactness conclusion at unit scale. -/
def Bounded (q : P → CurvatureProfiles) : Prop :=
  ∃ ε > 0, ∀ (U : Ultrafilter ℕ) (p : ℕ → P) (p0 : P) (d : ℕ → E4 → ℝ),
    Tendsto p (U : Filter ℕ) (𝓝 p0) →
    (∀ᶠ i in (U : Filter ℕ), q (p i) unit (d i) ∧ SmallEnergy unit (fun x => d i x ^ 2) ε) →
    ∃ D, Tendsto (fun y => d y.1 y.2) ((U : Filter ℕ) ×ˢ 𝓝 0) (𝓝 D)

theorem Bounded.threshold {q : P → CurvatureProfiles} (h : Bounded q)
    {K : Set P} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ p ∈ K, ∀ d : E4 → ℝ,
      q p unit d → SmallEnergy unit (fun x => d x ^ 2) ε → d 0 ≤ η := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨ε, hε, he⟩ := unit_threshold (fun p => q p unit) (fun _ d x => d x ^ 2)
    hK hδ (fun U p p0 d hc hin => by
      obtain ⟨D, hD⟩ := h U p p0 d hc hin
      exact ⟨_, hD.pow 2⟩) (pow_pos hη 2)
  exact ⟨ε, hε, fun p hp d hd hl => le_of_sq_le_sq (he p hp d hd hl) hη.le⟩

theorem Bounded.regular {q : P → CurvatureProfiles} {Q : P × E4 × ℝ → CurvatureProfiles}
    (h : Bounded Q)
    (hzoom : ∀ p w r d, 0 < r → q p (ball w r) d →
      Q (p, w, r) unit (fun x => d (zoom w r x) * r ^ 2)) :
    ScaleInvariantEstimate q := by
  intro S hS K hK η hη
  obtain ⟨ε, hε, he⟩ := h.threshold
    (hS.prod (hK.prod (isCompact_Icc (a := 0) (b := 1)))) hη
  refine ⟨ε, hε, ?_⟩
  intro p hp w hw r hr d hd hl
  simpa [zoom] using he (p, w, r) ⟨hp, hw, hr.1.le, hr.2⟩ _
    (hzoom p w r d hr.1 hd) (hl.zoomed hr.1 (by intros; ring))

end

/-!
## Curvature sizes from solutions
-/
section

open Filter Set Topology
open Manifolds
open scoped Yamabe.NormedInstances
open Monopole

variable {Z E : Type} [TopologicalSpace Z] [Space Z] [Model Z E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient curvature cost density. -/
def curv (q : Equation Z) (B : Bundle Z SpinGaugeGroup) (z : Configuration Z) (x : Z) : ℝ :=
  ‖q.Fplus B z.A x‖ + ‖q.Fminus B z.A x‖

theorem curv_nonneg (q : Equation Z) (B : Bundle Z SpinGaugeGroup) (z : Configuration Z) (x : Z) :
    0 ≤ curv q B z x := add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- CurvatureRealization that d could be curvature size at x, via solution fields z. -/
structure CurvatureRealization (L : ℝ) (q : Equation Z) (B : Bundle Z SpinGaugeGroup)
    (z : Configuration Z)
    (x : Z) (d : ℝ) : Prop where
  smooth : B.SmoothConfigAt ⊤ z x
  op : q.operator B z x = 0
  bv : ‖z.v x‖ ≤ L
  curv_eq : curv q B z x = d

/-- CurvatureProfiles of curvature sizes coming from solutions on the trivial bundle. -/
def cand (L : ℝ) (q : Equation E4) : CurvatureProfiles :=
  fun s d => ∃ z, ∀ x ∈ s, CurvatureRealization L q 1 z x (d x)

end

end Yamabe.Localization.Holonomy.CoreEstimates

end

end OAI
