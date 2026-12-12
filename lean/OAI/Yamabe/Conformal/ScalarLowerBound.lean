module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Rn.Coordinates
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.LaplacianRegularity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.Tensors

/-!
# A lower bound for the Yamabe invariant

Hölder's inequality bounds the Yamabe quotient of a metric from below by
the negative of the L² norm of the negative part of its scalar curvature.
Metrics with total squared scalar curvature approaching 128π² or less
therefore give the lower bound −8√2π for the invariant.
-/

namespace OAI

open Filter MeasureTheory

namespace Yamabe.Conformal
open Yamabe.Manifolds

public noncomputable section

venue X E4

/-- Squared L² norm of the negative part of scalar curvature. -/
@[expose] def negativeScalarEnergy (g : Riemannian X) : ℝ :=
  ∫ x, (max (-g.scalar x) 0) ^ 2 ∂g.volumeMeasure

/-- Yamabe quotient, using the conformal Laplacian normalization. -/
@[expose] def intrinsicQuotient (g : Riemannian X) (u : X → ℝ) : ℝ :=
  (∫ x, 6 * diff u x (gradient g u x) + g.scalar x * u x ^ 2 ∂g.volumeMeasure) /
    Real.sqrt (∫ x, u x ^ 4 ∂g.volumeMeasure)

/-- Yamabe constant of the conformal class (defined here using a representative metric). -/
@[expose] def intrinsicConstant (g : Riemannian X) : EReal :=
  ⨅ (u : X → ℝ) (_ : Smooth ⊤ u) (_ : ∀ x, 0 < u x), (intrinsicQuotient g u : EReal)

variable (X) in
/-- Yamabe invariant of the manifold. -/
@[expose] def intrinsicInvariant : EReal :=
  ⨆ (g : Riemannian X) (_ : g.SmoothMetric ⊤), intrinsicConstant g

variable {g : Riemannian X} {u v : X → ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
lemma smooth_gradientPairing (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hv : Smooth ⊤ v) :
    Smooth ⊤ (fun x => diff u x (gradient g v x)) :=
  Bundle.smoothSection_one.mp ((hu.smoothSection_dual_diff (n := ⊤)).clm_apply (hv.gradient hg))

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
lemma gradientPairing_self_nonneg (hg : g.SmoothMetric ⊤) (u : X → ℝ) (x : X) :
    0 ≤ diff u x (gradient g u x) := by
  have hx := (hg x).isGram
  have e : g x (gradient g u x) = diff u x := hx.apply_inverse _
  rw [← e]
  exact hx.nonneg _

variable [CompactSpace X] [Nonempty X]

lemma integral_pow_four_pos (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hp : ∀ x, 0 < u x) :
    0 < ∫ x, u x ^ 4 ∂g.volumeMeasure := by
  have := hg.isLocallyFiniteMeasure
  have := hg.isOpenPosMeasure
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have h := hu.continuous.pow 4
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) h
    (h.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun y => pow_nonneg (hp y).le _) (pow_pos (hp x) _).ne'

lemma neg_norm_le_quotient
    (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hp : ∀ x, 0 < u x) :
    -Real.sqrt (negativeScalarEnergy g) ≤ intrinsicQuotient g u := by
  have := hg.isLocallyFiniteMeasure
  have hR := (hg.smooth_scalar ⊤).continuous
  let w : X → ℝ := fun x => max (-g.scalar x) 0
  have hw : Continuous w := hR.neg.max continuous_const
  have hw0 : 0 ≤ᵐ[g.volumeMeasure] w := Eventually.of_forall (fun _ => le_max_right _ _)
  have h2 := hu.continuous.pow 2
  have h2n : 0 ≤ᵐ[g.volumeMeasure] fun x => u x ^ 2 := Eventually.of_forall (fun _ => sq_nonneg _)
  unfold intrinsicQuotient
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (integral_pow_four_pos hg hu hp)), neg_mul]
  apply le_trans (b := -(∫ x, w x * u x ^ 2 ∂g.volumeMeasure))
  · rw [neg_le_neg_iff]
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hw0 h2n
      (hw.memLp_of_hasCompactSupport (.of_compactSpace _))
      (h2.memLp_of_hasCompactSupport (.of_compactSpace _))
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [Real.rpow_two, ← pow_mul] using! h
  rw [← integral_neg]
  have hnum :=
    ((continuous_const (y := (6 : ℝ))).mul (smooth_gradientPairing hg hu hu).continuous).add
      (hR.mul h2)
  refine integral_mono
    ((hw.mul h2).neg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hnum.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro x
  dsimp only
  rw [← neg_mul]
  have h : -w x ≤ g.scalar x := neg_le.mp (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (gradientPairing_self_nonneg hg u x)))

lemma neg_norm_le_constant (hg : g.SmoothMetric ⊤) :
    ((-Real.sqrt (negativeScalarEnergy g) : ℝ) : EReal) ≤ intrinsicConstant g :=
  le_iInf fun _ => le_iInf fun hu => le_iInf fun hp =>
    EReal.coe_le_coe (neg_norm_le_quotient hg hu hp)

lemma neg_norm_le_invariant (hg : g.SmoothMetric ⊤) :
    ((-Real.sqrt (negativeScalarEnergy g) : ℝ) : EReal) ≤ intrinsicInvariant X :=
  (neg_norm_le_constant hg).trans <|
    le_iSup_of_le g <| le_iSup_of_le hg le_rfl

omit [Nonempty X] in
lemma negativeScalarEnergy_le (hg : g.SmoothMetric ⊤) :
    negativeScalarEnergy g ≤ ∫ x, g.scalar x ^ 2 ∂g.volumeMeasure := by
  have := hg.isLocallyFiniteMeasure
  have hR := (hg.smooth_scalar ⊤).continuous
  unfold negativeScalarEnergy
  refine integral_mono
    (((hR.neg.max continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hR.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  intro x
  dsimp only
  rcases le_total (-g.scalar x) 0 with h | h
  · rw [max_eq_right h, sq, mul_zero]; exact sq_nonneg _
  · rw [max_eq_left h, neg_sq]

lemma neg_sqrt_le_invariant {B : ℝ}
    (hex : ∀ ε : ℝ, 0 < ε → ∃ g : Riemannian X, g.SmoothMetric ⊤ ∧ negativeScalarEnergy g ≤ B + ε) :
    ((-Real.sqrt B : ℝ) : EReal) ≤ intrinsicInvariant X := by
  have hc : Continuous (fun t : ℝ => ((-Real.sqrt (B + t) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.add continuous_id).sqrt.neg
  rw [← add_zero B]
  refine le_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨g, hg, hle⟩ := hex ε hε
  exact (EReal.coe_le_coe (neg_le_neg (Real.sqrt_le_sqrt hle))).trans
    (neg_norm_le_invariant hg)

/-- The numerical lower bound in the family theorem, given metrics approaching the
corresponding bound on integral of squared scalar curvature. -/
theorem lower_bound_of_scalarEnergy
    (hex : ∀ ε : ℝ, 0 < ε → ∃ g : Riemannian X, g.SmoothMetric ⊤ ∧
      (∫ x, g.scalar x ^ 2 ∂g.volumeMeasure) ≤ 128 * Real.pi ^ 2 + ε) :
    ((-8 * Real.sqrt 2 * Real.pi : ℝ) : EReal) ≤ intrinsicInvariant X := by
  have e : Real.sqrt (128 * Real.pi ^ 2) = 8 * Real.sqrt 2 * Real.pi := by
    rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq Real.pi_pos.le]
  rw [neg_mul, neg_mul, ← e]
  apply neg_sqrt_le_invariant
  intro ε hε
  obtain ⟨g, hg, hle⟩ := hex ε hε
  exact ⟨g, hg, (negativeScalarEnergy_le hg).trans hle⟩

end
end Yamabe.Conformal

end OAI
