module

public import OAI.Yamabe.Conformal.ScalarLowerBound
public import OAI.Yamabe.Conformal.ScalarRescaling
import OAI.Yamabe.Continuation.ResolventEstimates
import OAI.Yamabe.Manifolds.Bundle.SobolevConnections
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.LaplacianIntegrals
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianMaximum
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
# Yamabe upper bound by supersolution iteration

Suppose the L² norm of the negative part of scalar curvature is at least
`c > 0` for every smooth metric. For each metric with scalar curvature
`R`, we construct smooth positive supersolutions with nonnegative residual
`−6Δu + Ru + u³` of arbitrarily small integral. We solve a sequence of
linear equations with operator `−6Δ + k`. For large `k` the right-hand
side `(k − R)u − u³` is increasing on the range of the supersolutions.

The rescaled metric `u²g` has scalar curvature at least −1. The gap
forces its volume to be at least `c²`. Integration of the residual
bounds the normalized total scalar curvature by `−c` plus an arbitrarily
small error. This proves the upper bound for the Yamabe invariant.
-/

namespace OAI

noncomputable section

namespace Yamabe.Conformal

open Manifolds MeasureTheory

venue X E4
variable {g : Riemannian X} {u v : X → ℝ}

/-! ## Yamabe quotient as normalized total scalar curvature -/

/-- The volume measure scales with the fourth power. -/
public lemma integral_scale (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hp : ∀ x, 0 < u x)
    (f : X → ℝ) :
    ∫ x, f x ∂(scale g u).volumeMeasure = ∫ x, u x ^ 4 * f x ∂g.volumeMeasure := by
  have e (x) : (scale g u).relativeDensity g x = u x ^ 4 := by
    calc
      _ = u x ^ Module.finrank ℝ E4 * (g x).relativeDensity (g x) := by
        unfold Riemannian.relativeDensity scale
        simp only [Gram.relativeDensity]
        rw [Gram.density_smul _ _ _ (sq_nonneg _), Real.sqrt_sq (hp x).le, mul_div_assoc]
      _ = _ := by rw [(hg.isGram x).rel_self, mul_one, E4.finrank]
  have hgO : g.SmoothMetricOn ⊤ Set.univ := fun x _ => hg x
  have hhO : (scale g u).SmoothMetricOn ⊤ Set.univ := fun x _ => smooth_scale hg hu hp x
  simpa only [Set.image_id, setIntegral_univ, smul_eq_mul, e] using!
    (Riemannian.cov_relativeDensity MeasurableSet.univ hgO hhO).integral_image f

variable [Boundaryless X] [CompactSpace X]

omit [Boundaryless X] in
private lemma integrable_of_smooth (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) :
    Integrable u g.volumeMeasure := by
  have := hg.isLocallyFiniteMeasure
  exact hu.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Normalized total scalar curvature. -/
@[expose] public def normalizedScalarIntegral (g : Riemannian X) : ℝ :=
  (∫ x, g.scalar x ∂g.volumeMeasure) / Real.sqrt (∫ _x, (1 : ℝ) ∂g.volumeMeasure)

public lemma quotient_eq_normalizedScalarIntegral (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u)
    (hp : ∀ x, 0 < u x) :
    intrinsicQuotient g u = normalizedScalarIntegral (scale g u) := by
  unfold intrinsicQuotient normalizedScalarIntegral
  simp only [integral_scale hg hu hp, mul_one]
  congr 1
  -- Integrands differ by a multiple of Δ(u²).
  rw [← sub_eq_zero, ← integral_sub]
  · have h : Smooth 2 (u * u) := (hu.mul hu).of_le le_top
    calc
      _ = ∫ x, 3 * laplacian g (u * u) x ∂g.volumeMeasure := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [laplacian_mul (hg.isGram x) (hu.of_le le_top x) (hu.of_le le_top x)]
        linear_combination -(u x) * scale_scalar hg hu hp x
      _ = 0 := by
        rw [integral_const_mul, integral_laplacian_eq_zero (hg.of_le le_top) h, mul_zero]
  · exact integrable_of_smooth hg ((smooth_const.mul (smooth_gradientPairing hg hu hu)).add
      ((hg.smooth_scalar ⊤).mul (hu.pow 2)))
  · exact integrable_of_smooth hg ((hu.pow 4).mul ((smooth_scale hg hu hp).smooth_scalar ⊤))

omit [Boundaryless X] [CompactSpace X] in
omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    [Unparameterized X] [RegularModel X ⊤] in
public lemma constant_le_quotient (g : Riemannian X) (hu : Smooth ⊤ u) (hp : ∀ x, 0 < u x) :
    intrinsicConstant g ≤ (intrinsicQuotient g u : EReal) :=
  iInf_le_of_le u (iInf_le_of_le hu (iInf_le _ hp))

private lemma constant_le_rescaled (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hp : ∀ x, 0 < u x) :
    intrinsicConstant g ≤ intrinsicConstant (scale g u) := by
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun hq => ?_
  have e : scale (scale g u) v = scale g (fun x => v x * u x) := by
    funext x
    simp only [scale, mul_pow, mul_smul]
  have hp' (x) := mul_pos (hq x) (hp x)
  rw [quotient_eq_normalizedScalarIntegral (smooth_scale hg hu hp) hv hq, e,
    ← quotient_eq_normalizedScalarIntegral hg (hv.mul hu) hp']
  exact constant_le_quotient _ (hv.mul hu) hp'

/-- The Yamabe constant depends only on the conformal class. -/
public theorem constant_scale (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hp : ∀ x, 0 < u x) :
    intrinsicConstant (scale g u) = intrinsicConstant g := by
  refine le_antisymm ?_ (constant_le_rescaled hg hu hp)
  have h := constant_le_rescaled (smooth_scale hg hu hp) (hu.inv fun x => (hp x).ne')
    (fun x => inv_pos.mpr (hp x))
  have e : scale (scale g u) (fun x => (u x)⁻¹) = g := by
    funext x
    simp only [scale, smul_smul, ← mul_pow, inv_mul_cancel₀ (hp x).ne', one_pow, one_smul]
  rwa [e] at h

namespace Iteration

variable [Nonempty X]

private def shiftedLaplacian (g : Riemannian X) (k : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  -6 * laplacian g u x + k * u x

/-! ## Inverting L -/

open Sobolev Continuation.ResolventProbe in
omit [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
/-- Smooth solvability for a positively shifted scalar Laplacian.
Specialize the resolvent to the trivial representation, a smooth
right-hand side, and the zero connection. -/
private theorem exists_solve_shiftedLaplacian
    (hg : g.SmoothMetric ⊤) {k : ℝ} (hk : 0 < k)
    {f : X → ℝ} (hf : Smooth ⊤ f) :
    ∃ u : X → ℝ, Smooth ⊤ u ∧ ∀ x, shiftedLaplacian g k u x = f x := by
  let W : VectorBundle X ℝ := 1
  let ρ : (ℝ ≃L[ℝ] ℝ) →G (ℝ ≃L[ℝ] ℝ) := 1
  have hρ (σ) (z) : ‖ρ σ z‖ = ‖z‖ := rfl
  have hw : W.Regular ⊤ := Bundle.regular_one
  have hc : W.SmoothConnection ⊤ 0 := fun _ => Bundle.smoothConnectionWithin_one_zero
  let F := fun x => k⁻¹ * f x
  have hF : W.SmoothSection ⊤ F := Bundle.smoothSection_one.mpr (smooth_const.mul hf)
  let u := resolvent W g 0 (6 * k⁻¹) F
  have sol (m : ℕ) [HighOrder m] : W.SobolevSection (m + 2) u ∧
      Helmholtz W g 0 (6 * k⁻¹) u = F := by
    have hh := R_solution hρ hw hg (hc.cSob (m := m + 1)) (show 0 < 6 * k⁻¹ by positivity) (f := F)
    rw [show W.push ρ = W from Bundle.push_one ρ, Connection.push_zero] at hh
    exact hh (hF.sob hw)
  have hu : W.SmoothSection ⊤ u := by
    apply Bundle.smoothSection_of_sob hw 18
    intro m hm
    have : HighOrder (m - 2) := ⟨by omega⟩
    simpa only [Nat.sub_add_cancel (show 2 ≤ m by omega)] using (sol (m - 2)).1
  refine ⟨u, Bundle.smoothSection_one.mp hu, fun x => ?_⟩
  have h := congrFun (sol 16).2 x
  change u x - 6 * k⁻¹ * laplacian g u x = k⁻¹ * f x at h
  field_simp at h
  unfold shiftedLaplacian
  linear_combination h

variable {k D : ℝ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
private lemma comparison (hg : g.SmoothMetric ⊤) (hk : 0 < k)
    (hu : Smooth ⊤ u) (hv : Smooth ⊤ v) (x : X) :
    ∃ y, k * (u x - v x) ≤ shiftedLaplacian g k u y - shiftedLaplacian g k v y := by
  have h : Smooth ⊤ (u - v) := hu.sub hv
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuous.continuousOn
  refine ⟨y, (mul_le_mul_of_nonneg_left (hy (Set.mem_univ x)) hk.le).trans ?_⟩
  have hm := hy.isLocalMax Filter.univ_mem
  have hl := laplacian_nonpos (Boundaryless.inside y) (hg.isGram y) (h.of_le le_top y) hm
  rw [laplacian_sub (hu.of_le le_top y) (hv.of_le le_top y)] at hl
  unfold shiftedLaplacian
  rw [Pi.sub_apply]
  linear_combination 6 * hl

/-! ## Approximate solutions by supersolution iteration -/

private def residual (g : Riemannian X) (u : X → ℝ) (x : X) : ℝ :=
  -6 * laplacian g u x + g.scalar x * u x + u x ^ 3

private def reaction (g : Riemannian X) (k : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  (k - g.scalar x) * u x - u x ^ 3

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X]
    [Nonempty X] in
private lemma residual_eq_sub (g : Riemannian X) (k : ℝ) (u : X → ℝ) (x : X) :
    residual g u x = shiftedLaplacian g k u x - reaction g k u x := by
  unfold residual shiftedLaplacian reaction
  ring

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] [Nonempty X] in
private lemma smooth_reaction (hg : g.SmoothMetric ⊤) (k : ℝ) (hu : Smooth ⊤ u) : Smooth ⊤
    (reaction g k u) :=
  ((smooth_const.sub (hg.smooth_scalar ⊤)).mul hu).sub (hu.pow 3)

private lemma reaction_strictMonoOn {d D : ℝ} (hd : 3 * D ^ 2 < d) :
    StrictMonoOn (fun t => d * t - t ^ 3) (Set.Icc 0 D) := by
  rintro a ⟨ha, haD⟩ b ⟨hb, hbD⟩ hab
  have h : 0 < d - (a ^ 2 + a * b + b ^ 2) := by
    linear_combination hd + pow_le_pow_left₀ ha haD 2 +
      mul_le_mul haD hbD hb (ha.trans haD) + pow_le_pow_left₀ hb hbD 2
  linear_combination mul_pos (sub_pos.mpr hab) h

private structure Supersolution (g : Riemannian X) (D : ℝ) (u : X → ℝ) : Prop where
  smooth : Smooth ⊤ u
  pos : ∀ x, 0 < u x
  bound : ∀ x, u x ≤ D
  residual_nonneg : ∀ x, 0 ≤ residual g u x

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X]
    [Nonempty X] in
private lemma reaction_pos (hK : ∀ x, 3 * D ^ 2 < k - g.scalar x)
    (hu : Supersolution g D u) (x : X) : 0 < reaction g k u x := by
  have h := hu.pos x
  have hb := hu.bound x
  have hm := reaction_strictMonoOn (hK x) ⟨le_rfl, h.le.trans hb⟩ ⟨h.le, hb⟩ h
  simpa [reaction] using hm

omit [MeasurableSpace X] [BorelSpace X] in
/-- One monotone iteration step. -/
private lemma supersolution_step (hg : g.SmoothMetric ⊤) (hk : 0 < k)
    (hK : ∀ x, 3 * D ^ 2 < k - g.scalar x) (hu : Supersolution g D u) :
    ∃ v, Supersolution g D v ∧ residual g v = reaction g k u - reaction g k v := by
  obtain ⟨v, hv, he⟩ := exists_solve_shiftedLaplacian hg hk (smooth_reaction hg k hu.smooth)
  have hv0 (x) : 0 < v x := by
    obtain ⟨y, h⟩ := comparison hg hk (u := fun _ => 0) smooth_const hv x
    have hz : shiftedLaplacian g k (fun _ => 0) y = 0 := by
      unfold shiftedLaplacian
      rw [laplacian_const, mul_zero, mul_zero, add_zero]
    rw [hz, he] at h
    exact sub_neg.mp (neg_of_mul_neg_right (h.trans_lt (sub_neg.mpr (reaction_pos hK hu y))) hk.le)
  have hvu (x) : v x ≤ u x := by
    obtain ⟨y, h⟩ := comparison hg hk hv hu.smooth x
    have hn := hu.residual_nonneg y
    rw [residual_eq_sub g k, ← he] at hn
    have hx := h.trans (sub_nonpos.mpr (sub_nonneg.mp hn))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hx hk)
  have hvD (x) := (hvu x).trans (hu.bound x)
  have e (x) : residual g v x = reaction g k u x - reaction g k v x := by
    rw [residual_eq_sub g k, he]
  refine ⟨v, ⟨hv, hv0, hvD, fun x => ?_⟩, funext e⟩
  rw [e]
  exact sub_nonneg.mpr ((reaction_strictMonoOn (hK x)).monotoneOn
    ⟨(hv0 x).le, hvD x⟩ ⟨(hu.pos x).le, hu.bound x⟩ (hvu x))

/-- Find a supersolution with arbitrarily small L¹ residual. -/
private lemma exists_small_residual (hg : g.SmoothMetric ⊤) (hD : 0 < D)
    (hb : ∀ x, |g.scalar x| ≤ D ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, Supersolution g D v ∧ Integrable (residual g v) g.volumeMeasure ∧
      (∫ x, residual g v x ∂g.volumeMeasure) ≤ ε := by
  let k := 4 * D ^ 2 + 1
  have hk : 0 < k := by unfold k; positivity
  have hK (x) : 3 * D ^ 2 < k - g.scalar x := by
    unfold k
    linarith only [(abs_le.mp (hb x)).2]

  -- Approximate the infimum of the reaction integral over supersolutions.
  let S := (fun u => ∫ x, reaction g k u x ∂g.volumeMeasure) '' {u | Supersolution g D u}
  have hS : S.Nonempty := by
    refine Set.Nonempty.image _ ⟨fun _ => D, ?_⟩
    change Supersolution _ _ _
    refine ⟨smooth_const, fun _ => hD, fun _ => le_rfl, fun x => ?_⟩
    unfold residual
    rw [laplacian_const]
    linear_combination mul_le_mul_of_nonneg_right (abs_le.mp (hb x)).1 hD.le
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact integral_nonneg fun x => (reaction_pos hK hu x).le
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS
    (show sInf S < sInf S + ε from lt_add_of_pos_right _ hε)
  change Supersolution _ _ _ at hu

  -- The reaction integral can decrease by only a small amount in one step.
  obtain ⟨v, hv, e⟩ := supersolution_step hg hk hK hu
  refine ⟨v, hv, ?_⟩
  have iu := integrable_of_smooth hg (smooth_reaction hg k hu.smooth)
  have iv := integrable_of_smooth hg (smooth_reaction hg k hv.smooth)
  rw [e, integral_sub' iu iv]
  have hle : sInf S ≤ ∫ x, reaction g k v x ∂g.volumeMeasure := csInf_le hB ⟨v, hv, rfl⟩
  exact ⟨iu.sub iv, sub_le_iff_le_add'.mpr (hlt.le.trans (add_le_add_left hle _))⟩

/-! ## Estimate Yamabe quotient -/

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] [Nonempty X] in
private lemma residual_eq_rescaled (hg : g.SmoothMetric ⊤) (hu : Supersolution g D u) (x : X) :
    residual g u x = ((scale g u).scalar x + 1) * u x ^ 3 := by
  rw [add_mul, one_mul, scale_scalar hg hu.smooth hu.pos]; rfl

omit [Boundaryless X] [Nonempty X] in
private lemma volume_bound (hg : g.SmoothMetric ⊤) (hu : Supersolution g D u) :
    negativeScalarEnergy (scale g u) ≤ ∫ _x, (1 : ℝ) ∂(scale g u).volumeMeasure := by
  have hh := smooth_scale hg hu.smooth hu.pos
  have := hh.isLocallyFiniteMeasure
  unfold negativeScalarEnergy
  refine integral_mono ?_ (integrable_of_smooth hh smooth_const) (fun x => ?_)
  · exact (((hh.smooth_scalar ⊤).continuous.neg.max continuous_const).pow _)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  · have hn := hu.residual_nonneg x
    rw [residual_eq_rescaled hg hu] at hn
    have hn' := nonneg_of_mul_nonneg_left hn (pow_pos (hu.pos x) _)
    exact pow_le_one₀ (le_max_right _ _) (max_le (neg_le_iff_add_nonneg'.mpr hn') zero_le_one)

omit [Boundaryless X] [Nonempty X] in
private lemma error_bound (hg : g.SmoothMetric ⊤) (hu : Supersolution g D u)
    (hE : Integrable (residual g u) g.volumeMeasure) :
    (∫ x, (scale g u).scalar x ∂(scale g u).volumeMeasure) +
      (∫ _x, (1 : ℝ) ∂(scale g u).volumeMeasure)
      ≤ D * ∫ x, residual g u x ∂g.volumeMeasure := by
  have hh := smooth_scale hg hu.smooth hu.pos
  have hs := hh.smooth_scalar ⊤
  rw [← integral_add (integrable_of_smooth hh hs) (integrable_of_smooth hh smooth_const),
    integral_scale hg hu.smooth hu.pos, ← integral_const_mul]
  refine integral_mono (integrable_of_smooth hg ((hu.smooth.pow 4).mul (hs.add smooth_const)))
    (hE.const_mul _) fun x => ?_
  calc
    _ = u x * residual g u x := by rw [residual_eq_rescaled hg hu]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hu.bound x) (hu.residual_nonneg x)

private lemma normalizedIntegral_bound {T V ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hv : c ^ 2 ≤ V) (he : T + V ≤ ε * c) :
    T / Real.sqrt V ≤ -c + ε := by
  have hv0 := (sq_nonneg c).trans hv
  have hs := Real.sqrt_le_sqrt hv
  rw [Real.sqrt_sq hc.le] at hs
  rw [div_le_iff₀ (hc.trans_le hs)]
  linear_combination he + mul_le_mul_of_nonneg_left hs hε.le +
    mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg V) + Real.sq_sqrt hv0

end Iteration

open Iteration Filter in
/-- If the L² norm of the negative part of scalar curvature is bounded below
by `c > 0` for every metric, then the Yamabe invariant is at most `-c`. -/
public theorem invariant_le_of_scalarGap [Nonempty X] {c : ℝ} (hc : 0 < c)
    (hgap : ∀ g : Riemannian X, g.SmoothMetric ⊤ → c ^ 2 ≤ negativeScalarEnergy g) :
    intrinsicInvariant X ≤ ((-c : ℝ) : EReal) := by
  refine iSup_le fun g => iSup_le fun hg => ?_
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hg.smooth_scalar ⊤).continuous.continuousOn
  let D := Real.sqrt (max B 1)
  have hB : 0 < max B 1 := by positivity
  have hD : 0 < D := Real.sqrt_pos.mpr hB
  have hb' (x) : |g.scalar x| ≤ D ^ 2 := by
    unfold D
    rw [Real.sq_sqrt hB.le, ← Real.norm_eq_abs]
    exact (hb x (Set.mem_univ x)).trans (le_max_left _ _)

  have ht : Continuous (fun ε : ℝ => ((-c + ε : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.add continuous_id)
  rw [← add_zero (-c)]
  refine ge_of_tendsto (ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨u, hu, hE, he⟩ := exists_small_residual hg hD hb' (show 0 < ε * c / D by positivity)
  refine (constant_le_quotient g hu.smooth hu.pos).trans (EReal.coe_le_coe ?_)
  rw [quotient_eq_normalizedScalarIntegral hg hu.smooth hu.pos]
  apply normalizedIntegral_bound hε hc
  · exact (hgap _ (smooth_scale hg hu.smooth hu.pos)).trans (volume_bound hg hu)
  · exact (error_bound hg hu hE).trans ((le_div_iff₀' hD).mp he)

end Yamabe.Conformal

end

end OAI
