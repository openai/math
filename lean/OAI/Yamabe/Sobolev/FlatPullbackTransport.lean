module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.Yamabe.Manifolds.TorusQuotient
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace OAI

section
/-!
# Pullback preparatory estimates

An elementary local L² change of variables bound, proved by averaging
along a transverse slice and changing variables there.

Specifically, at a submersion point choose a linear right inverse L of
the derivative. Then for nearby x, t ↦ f(x + Lt) on a fixed small ball D
about zero in the *target* is injective with derivative close to the
identity. The Jacobian theorem bounds the corresponding integral of
v(f(x + Lt)) over D for any nonnegative v. Fubini and translation
invariance turn that slice estimate into the required estimate on the
source neighborhood. See `slice`, `average`, and `PullTransport.transport`.
Although we only need fixed pullbacks we give a version uniform in
additional parameters, since the proof is essentially identical.
-/

open Yamabe.Manifolds
open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace Yamabe.Sobolev.PullTransport

noncomputable section

variable {ι κ : Type*}

local notation "T" => UnitAddTorus

variable [Fintype ι] [Fintype κ]

private theorem fundamental (v : T κ → ℝ≥0∞) (a : κ → ℝ) :
    (∫⁻ x, v x) =
    ∫⁻ x in {x : κ → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)}, v (torusQuotient x) := by
  rw [volume_pi]
  have h : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  simp only [h]
  exact UnitAddTorus.lintegral_preimage v a

local instance : IsProbabilityMeasure (volume : Measure (T κ)) := by
  constructor
  rw [volume_pi, Measure.pi_univ]
  simp [AddCircle.measure_univ]

/-- A same-dimensional parametrization close to the identity distorts
volume on the torus by at most a factor two. -/
private theorem slice
    {a : κ → ℝ} {D : Set (κ → ℝ)} (hm : MeasurableSet D) (hc : Convex ℝ D)
    (f : (κ → ℝ) → κ → ℝ)
    (A : (κ → ℝ) → (κ → ℝ) →L[ℝ] (κ → ℝ))
    (hd : ∀ t ∈ D, HasFDerivWithinAt f (A t) D t)
    (ha : ∀ t ∈ D, ‖A t - .id ℝ _‖ ≤ 1 / 2 ∧ 1 / 2 ≤ (A t).det)
    (hb : ∀ t ∈ D, ∀ i, f t i ∈ Ioc (a i) (a i + 1))
    (v : T κ → ℝ≥0∞) :
    ∫⁻ t in D, v (torusQuotient (f t)) ≤ 2 * ∫⁻ x, v x := by
  have hi : InjOn f D := by
    intro t ht u hu e
    have hdiff : ∀ y ∈ D, HasFDerivWithinAt (fun x => f x - x)
        (A y - .id ℝ _) D y :=
      fun y hy => (hd y hy).sub (hasFDerivWithinAt_id y D)
    have g := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hdiff (fun y hy => (ha y hy).1) hu ht
    change ‖f t - t - (f u - u)‖ ≤ _ at g
    rw [e, show f u - t - (f u - u) = -(t - u) by abel, norm_neg] at g
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (t - u)]))
  calc
    _ ≤ 2 * ∫⁻ y in f '' D, v (torusQuotient y) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hd hi,
        ← lintegral_const_mul' 2 _ (by norm_num)]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with t ht
      rw [← mul_assoc]
      apply le_mul_of_one_le_left'
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.one_le_ofReal]
      linarith [(ha t ht).2, le_abs_self (A t).det]
    _ ≤ _ := by
      rw [fundamental v a]
      gcongr
      exact image_subset_iff.mpr hb

private theorem average
    {D : Set (κ → ℝ)} (hD : volume D ≠ 0)
    (hfin : volume D ≠ ∞)
    {τ : (κ → ℝ) → T ι} (hτ : Continuous τ)
    {V : Set (T ι)} (hV : MeasurableSet V)
    {q : T ι → ℝ≥0∞} (hq : Measurable q)
    {c : ℝ≥0∞}
    (h : ∀ x, (∃ t ∈ D, x + τ t ∈ V) →
      ∫⁻ t in D, q (x + τ t) ≤ c)
    (hDm : MeasurableSet D) :
    ∫⁻ x in V, q x ≤ (volume D)⁻¹ * c := by
  let p := V.indicator q
  have hs : ∀ x, ∫⁻ t in D, p (x + τ t) ≤ c := by
    intro x
    by_cases hx : ∃ t ∈ D, x + τ t ∈ V
    · exact (lintegral_mono (fun t => indicator_le_self V q (x + τ t))).trans (h x hx)
    push Not at hx
    have e : ∫⁻ t in D, p (x + τ t) = ∫⁻ _ in D, 0 :=
      lintegral_congr_ae <| (ae_restrict_mem hDm).mono <|
        fun t ht => indicator_of_notMem (hx t ht) q
    simp [e]
  have hmeas : Measurable (Function.uncurry fun x t => p (x + τ t)) :=
    (hq.indicator hV).comp
      (measurable_fst.add (hτ.measurable.comp measurable_snd))
  have hav : volume D * (∫⁻ x in V, q x) ≤ c := by
    calc
      _ = ∫⁻ t in D, ∫⁻ x, p (x + τ t) := by
        simp_rw [lintegral_add_right_eq_self p]
        rw [setLIntegral_const, ← lintegral_indicator hV]
        exact mul_comm _ _
      _ = ∫⁻ x, ∫⁻ t in D, p (x + τ t) :=
        (lintegral_lintegral_swap hmeas.aemeasurable).symm
      _ ≤ ∫⁻ _ : T ι, c := lintegral_mono hs
      _ = _ := by simp
  exact le_trans (ENNReal.inv_mul_cancel_left hD hfin).symm.le
    (mul_le_mul' le_rfl hav)

variable {P : Type*} [TopologicalSpace P]

private theorem shift_fderiv
    (f : T ι → κ → ℝ)
    (A : T ι → (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hd : ∀ x, HasFDerivAt (fun z => f (x + torusQuotient z)) (A x) 0)
    (L : (κ → ℝ) →L[ℝ] (ι → ℝ)) (x : T ι) (t : κ → ℝ) :
    HasFDerivAt (fun u => f (x + torusQuotient (L u)))
      ((A (x + torusQuotient (L t))).comp L) t := by
  let g := fun u => L u - L t
  have hg : HasFDerivAt g L t := L.hasFDerivAt.sub_const _
  have et (u) : x + torusQuotient (L t) + torusQuotient (g u) = x + torusQuotient (L u) := by
    rw [add_assoc, ← torusQuotient_add]
    simp [g]
  simpa [Function.comp_def, et] using
    HasFDerivAt.comp t
      (show HasFDerivAt (fun z => f ((x + torusQuotient (L t)) + torusQuotient z)) (A _) (g t)
        from (show g t = 0 by simp [g]) ▸ hd _) hg

private theorem transport_lintegral
    (f : P → T ι → κ → ℝ)
    (A : P → T ι → (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hcf : Continuous (Function.uncurry f))
    (hca : Continuous (Function.uncurry A))
    (hd : ∀ p x, HasFDerivAt (fun z => f p (x + torusQuotient z)) (A p x) 0)
    (p₀ : P) (x₀ : T ι)
    (hs : Function.Surjective (A p₀ x₀)) :
    ∃ U ∈ 𝓝 p₀, ∃ V ∈ 𝓝 x₀, ∃ C : ℝ≥0∞,
      IsOpen V ∧ C ≠ ∞ ∧
      ∀ p ∈ U, ∀ v : T κ → ℝ≥0∞, Measurable v →
        ∫⁻ x in V, v (torusQuotient (f p x)) ≤ C * ∫⁻ y, v y := by
  obtain ⟨L, hL⟩ := (A p₀ x₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let τ := fun (t : κ → ℝ) => torusQuotient (L t)
  have hτ : Continuous τ := continuous_torusQuotient.comp L.continuous
  let B := fun p x => (A p x).comp L
  have cb : Continuous (Function.uncurry B) := hca.clm_comp continuous_const
  let I := ContinuousLinearMap.id ℝ (κ → ℝ)
  have b₀ : B p₀ x₀ = I := hL
  let a := fun i => f p₀ x₀ i - 1 / 2
  have near : {z : P × T ι |
      ‖B z.1 z.2 - I‖ ≤ 1 / 2 ∧ 1 / 2 ≤ (B z.1 z.2).det ∧
      ∀ i, f z.1 z.2 i ∈ Ioc (a i) (a i + 1)} ∈ 𝓝 (p₀, x₀) := by
    refine Filter.inter_mem ?_ (Filter.inter_mem ?_ ?_)
    · exact ((cb.sub continuous_const).norm.continuousAt).eventually
        (ge_mem_nhds (by change ‖B p₀ x₀ - I‖ < _; rw [b₀]; norm_num))
    · exact (ContinuousLinearMap.continuous_det.comp cb).continuousAt.eventually
        (le_mem_nhds (by change _ < (B p₀ x₀).det; rw [b₀]; norm_num [I, ContinuousLinearMap.det]))
    · show ∀ᶠ z in 𝓝 (p₀, x₀), _
      refine eventually_all.mpr fun i =>
        ((continuous_apply i).comp hcf).continuousAt.eventually
         (Ioc_mem_nhds ?_ ?_)
      all_goals simp only [a, Function.comp_apply, Function.uncurry_apply_pair]; linarith
  rw [nhds_prod_eq, mem_prod_iff] at near
  obtain ⟨U, hu, W, hw, huv⟩ := near
  -- Pick V,D such that x+τ t₀ in V implies x+τ t in W.
  have shift : {z : T ι × (κ → ℝ) × (κ → ℝ) |
      z.1 - τ z.2.1 + τ z.2.2 ∈ W} ∈ 𝓝 (x₀, 0, 0) :=
    ((continuous_fst.sub (hτ.comp continuous_snd.fst)).add
      (hτ.comp continuous_snd.snd)).continuousAt <| by simpa using hw
  rw [nhds_prod_eq, mem_prod_iff] at shift
  obtain ⟨V', hv', R, hr, hsv⟩ := shift
  rw [nhds_prod_eq, mem_prod_iff] at hr
  obtain ⟨R₁, hr₁, R₂, hr₂, hr⟩ := hr
  let V := interior V'
  have hv : IsOpen V := isOpen_interior
  obtain ⟨r, hr0, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hr₁ hr₂)
  let D := Metric.ball (0 : κ → ℝ) r
  have pos : volume D ≠ 0 := (Metric.measure_ball_pos volume _ hr0).ne'
  refine ⟨U, hu, V, interior_mem_nhds.mpr hv', (volume D)⁻¹ * 2, hv, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr pos) (by norm_num)
  intro p hp v hvm
  rw [mul_assoc]
  refine average pos measure_ball_lt_top.ne hτ hv.measurableSet ?_ ?_ measurableSet_ball
  · exact hvm.comp (continuous_torusQuotient.comp (hcf.comp (continuous_const.prodMk continuous_id'))).measurable
  intro x hx
  have hall (t) (ht : t ∈ D) : (p, x + τ t) ∈ U ×ˢ W := by
    obtain ⟨t₀, ht₀, hV⟩ := hx
    refine ⟨hp, ?_⟩
    simpa using hsv (a := (x + τ t₀, t₀, t))
      ⟨interior_subset hV, hr ⟨(hsub ht₀).1, (hsub ht).2⟩⟩
  exact slice measurableSet_ball (convex_ball ..)
    (fun t => f p (x + τ t)) (fun t => B p (x + τ t))
    (fun t _ => (shift_fderiv (f p) (A p) (hd p) L x t).hasFDerivWithinAt)
    (fun t ht => ⟨(huv (hall t ht)).1, (huv (hall t ht)).2.1⟩)
    (fun t ht => (huv (hall t ht)).2.2)
    v

/-- Near a regular point of a continuous family of submersions, pullback
is locally bounded on L². More generally any continuous nonnegative
integrand obeys the corresponding integral bound. -/
public theorem transport
    (f : P → T ι → κ → ℝ)
    (A : P → T ι → (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hcf : Continuous (Function.uncurry f))
    (hca : Continuous (Function.uncurry A))
    (hd : ∀ p x, HasFDerivAt (fun z => f p (x + torusQuotient z)) (A p x) 0)
    (p₀ : P) (x₀ : T ι)
    (hs : Function.Surjective (A p₀ x₀)) :
    ∃ U ∈ 𝓝 p₀, ∃ V ∈ 𝓝 x₀, IsOpen U ∧ IsOpen V ∧
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ U, ∀ v : T κ → ℝ, Continuous v → (∀ y, 0 ≤ v y) →
        ∫ x in V, v (torusQuotient (f p x)) ≤ C * ∫ y, v y := by
  obtain ⟨U, hu, V, hv, C, Vop, Cfin, h⟩ :=
    transport_lintegral f A hcf hca hd p₀ x₀ hs
  refine ⟨interior U, interior_mem_nhds.mpr hu, V, hv, isOpen_interior, Vop,
    C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro p hp v cv nv
  have h' := h p (interior_subset hp) (fun y => ENNReal.ofReal (v y))
    cv.measurable.ennreal_ofReal
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (integral_nonneg nv))).mp
  have cvf : Continuous (fun x => v (torusQuotient (f p x))) :=
    cv.comp (continuous_torusQuotient.comp (hcf.comp (continuous_const.prodMk continuous_id')))
  change ENNReal.ofReal (∫ x in V, v (torusQuotient (f p x))) ≤ _
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal Cfin,
    ofReal_integral_eq_lintegral_ofReal (cv.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall nv),
    ofReal_integral_eq_lintegral_ofReal (cvf.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall fun x => nv _)]
  exact h'

end
end Yamabe.Sobolev.PullTransport

end

section
/-! Continuity of pullback in L² given a measure distortion bound. -/

open Set MeasureTheory

namespace Yamabe.Sobolev

variable {X Y E F G : Type*}
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- An abstract L² pullback extension lemma.
The Banach representation of continuous functions on X has norm dominated
by L²; the representation on Y is dense and dominates L². Given a local
measure distortion bound, obtain a continuous linear map realizing pullback
times cutoff on those representatives. -/
public theorem exists_pull_l2
    (f : X → Y) (hc : Continuous f)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    (q : C(Y, E) →L[ℝ] F) (r : C(X, E) →L[ℝ] G)
    (hq : DenseRange q)
    (hν : ∃ D : ℝ, 0 ≤ D ∧ ∀ a : C(Y, E), ∫ y, ‖a y‖ ^ 2 ∂ν ≤ D * ‖q a‖ ^ 2)
    (hμ : ∃ D : ℝ, 0 ≤ D ∧ ∀ a, ‖r a‖ ^ 2 ≤ D * ∫ x, ‖a x‖ ^ 2 ∂μ)
    {V : Set X} (hV : MeasurableSet V)
    (h : ∃ D : ℝ, 0 ≤ D ∧ ∀ v : Y → ℝ, Continuous v → (∀ y, 0 ≤ v y) →
      ∫ x in V, v (f x) ∂μ ≤ D * ∫ y, v y ∂ν)
    (χ : X → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ V) :
    ∃ g : F →L[ℝ] G,
      ∀ (a : C(Y, E)), ∃ b : C(X, E),
        (∀ x, b x = χ x • a (f x)) ∧ g (q a) = r b := by
  let L : C(Y, E) →ₗ[ℝ] C(X, E) :=
    { toFun := fun a => ⟨_, hχ.smul (a.continuous.comp hc)⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => smul_add _ _ _
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => smul_comm _ _ _ }
  obtain ⟨A, ha, hA⟩ := hν
  obtain ⟨B, hb, hB⟩ := hμ
  obtain ⟨D, hd, hD⟩ := h
  let R := ‖(⟨χ, hχ⟩ : C(X, ℝ))‖
  let M := B * (R ^ 2 * (D * A))
  have hm : 0 ≤ M := by unfold M; positivity
  have hbnd (a) : ‖r (L a)‖ ≤ √M * ‖q a‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hm]
    let v := fun y => ‖a y‖ ^ 2
    have cv : Continuous v := a.continuous.norm.pow _
    have hsnd : Continuous (fun x => R ^ 2 * v (f x)) :=
      continuous_const.mul (cv.comp hc)
    refine (hB _).trans ?_
    unfold M
    simp only [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc
      _ ≤ ∫ x, V.indicator (fun x => R ^ 2 * v (f x)) x ∂μ := by
        apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
          ((hsnd.integrable_of_hasCompactSupport (.of_compactSpace _)).indicator hV)
        refine .of_forall fun x => ?_
        change ‖χ x • a (f x)‖ ^ 2 ≤ _
        by_cases hx : x ∈ V
        · rw [norm_smul, mul_pow, indicator_of_mem hx]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
            ((⟨χ, hχ⟩ : C(X, ℝ)).norm_coe_le_norm x) _) (sq_nonneg _)
        · have hz : χ x = 0 := by_contra fun h => hx (hs (subset_tsupport χ h))
          simp [hz, hx]
      _ ≤ _ := by
        rw [integral_indicator hV, integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          ((hD v cv (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left (hA _) hd))
          (sq_nonneg _)
  exact ⟨(r.toLinearMap.comp L).extendOfNorm q.toLinearMap,
    fun a => ⟨L a, fun _ => rfl, LinearMap.extendOfNorm_eq (e := q.toLinearMap) hq ⟨_, hbnd⟩ a⟩⟩

end Yamabe.Sobolev

end

section
/-! Smooth cutoffs on tori. -/

open Filter Set Topology Yamabe.Manifolds
open scoped ContDiff

namespace Yamabe.Sobolev

variable {ι : Type*} [Fintype ι]

local notation "T" => UnitAddTorus

private theorem smooth_tlog {z : ι → ℝ} {x : T ι}
    (h : ‖torusQuotient z - x‖ < 1 / 2) :
    ContDiffAt ℝ ∞ (fun z' => torusLog (torusQuotient z' - x)) z := by
  let l := fun z' => torusLog (torusQuotient z - x) + (z' - z)
  have lc : ContDiff ℝ ∞ l := contDiff_const.add (contDiff_id.sub contDiff_const)
  refine lc.contDiffAt.congr_of_eventuallyEq ?_
  have : ∀ᶠ z' in 𝓝 z, ‖l z'‖ < 1 / 2 :=
    lc.continuous.norm.continuousAt.eventually (gt_mem_nhds (by simpa [l] using h))
  filter_upwards [this] with z' hz'
  have e : torusQuotient z' - x = torusQuotient (l z') := by
    rw [show l z' = _ from rfl, torusQuotient_add, torusQuotient_torusLog, torusQuotient_sub]
    abel
  rw [e, torusLog_torusQuotient hz']

/-- A smooth cutoff on a torus supported in an arbitrary neighborhood. -/
public theorem exists_localCut
    {x : T ι} {s : Set (T ι)} (hs : s ∈ 𝓝 x) :
    ∃ φ : T ι → ℝ, (∀ᶠ y in 𝓝 x, φ y = 1) ∧
      tsupport φ ⊆ s ∧ ContDiff ℝ ∞ (φ ∘ torusQuotient) := by
  obtain ⟨δ, hd, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let r := min δ (1 / 4)
  have hr : 0 < r := lt_min hd (by norm_num)
  let ψ : ContDiffBump (0 : ι → ℝ) := ⟨r / 2, r, by linarith, by linarith⟩
  let φ := fun y => ψ (torusLog (y - x))
  have hz (y) (hy : r ≤ ‖y - x‖) : φ y = 0 :=
    ψ.zero_of_le_dist <| by simpa using hy
  refine ⟨φ, ?_, ?_, contDiff_iff_contDiffAt.mpr fun z => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x ψ.rIn_pos] with y hy
    exact ψ.one_of_mem_closedBall <| by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  · refine subset_trans (closure_minimal ?_ Metric.isClosed_closedBall) hsub
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_not_gt (fun h => hy (hz y (le_trans (min_le_left ..) h.le)))
  · by_cases h : ‖torusQuotient z - x‖ < 1 / 2
    · exact ψ.contDiff.contDiffAt.comp z (smooth_tlog h)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : r < ‖torusQuotient z - x‖ :=
        lt_of_lt_of_le (lt_of_le_of_lt (min_le_right ..) (by norm_num)) (not_lt.mp h)
      filter_upwards [(continuous_torusQuotient.sub continuous_const).norm.continuousAt.eventually
        (le_mem_nhds this)] with z' hz'
      exact hz _ hz'

/-- A finite-order germ has a periodic extension of the same order. -/
public theorem exists_extend_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → E} {m : ℕ} {z : ι → ℝ} (hc : ContDiffAt ℝ m f z) :
    ∃ F : T ι → E, ContDiff ℝ m (F ∘ torusQuotient) ∧ F ∘ torusQuotient =ᶠ[𝓝 z] f := by
  let l := fun x => z + torusLog (x - torusQuotient z)
  have lt : Tendsto l (𝓝 (torusQuotient z)) (𝓝 z) := by
    have : ContinuousAt l (torusQuotient z) :=
      continuousAt_const.add ((continuousAt_torusLog (by norm_num)).comp
        (continuousAt_id.sub continuousAt_const))
    simpa [ContinuousAt, l] using this
  let s := {x | ‖x - torusQuotient z‖ < 1 / 2 ∧ ContDiffAt ℝ m f (l x)}
  have sn : s ∈ 𝓝 (torusQuotient z) :=
    (Filter.Eventually.and
      ((continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds (by norm_num)))
      (lt.eventually (hc.eventually (by simp))))
  obtain ⟨χ, e, h, sχ⟩ := exists_localCut sn
  refine ⟨fun x => χ x • f (l x), contDiff_iff_contDiffAt.mpr (fun y => ?_), ?_⟩
  · by_cases hy : torusQuotient y ∈ tsupport χ
    · exact ((sχ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).smul ((h hy).2.comp y
        (contDiffAt_const.add ((smooth_tlog (h hy).1).of_le (WithTop.coe_le_coe.mpr le_top))))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_torusQuotient.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hy)] with y' hy'
      simp [hy']
  · filter_upwards [continuous_torusQuotient.continuousAt.eventually e,
      Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with y hy hy'
    rw [Metric.mem_ball, dist_eq_norm] at hy'
    simp [hy, l, ← torusQuotient_sub, torusLog_torusQuotient hy']

end Yamabe.Sobolev
end

end OAI
