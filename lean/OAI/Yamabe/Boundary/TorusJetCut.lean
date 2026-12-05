module

public import OAI.Yamabe.Sobolev.Eval
import OAI.Yamabe.Sobolev.HartleyPartialDerivatives
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace OAI

/-!
# A step cutoff for splicing

Take a cutoff `q` on the normal circle, equal to 1 just to the left of 0
(and at 0), equal to 0 just to the right. Its distributional derivative
is a smooth function minus a unit delta at 0. We work with smooth
approximants to justify this statement on fields vanishing on the seam,
where the delta drops out.
-/

noncomputable section
open Set Filter MeasureTheory Yamabe.Sobolev Yamabe.Manifolds
open scoped Topology Real ContDiff

namespace Yamabe.Boundary.TorusJet.Cut

local notation "I4" => Fin 4
local notation "T4" => UnitAddTorus (Fin 4)
local notation "K4" => Fin 4 → ℤ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def CompactSmall (f : ℝ → ℝ) : Prop := ∀ t, 3/8 < |t| → f t = 0

section
variable {f : ℝ → ℝ}

private lemma continuous_clog (h : CompactSmall f) (hf : Continuous f) :
    Continuous (fun x => f (circleLog x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ‖x‖ < 1/2
  · exact hf.continuousAt.comp (continuousAt_circleLog hx)
  · refine continuousAt_const (y := (0:ℝ)) |>.congr ?_
    have hx' : 3/8 < ‖x‖ := by linarith
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx')] with z hz
    exact (h _ (by rwa [abs_circleLog])).symm

private lemma local_clog (h : CompactSmall f) (x : UnitAddCircle) :
    ∀ᶠ r in 𝓝 (0 : ℝ), f (circleLog (x + (r : ℝ))) = f (circleLog x + r) := by
  by_cases hx : ‖x‖ < 1/2
  · have e : |circleLog x + 0| < 1/2 := by simpa using hx
    filter_upwards [((continuousAt_const.add continuousAt_id).abs.eventually
      (gt_mem_nhds e))] with r hr
    rw [← circleLog_coe (x := circleLog x + r) hr, AddCircle.coe_add, coe_circleLog]
  have hx' : 3/8 < ‖x + ((0:ℝ) : UnitAddCircle)‖ := by
    rw [AddCircle.coe_zero, add_zero]
    linarith
  have e : 3/8 < |circleLog x + 0| := by simpa using hx'
  have hc : Continuous (fun r : ℝ => ‖x + r‖) :=
    (continuous_const.add (AddCircle.continuous_mk' _)).norm
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx'),
    (continuousAt_const.add continuousAt_id).abs.eventually (lt_mem_nhds e)] with r h₁ h₂
  rw [h (circleLog x + r) h₂]
  exact h _ (by simpa using h₁)

private lemma contDiff_clog (h : CompactSmall f) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t : ℝ => f (circleLog t)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hg : ContDiff ℝ ∞ (fun y : ℝ => f (circleLog x + (y - x))) :=
    hf.comp (contDiff_const.add (contDiff_id.sub contDiff_const))
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  have he : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub_const x)
  filter_upwards [he.eventually (local_clog h x)] with y hy
  rwa [← AddCircle.coe_add, add_sub_cancel] at hy

end

local notation "θ" => Real.smoothTransition

private def a (n : ℕ) := (n:ℝ) + 4

private lemma a_ge (n : ℕ) : 4 ≤ a n := le_add_of_nonneg_left (by positivity)

private def front (t : ℝ) := θ (8*t+3)
private def endcap (n : ℕ) (t : ℝ) := θ (a n * t)

private lemma theta_smooth : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff

private lemma front_smooth : ContDiff ℝ ∞ front :=
  theta_smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma end_smooth (n : ℕ) : ContDiff ℝ ∞ (endcap n) :=
  theta_smooth.comp (contDiff_const.mul contDiff_id)

private lemma slope_smooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa)

private def qRaw (n : ℕ) (t : ℝ) := front t - endcap n t

open Real.smoothTransition

private lemma small_qRaw (n : ℕ) : CompactSmall (qRaw n) := by
  intro t ht
  have ha := a_ge n
  unfold qRaw front endcap
  rcases lt_abs.mp ht with h|h
  · rw [one_of_one_le (by linarith), one_of_one_le (by nlinarith), sub_self]
  · rw [zero_of_nonpos (by linarith), zero_of_nonpos (by nlinarith), sub_self]

private lemma small_front : CompactSmall (deriv front) := by
  intro t ht
  rcases lt_abs.mp ht with h|h
  · have e : front =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds h] with x hx
      exact one_of_one_le (by linarith)
    rw [e.deriv_eq, deriv_const]
  · have e : front =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (show t < -(3/8) by linarith)] with x hx
      exact zero_of_nonpos (by linarith)
    rw [e.deriv_eq, deriv_const]

private lemma theta_der_zero {z : ℝ} (h : z ∉ Icc (0 : ℝ) 1) : deriv θ z = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h|h
  · have e : θ =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds h] with x hx
      exact zero_of_nonpos hx.le
    rw [e.deriv_eq, deriv_const]
  · have e : θ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [eventually_gt_nhds h] with x hx
      exact one_of_one_le hx.le
    rw [e.deriv_eq, deriv_const]

private lemma der_end (n : ℕ) (t : ℝ) :
    deriv (endcap n) t = deriv θ (a n * t) * a n := by
  have h : HasDerivAt (fun s : ℝ => a n * s) (a n) t := by
    simpa using (hasDerivAt_id' t).const_mul (a n)
  exact (((theta_smooth.differentiable (by simp)) _).hasDerivAt.comp t h).deriv

private lemma small_end (n : ℕ) : CompactSmall (deriv (endcap n)) := by
  intro t ht
  have ha := a_ge n
  rw [der_end, theta_der_zero, zero_mul]
  rintro ⟨h₁,h₂⟩
  rcases lt_abs.mp ht with h|h <;> nlinarith

private lemma end_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, |deriv (endcap n) t| * |t| ≤ C := by
  have hc : Continuous (fun z => deriv θ z * z) :=
    (slope_smooth theta_smooth).continuous.mul continuous_id
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right .., fun n t => ?_⟩
  rw [← abs_mul, der_end, mul_assoc]
  by_cases hz : a n * t ∈ Icc (0 : ℝ) 1
  · exact (h _ hz).trans (le_max_left ..)
  · rw [theta_der_zero hz, zero_mul, abs_zero]
    exact le_max_right ..

private lemma large (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, 1 < a n * r :=
  by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/r))]
      with n hn
    exact (div_lt_iff₀ hr).mp (hn.trans_le (by unfold a; linarith))

private def qN (n : ℕ) (x : T4) := qRaw n (circleLog (x 0))

/-- The step multiplier. -/
public def q (x : T4) :=
  front (circleLog (x 0)) - if 0 < circleLog (x 0) then 1 else 0

/-- Smooth part of ∂ᵢ q. -/
public def slope (i : I4) (x : T4) :=
  if i = 0 then deriv front (circleLog (x 0)) else 0

private def spike (i : I4) (n : ℕ) (x : T4) :=
  if i = 0 then deriv (endcap n) (circleLog (x 0)) else 0

private lemma qN_bound (n : ℕ) (x : T4) : |qN n x| ≤ 1 := by
  unfold qN qRaw front endcap
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ (nonneg _) |>.trans (le_one _),
    sub_le_self _ (nonneg _) |>.trans (le_one _)⟩

private lemma qN_stops (n : ℕ) (x : T4)
    (hx : x 0 = 0 ∨ 1 < a n * ‖x 0‖) : qN n x = q x := by
  unfold qN qRaw q endcap
  split
  next h =>
    have h₁ : 1 < a n * circleLog (x 0) := by
      rcases hx with hx|hx
      · simp [hx] at h
      · rwa [← abs_of_pos h, abs_circleLog]
    rw [one_of_one_le h₁.le]
  next h =>
    rw [zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      ((by norm_num : (0:ℝ) ≤ 4).trans (a_ge n)) (le_of_not_gt h))]

private lemma qN_eventually (x : T4) : ∀ᶠ n in atTop, qN n x = q x := by
  by_cases hx : x 0 = 0
  · exact .of_forall fun n => qN_stops n x (.inl hx)
  filter_upwards [large _ (norm_pos_iff.mpr hx)] with n hn
  exact qN_stops n x (.inr hn)

private lemma q_bound (x : T4) : |q x| ≤ 1 := by
  obtain ⟨n,hn⟩ := (qN_eventually x).exists
  rw [← hn]
  exact qN_bound ..

private lemma continuous_qN (n : ℕ) : Continuous (qN n) :=
  (continuous_clog (small_qRaw n) (front_smooth.sub (end_smooth n)).continuous).comp
    (continuous_apply 0)

private lemma continuousAt_q {x : T4} (hx : x 0 ≠ 0) : ContinuousAt q x := by
  obtain ⟨n,hn⟩ := (large _ (norm_pos_iff.mpr hx)).exists
  refine (continuous_qN n).continuousAt.congr ?_
  have hc : Continuous (fun y : T4 => a n * ‖y 0‖) :=
    continuous_const.mul (continuous_apply 0).norm
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hn)] with y hy
  exact qN_stops n y (.inr hy)

omit [FiniteDimensional ℝ E] in
/-- Multiplying by the step still gives a continuous field if trace value is zero. -/
public lemma continuous_cut {f : T4 → E} (hf : Continuous f)
    (h0 : ∀ x, x 0 = 0 → f x = 0) : Continuous (fun x => q x • f x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x 0 = 0
  · rw [ContinuousAt]
    rw [h0 x hx, smul_zero]
    refine squeeze_zero_norm (a := fun y => ‖f y‖) (fun y => ?_) ?_
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (q_bound y)
    · simpa [h0 x hx] using (hf.norm.tendsto x)
  · exact (continuousAt_q hx).smul hf.continuousAt

public lemma q_near {t : ℝ} (ht : |t| < 1/4) {x : T4} (hx : x 0 = t) :
    q x = if t ≤ 0 then 1 else 0 := by
  rw [q, hx, circleLog_coe (by linarith), front, one_of_one_le (by linarith [abs_lt.mp ht])]
  rcases le_or_gt t 0 with h|h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

public lemma continuous_slope (i : I4) : Continuous (slope i) := by
  unfold slope
  split
  · exact (continuous_clog small_front (slope_smooth front_smooth).continuous).comp
      (continuous_apply 0)
  · exact continuous_const

public lemma contDiff_slope (i : I4) : ContDiff ℝ ∞ (slope i ∘ torusQuotient) := by
  simp only [Function.comp_def, slope, torusQuotient_apply]
  split
  · exact (contDiff_clog small_front (slope_smooth front_smooth)).comp
      (contDiff_apply ℝ ℝ 0)
  · exact contDiff_const

private lemma continuous_spike (i : I4) (n : ℕ) : Continuous (spike i n) := by
  unfold spike
  split
  · exact (continuous_clog (small_end n) (slope_smooth (end_smooth n)).continuous).comp
      (continuous_apply 0)
  · exact continuous_const

private lemma der_qN (i : I4) (n : ℕ) (x : T4) :
    HasDerivAt (fun r : ℝ => qN n (x + torusQuotient (Pi.single i r)))
      (slope i x - spike i n x) 0 := by
  simp only [qN, Pi.add_apply, torusQuotient_apply, Pi.single_apply, slope, spike]
  by_cases h : i = 0
  · simp only [h, ite_true]
    have hd := ((front_smooth.differentiable (by simp)) (circleLog (x 0))).hasDerivAt.sub
      (((end_smooth n).differentiable (by simp)) _).hasDerivAt
    refine HasDerivAt.congr_of_eventuallyEq ?_ (local_clog (small_qRaw n) (x 0))
    exact HasDerivAt.comp_const_add _ _ (by rw [add_zero]; exact hd)
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), sub_self]
    exact hasDerivAt_const _ _

/-! ## Dominated convergence -/

private lemma tends_hartleyCoefficient {f : T4 → E} {g : ℕ → T4 → E}
    (hc : ∀ n, Continuous (g n)) (C : ℝ) (hb : ∀ n x, ‖g n x‖ ≤ C)
    (h : ∀ x, ∀ᶠ n in atTop, g n x = f x) (k : K4) :
    Tendsto (fun n => hartleyCoefficient (g n) k) atTop (𝓝 (hartleyCoefficient f k)) := by
  unfold hartleyCoefficient
  refine tendsto_integral_of_dominated_convergence (fun _ => 2*C)
    (fun n => ((continuous_cas k).smul (hc n)).aestronglyMeasurable)
    (integrable_torus continuous_const) (fun n => .of_forall fun x => ?_)
    (.of_forall fun x => ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (abs_cas_le ..) (hb n x) (norm_nonneg _) (by norm_num)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h x] with n hn
    rw [hn]

private def prodN (n : ℕ) (f : T4 → E) := fun x => qN n x • f x

omit [FiniteDimensional ℝ E] in
private lemma continuous_prodN (n : ℕ) {f : T4 → E} (hf : Continuous f) :
    Continuous (prodN n f) := (continuous_qN n).smul hf

omit [FiniteDimensional ℝ E] in
private lemma prodN_le (n : ℕ) (f : T4 → E) (x : T4) : ‖prodN n f x‖ ≤ ‖f x‖ := by
  rw [prodN, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (qN_bound ..)

private lemma tends_prodN {f : T4 → E} (hf : Continuous f) (k : K4) :
    Tendsto (fun n => hartleyCoefficient (prodN n f) k) atTop (𝓝 (hartleyCoefficient (fun x => q x • f x) k)) := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine tends_hartleyCoefficient (fun n => continuous_prodN n hf) C
    (fun n x => (prodN_le ..).trans (h x (mem_univ _))) (fun x => ?_) k
  filter_upwards [qN_eventually x] with n hn
  rw [prodN, hn]

private lemma spike_eventually (i : I4) (x : T4) (hx : x 0 ≠ 0) :
    ∀ᶠ n in atTop, spike i n x = 0 := by
  filter_upwards [large _ (norm_pos_iff.mpr hx)] with n hn
  rw [spike]
  split
  · rw [der_end, theta_der_zero, zero_mul]
    rintro ⟨h₁,h₂⟩
    rw [← abs_circleLog, ← abs_of_pos ((by norm_num : (0:ℝ) < 4).trans_le (a_ge n)),
      ← abs_mul, abs_of_nonneg h₁] at hn
    exact not_lt_of_ge h₂ hn
  · rfl

private lemma tends_spike {f : T4 → E} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖f x‖ ≤ B * ‖x 0‖) (i : I4) (k : K4) :
    Tendsto (fun n => hartleyCoefficient (fun x => spike i n x • f x) k) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := end_bound
  rw [← show hartleyCoefficient (0 : T4 → E) k = 0 by simp]
  refine tends_hartleyCoefficient (g := fun n x => spike i n x • f x)
    (fun n => (continuous_spike i n).smul hf)
    (B*C) (fun n x => ?_) (fun x => ?_) k
  · rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [spike]
    split
    · rw [← abs_circleLog]
      exact h _ _
    · simpa
  · by_cases hx : x 0 = 0
    · have hz : f x = 0 := by simpa [hx] using hb x
      simp [hz]
    · filter_upwards [spike_eventually i x hx] with n hn
      simp [hn]

/-! ## Bounded multiplication on level zero -/

private def rough (f : C(T4,E)) := hartleyCoefficient (fun x => q x • f x)

private lemma rough_add (f g : C(T4,E)) : rough (f+g) = rough f + rough g := by
  funext k
  refine tendsto_nhds_unique (tends_prodN (f+g).continuous k) ?_
  refine ((tends_prodN f.continuous k).add (tends_prodN g.continuous k)).congr' ?_
  refine .of_forall fun n => ?_
  have e : prodN n (f+g) = prodN n f + prodN n g :=
    funext fun _ => smul_add ..
  change _ = hartleyCoefficient (prodN n (f+g)) k
  rw [e, hartleyCoefficient_add (continuous_prodN n f.continuous) (continuous_prodN n g.continuous)]
  rfl

omit [FiniteDimensional ℝ E] in
private lemma rough_smul (r : ℝ) (f : C(T4,E)) : rough (r • f) = r • rough f := by
  unfold rough
  rw [← hartleyCoefficient_smul]
  exact congrArg hartleyCoefficient (funext fun _ => smul_comm _ r _)

private lemma rough_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(T4,E)) (s : Finset K4),
      ∑ k ∈ s, (frequencyWeight 0 k * ‖rough f k‖)^2 ≤ (C * ‖modeOfL f‖)^2 := by
  obtain ⟨C,hC,h⟩ := parseval_comparison_modes I4 E
  refine ⟨C,hC,fun f s => ?_⟩
  have ht (k : K4) : Tendsto (fun n => (frequencyWeight 0 k * ‖hartleyCoefficient (prodN n f) k‖)^2)
      atTop (𝓝 ((frequencyWeight 0 k * ‖rough f k‖)^2)) :=
    ((tends_prodN f.continuous k).norm.const_mul _).pow 2
  refine le_of_tendsto' (tendsto_finsetSum s (fun k _ => ht k)) (fun n => ?_)
  let g : C(T4,E) := ⟨_, continuous_prodN n f.continuous⟩
  calc
    _ ≤ ‖modeOfL g‖^2 := by
      rw [Modes.norm_sq, coef_modeOfL]
      exact Summable.sum_le_tsum s (fun _ _ => sq_nonneg _) (weightedSquareSummable_zero_hartleyCoefficient g.continuous)
    _ ≤ C * ∫ x, ‖g x‖^2 := (h g.continuous (coef_modeOfL _)).1
    _ ≤ C * ∫ x, ‖f x‖^2 := mul_le_mul_of_nonneg_left
      (integral_mono (integrable_torus (by fun_prop)) (integrable_torus (by fun_prop))
        (fun x => pow_le_pow_left₀ (norm_nonneg _) (prodN_le ..) _)) hC
    _ ≤ C * (C * ‖modeOfL f‖^2) := mul_le_mul_of_nonneg_left
      (h f.continuous (coef_modeOfL _)).2 hC
    _ = _ := by ring

public lemma exists_base (hd : DenseRange (modeOfL (ι := I4) (E := E))) :
    ∃ L : Modes I4 E 0 →L[ℝ] Modes I4 E 0,
      ∀ f : C(T4,E), (L (modeOfL f)).coef = hartleyCoefficient (fun x => q x • f x) := by
  obtain ⟨C,hC,h⟩ := rough_bound (E := E)
  let b : C(T4,E) →ₗ[ℝ] Modes I4 E 0 := {
    toFun f := ⟨rough f, summable_of_sum_le (fun _ => sq_nonneg _) (h f)⟩
    map_add' f g := by apply Modes.coef_injective; rw [Modes.coef_add]; exact rough_add _ _
    map_smul' r f := by
      apply Modes.coef_injective
      rw [Modes.coef_smul]
      exact rough_smul _ _ }
  let e : C(T4,E) →ₗ[ℝ] Modes I4 E 0 := modeOfL.toLinearMap
  have hb (f) : ‖b f‖ ≤ C * ‖e f‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Modes.norm_sq]
    exact le_of_tendsto' (Summable.hasSum (b f).mem) (h f)
  refine ⟨b.extendOfNorm e, fun f => ?_⟩
  change (b.extendOfNorm e (e f)).coef = _
  rw [LinearMap.extendOfNorm_eq hd ⟨_, hb⟩]
  rfl

/-! ## Differentiating the splice -/

public lemma commutator {f g : T4 → E} (hf : Continuous f) (hg : Continuous g)
    (i : I4)
    (hd : ∀ x, HasDerivAt (fun r : ℝ => f (x + torusQuotient (Pi.single i r))) (g x) 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B * ‖x 0‖) (k : K4) :
    hartleyCoefficient (fun x => q x • g x) k + hartleyCoefficient (fun x => slope i x • f x) k =
      -(2 * π * (k i : ℝ)) • hartleyCoefficient (fun x => q x • f x) (-k) := by
  let b x := slope i x • f x
  let c n x := spike i n x • f x
  have hbc : Continuous b := (continuous_slope i).smul hf
  have hcc n : Continuous (c n) := (continuous_spike i n).smul hf
  have hlim := (tends_prodN hg k).add_const (hartleyCoefficient b k) |>.sub (tends_spike hf hB hb i k)
  rw [sub_zero] at hlim
  refine tendsto_nhds_unique hlim ?_
  refine ((tends_prodN hf (-k)).const_smul _).congr fun n => ?_
  have hgc := continuous_prodN n hg
  rw [← hartleyCoefficient_partial i (continuous_prodN n hf) ((hgc.add hbc).sub (hcc n)),
      hartleyCoefficient_sub (hgc.add hbc) (hcc n), hartleyCoefficient_add hgc hbc]
  · rfl
  intro x
  simpa [b, c, prodN, sub_smul, add_sub_assoc] using (der_qN i n x).fun_smul (hd x)

end Yamabe.Boundary.TorusJet.Cut

end

end OAI
