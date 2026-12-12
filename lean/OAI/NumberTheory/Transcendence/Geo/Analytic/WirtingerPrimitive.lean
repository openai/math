module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Wirtinger
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # One-variable Cauchy–Green integration with parameters

We construct a right inverse for the minus (antiholomorphic)
Wirtinger derivative in any fixed direction. It applies at a
point where the input is smooth along the complex line and
vanishes on the circle of a given radius. Polar coordinates
remove the singular kernel: the key identity identifies
the radial derivative of the circular mean with twice the
first angular Fourier mode of that derivative.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Wirtinger

open Complex (I)
open scoped Real ComplexConjugate QuickTower
open MeasureTheory
open Function (uncurry)
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]

/-- Antiholomorphic directional derivative. -/
@[expose] def dm (v : E) (f : E → F) (x : E) : F :=
  minus (fderiv ℝ f x) v

variable {v x : E} {f : E → F} {a b : ℝ}

lemma dm_of_eq {g : E → F} (h : f =ᶠ[𝓝 x] g) :
    dm v f x = dm v g x := by
  simp only [dm, h.fderiv_eq]

lemma dm_const (v x : E) (y : F) : dm v (fun _ => y) x = 0 := by simp [dm]

lemma dm_post_apply (hf : DifferentiableAt ℝ f x)
    (L : F →L[ℂ] G) :
    dm v (fun y => L (f y)) x = L (dm v f x) := by
  change dm v (⇑(L.restrictScalars ℝ) ∘ f) x = _
  rw [dm, ((L.restrictScalars ℝ).hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rw [(isPlus_restrictScalars L).minus_post]
  rfl

lemma dm_smul {c : E → ℂ} (hc : DifferentiableAt ℝ c x)
    (hf : DifferentiableAt ℝ f x) :
    dm v (fun y => c y • f y) x = c x • dm v f x + dm v c x • f x := by
  rw [dm, fderiv_fun_smul hc hf, map_add, map_smul]
  rw [add_apply, smul_apply, dm]
  congr 1
  simp [minus_apply, dm, add_smul, mul_smul, smul_add]

lemma dm_const_smul (hf : DifferentiableAt ℝ f x) (z : ℂ) :
    dm v (fun y => z • f y) x = z • dm v f x := by
  rw [dm_smul (differentiableAt_const _) hf, dm_const, zero_smul, add_zero]

lemma dm_add_right (a : E) : dm v (fun y => f (y + a)) x = dm v f (x + a) := by
  simp only [dm, fderiv_comp_add_right]

private def minusEval (v : E) : (E →L[ℝ] F) →L[ℂ] F :=
  { toFun := fun T => minus T v
    map_add' := by simp
    map_smul' := by simp
    cont := by simp only [minus_apply]; fun_prop }

lemma contDiffAt_dm (h : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (dm v f) x :=
  ((minusEval v).restrictScalars ℝ).contDiff.comp_contDiffAt x (h.fderiv_right (by simp))


section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℂ F] in
private lemma integral_deriv_int {x : H} {f : ℝ → H → F}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x)) :
    IntervalIntegrable (fun t => fderiv ℝ (f t) x) volume a b :=
  intervalIntegrable_of_continuousAt_fiber (f:=fun t => fderiv ℝ (f t))
    fun t ht => (contDiffAt_uncurry_fderiv (h t ht) (m:=∞) (by simp)).continuousAt

omit [NormedSpace ℂ F] in
private lemma integral_deriv {x : ℝ} {f : ℝ → ℝ → F}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x))
    (g : ℝ → F) (hd : ∀ t ∈ uIcc a b, HasDerivAt (f t) (g t) x) :
    HasDerivAt (fun y => ∫ t in a..b, f t y) (∫ t in a..b, g t) x := by
  have := (hasFDerivAt_intervalIntegral fun t ht => (h t ht).of_le (by simp)).hasDerivAt
  rwa [ContinuousLinearMap.intervalIntegral_apply (integral_deriv_int h),
    integral_congr (f:=fun t => fderiv ℝ (f t) x 1) (g:=g) (fun t ht => (hd t ht).deriv)] at this

end


lemma dm_intervalIntegral [CompleteSpace F] {f : ℝ → E → F}
    (h : ∀ t ∈ uIcc a b, ContDiffAt ℝ ∞ (uncurry f) (t,x)) :
    dm v (fun y => ∫ t in a..b, f t y) x = ∫ t in a..b, dm v (f t) x := by
  rw [dm, (hasFDerivAt_intervalIntegral (fun t ht => (h t ht).of_le (by simp))).fderiv]
  exact ((minusEval v).intervalIntegral_comp_comm (integral_deriv_int h)).symm

private def e : ℝ → ℂ := circleMap 0 1
private def w (t : ℝ) : ℂ := 2 * conj (e t)
private def shift (v : E) (t r : ℝ) (x : E) := x + r • (e t • v)
private def moment (v : E) (f : E → F) (r : ℝ) (x : E) :=
  ∫ t in 0..2*π, w t • f (shift v t r x)

/-- Cauchy–Green operator, truncated at a fixed radius. -/
def primitive (v : E) (R : ℝ) (f : E → F) (x : E) :=
  -(2 * (π:ℂ))⁻¹ • ∫ r in 0..R, moment v f r x

private lemma smooth_e : ContDiff ℝ ∞ e := contDiff_circleMap ..
private lemma smooth_w : ContDiff ℝ ∞ w :=
  contDiff_const.mul (Complex.conjCLE.contDiff.comp smooth_e)

variable (h : ∀ z : ℂ, ContDiffAt ℝ ∞ f (x + z • v))
include h

omit [NormedSpace ℂ F] in
private lemma smooth_shift (t r : ℝ) : ContDiffAt ℝ ∞ f (shift v t r x) := by
  simpa only [shift, smul_assoc] using h (r • e t)

private lemma smooth_moment (r : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (moment v f)) (r,x) := by
  apply contDiffAt_intervalIntegral (f:=fun t (p : ℝ × E) => w t • f (shift v t p.1 p.2))
  intro t _
  refine (smooth_w.comp_contDiffAt _ contDiffAt_fst).smul <|
    (smooth_shift h t r).comp (t,(r,x)) (f:=fun p => shift v p.1 p.2.1 p.2.2) ?_
  exact contDiffAt_snd.snd.add <| contDiffAt_snd.fst.smul <|
    (smooth_e.comp_contDiffAt _ contDiffAt_fst).smul contDiffAt_const

lemma contDiffAt_primitive (R : ℝ) : ContDiffAt ℝ ∞ (primitive v R f) x :=
  contDiffAt_const.smul (contDiffAt_intervalIntegral fun r _ => smooth_moment h r)


private lemma smooth_moment_integrand (t r : ℝ) :
    ContDiffAt ℝ ∞ (uncurry fun u y => w u • f (shift v u r y)) (t,x) := by
  refine (smooth_w.comp_contDiffAt _ contDiffAt_fst).smul <|
    (smooth_shift h t r).comp (t,x) (f:=fun p => shift v p.1 r p.2) ?_
  exact contDiffAt_snd.add <| contDiffAt_const.smul <|
    (smooth_e.comp_contDiffAt _ contDiffAt_fst).smul contDiffAt_const

private lemma integrable_moment (R : ℝ) :
    IntervalIntegrable (fun r => moment v f r x) volume 0 R :=
  intervalIntegrable_of_continuousAt_fiber (fun r _ => (smooth_moment h r).continuousAt)

omit h in
lemma primitive_eq_zero (hz : ∀ z : ℂ, f (x + z • v) = 0) (R : ℝ) :
    primitive v R f x = 0 := by
  have h0 (r t : ℝ) : f (shift v t r x) = 0 := by
    simpa only [shift, smul_assoc] using hz (r • e t)
  simp [primitive, moment, h0]

variable [CompleteSpace F]

lemma primitive_map [CompleteSpace G] (R : ℝ) (L : F →L[ℂ] G) :
    L (primitive v R f x) = primitive v R (L ∘ f) x := by
  rw [primitive, map_smul, ← L.intervalIntegral_comp_comm (integrable_moment h R), primitive]
  refine congrArg _ (integral_congr fun r _ => ?_)
  rw [moment, ← L.intervalIntegral_comp_comm, moment]
  · simp
  exact intervalIntegrable_of_continuousAt_fiber fun t _ =>
    (smooth_moment_integrand h t r).continuousAt


lemma primitive_killed [CompleteSpace G] (R : ℝ) (L : F →L[ℂ] G)
    (hz : ∀ z : ℂ, L (f (x + z • v)) = 0) :
    L (primitive v R f x) = 0 := by
  rw [primitive_map h]
  exact primitive_eq_zero hz R

private lemma dm_moment (u : E) (r : ℝ) :
    dm u (moment v f r) x = moment v (dm u f) r x := by
  unfold moment
  rw [dm_intervalIntegral (fun t _ => smooth_moment_integrand h t r)]
  apply integral_congr
  intro t _
  unfold shift
  dsimp only
  rw [dm_const_smul, dm_add_right]
  exact ((smooth_shift h t r).differentiableAt (by simp)).comp _ <|
    differentiableAt_id.add_const _

lemma dm_primitive_comm (u : E) (R : ℝ) :
    dm u (primitive v R f) x = primitive v R (dm u f) x := by
  unfold primitive
  rw [dm_const_smul, dm_intervalIntegral (fun r _ => smooth_moment h r)]
  · simp only [dm_moment h]
  exact (contDiffAt_intervalIntegral fun r _ => smooth_moment h r).differentiableAt (by simp)

private def mean (v : E) (f : E → F) (x : E) (r : ℝ) :=
  ∫ t in 0..2*π, f (shift v t r x)

omit [NormedSpace ℂ F] [CompleteSpace F] in
private lemma mean_deriv (r : ℝ) :
    HasDerivAt (mean v f x)
      (∫ t in 0..2*π, fderiv ℝ f (shift v t r x) (e t • v)) r := by
  refine integral_deriv (f:=fun t r => f (shift v t r x)) (fun t _ => ?_) _ (fun t _ => ?_)
  · exact (smooth_shift h t r).comp (t,r) (f:=fun p => shift v p.1 p.2 x) <|
      contDiffAt_const.add <| contDiffAt_snd.smul <|
        (smooth_e.comp_contDiffAt _ contDiffAt_fst).smul contDiffAt_const
  · have hs : HasDerivAt (fun r => shift v t r x) (e t • v) r := by
      simpa only [one_smul, shift] using
        ((hasDerivAt_id' r).smul_const (e t • v)).const_add x
    exact ((smooth_shift h t r).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hs

omit [NormedSpace ℂ F] [CompleteSpace F] in
private lemma cont_fderiv_circle (r : ℝ) :
    Continuous (fun t => fderiv ℝ f (shift v t r x)) := by
  have cs : Continuous (fun t => shift v t r x) :=
    continuous_const.add <| continuous_const.smul (smooth_e.continuous.smul continuous_const)
  exact continuous_iff_continuousAt.mpr fun t =>
    ((smooth_shift h t r).fderiv_right (m:=∞) (by simp)).continuousAt.comp
      (f:=fun t => shift v t r x) cs.continuousAt


omit [NormedSpace ℂ F] in
private lemma tangential_zero {r : ℝ} (hr : r ≠ 0) :
    ∫ t in 0..2*π, fderiv ℝ f (shift v t r x) (I • e t • v) = 0 := by
  have hd (t : ℝ) :
      HasDerivAt (fun t => f (shift v t r x))
        (r • fderiv ℝ f (shift v t r x) (I • e t • v)) t := by
    have hs : HasDerivAt (fun t => shift v t r x) (r • I • e t • v) t := by
      rw [← mul_smul, mul_comm I]
      exact (((hasDerivAt_circleMap 0 1 t).smul_const v).const_smul r).const_add x
    rw [← map_smul]
    exact ((smooth_shift h t r).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hs
  apply (smul_eq_zero_iff_right hr).mp
  rw [← intervalIntegral.integral_smul, integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · have he : e (2*π) = e 0 := by simpa [e] using periodic_circleMap 0 1 0
    simp only [shift, he, sub_self]
  exact (continuous_const.smul ((cont_fderiv_circle h r).clm_apply
    (continuous_const.smul (smooth_e.continuous.smul continuous_const)))).intervalIntegrable ..


private lemma radial_identity {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (mean v f x) (moment v (dm v f) r x) r := by
  have htw (t : ℝ) :
      w t • dm v f (shift v t r x) =
        fderiv ℝ f (shift v t r x) (e t • v) +
        I • fderiv ℝ f (shift v t r x) (I • e t • v) := by
    rw [w, dm, mul_smul, ← minus_smul, minus_apply, smul_smul, mul_inv_cancel₀, one_smul]
    norm_num
  rw [moment, integral_congr (fun t _ => htw t), intervalIntegral.integral_add,
    intervalIntegral.integral_smul, tangential_zero h hr, smul_zero, add_zero]
  · exact mean_deriv h r
  · exact ((cont_fderiv_circle h r).clm_apply
      (smooth_e.continuous.smul continuous_const)).intervalIntegrable ..
  · exact (continuous_const.smul ((cont_fderiv_circle h r).clm_apply
      (continuous_const.smul (smooth_e.continuous.smul continuous_const)))).intervalIntegrable ..

lemma dm_primitive {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ z : ℂ, ‖z‖ = R → f (x + z • v) = 0) :
    dm v (primitive v R f) x = f x := by
  rw [dm_primitive_comm h, primitive, integral_eq_sub_of_hasDerivAt_of_le
    (f:=mean v f x) hR (fun t _ => (mean_deriv h t).continuousAt.continuousWithinAt)
    (fun _ hr => radial_identity h hr.1.ne')
    (integrable_moment (fun z => contDiffAt_dm (h z) v) R)]
  have h0 (t : ℝ) : f (shift v t R x) = 0 := by
    rw [shift, ← smul_assoc]
    apply hz
    simp [e, abs_of_nonneg hR]
  have m0 : mean v f x R = 0 := by simp [mean, h0]
  have m1 : mean v f x 0 = (2 * (π:ℂ)) • f x := by
    have hc : (2 * (π:ℂ)) • f x = (2 * π) • f x := by
      simpa using IsScalarTower.algebraMap_smul ℂ (2 * π) (f x)
    rw [hc]
    simp [mean, shift]
  rw [m0, m1, zero_sub, neg_smul, smul_neg, neg_neg, inv_smul_smul₀]
  simp [Real.pi_ne_zero]

end Wirtinger
end OAI.NumberTheory.Transcendence.Analytic
