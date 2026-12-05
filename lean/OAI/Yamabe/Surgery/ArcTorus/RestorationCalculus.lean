module

public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Yamabe.Surgery.ToricCorner.FormsPullback

namespace OAI

public section
noncomputable section
namespace Yamabe.Surgery.ArcTorus.Restoration

open Set Filter Topology
open scoped ContDiff

/-!
## Profiles varying transversely

Radial coefficient U(d, p) for dp²; v-companion V with ∂pV=pU.
The shape coordinate d will later depend slowly on a transverse cusp momentum.
We need estimates uniform through pinching, including control of the d-derivatives
of log U and V.
-/

@[expose] section

/-- First variable is the shape coordinate, second the momentum. -/
abbrev Profile₂ := ℝ → ℝ → ℝ

def dq (U : Profile₂) (d p : ℝ) : ℝ :=
  deriv (U · p) d

/-- Metric/weight constant `C`, unscaled transverse derivative bound `speed`. -/
structure ProfileBounds (U V : Profile₂) (d p C speed : ℝ) : Prop where
  smoothU : ContDiffAt ℝ ∞ (Function.uncurry U) (d, p)
  smoothV : ContDiffAt ℝ ∞ (Function.uncurry V) (d, p)
  pos : 0 < U d p
  wave : deriv (V d) p = p * U d p
  radial : p^2 * U d p ≤ C
  angle : (U d p)⁻¹ ≤ C
  weight : Real.exp (V d p) * √(U d p) ≤ C
  weightInv : (Real.exp (V d p) * √(U d p))⁻¹ ≤ C
  slope : |p * U d p + deriv (U d) p / (2 * U d p)| / √(U d p) ≤ C
  speedU : |dq U d p / U d p| ≤ speed
  speedV : |dq V d p| ≤ speed

variable {U V : Profile₂} {d p C speed : ℝ}

private theorem ProfileBounds.mono (h : ProfileBounds U V d p C speed)
    {C' speed' : ℝ} (hc : C ≤ C') (hs : speed ≤ speed') :
    ProfileBounds U V d p C' speed' where
  smoothU := h.smoothU
  smoothV := h.smoothV
  pos := h.pos
  wave := h.wave
  radial := h.radial.trans hc
  angle := h.angle.trans hc
  weight := h.weight.trans hc
  weightInv := h.weightInv.trans hc
  slope := h.slope.trans hc
  speedU := h.speedU.trans hs
  speedV := h.speedV.trans hs

private theorem ProfileBounds.congr (h : ProfileBounds U V d p C speed) {U' V' : Profile₂}
    (hu : U' =ᶠ[𝓝 d] U) (hv : V' =ᶠ[𝓝 d] V) :
    ProfileBounds U' V' d p C speed := by
  have he (A B : Profile₂) (he : A =ᶠ[𝓝 d] B) :
      Function.uncurry A =ᶠ[𝓝 (d, p)] Function.uncurry B :=
    ((show Tendsto Prod.fst (𝓝 (d, p)) (𝓝 d) from continuousAt_fst).eventually
      (show ∀ᶠ t in 𝓝 d, A t = B t from he)).mono fun z he => congrFun he z.2
  have hdq (A B : Profile₂) (he : A =ᶠ[𝓝 d] B) :
      dq A d p = dq B d p :=
    EventuallyEq.deriv_eq (he.mono fun _ he => congrFun he p)
  have hdu := hdq _ _ hu
  have hdv := hdq _ _ hv
  rcases h with ⟨hu₁, hv₁, hp, hw, hr, ha, hq, hqi, hl, hsu, hsv⟩
  refine ⟨hu₁.congr_of_eventuallyEq (he _ _ hu), hv₁.congr_of_eventuallyEq (he _ _ hv),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hdu, hdv, hu.eq_of_nhds, hv.eq_of_nhds]
  all_goals assumption

private theorem differentiableAt_shape
    (h : ContDiffAt ℝ ∞ (Function.uncurry U) (d, p)) :
    DifferentiableAt ℝ (U · p) d :=
  (h.differentiableAt (by simp)).comp (f := fun t => (t, p)) d
    (differentiableAt_id.prodMk (differentiableAt_const _))

theorem ProfileBounds.reparam {D : ℝ → ℝ} (h : ProfileBounds U V (D d) p C speed)
    (hD : ContDiffAt ℝ ∞ D d) :
    ProfileBounds (U ∘ D) (V ∘ D) d p C (speed * |deriv D d|) := by
  have hdq (A : Profile₂) (h : ContDiffAt ℝ ∞ (Function.uncurry A) (D d, p)) :
      dq (A ∘ D) d p = dq A (D d) p * deriv D d :=
    ((differentiableAt_shape h).hasDerivAt.comp d (hD.differentiableAt (by simp)).hasDerivAt).deriv
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (D z.1, z.2)) (d, p) :=
    (hD.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  refine ⟨h.smoothU.comp (f := fun z : ℝ × ℝ => (D z.1, z.2)) (d, p) hs,
    h.smoothV.comp (f := fun z : ℝ × ℝ => (D z.1, z.2)) (d, p) hs, h.pos, h.wave, h.radial, h.angle,
    h.weight, h.weightInv, h.slope, ?_, ?_⟩
  · rw [hdq _ h.smoothU, mul_div_right_comm, abs_mul]
    exact mul_le_mul_of_nonneg_right h.speedU (abs_nonneg _)
  · rw [hdq _ h.smoothV, abs_mul]
    exact mul_le_mul_of_nonneg_right h.speedV (abs_nonneg _)

private theorem continuousAt_dq {z : ℝ × ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry U) z) :
    ContinuousAt (fun y : ℝ × ℝ => dq U y.1 y.2) z := by
  have hs : ContDiffAt ℝ ∞
      (Function.uncurry fun y : ℝ × ℝ => (U · y.2)) (z, z.1) :=
    ContDiffAt.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.2)) (z, z.1) h
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact ((hs.fderiv (m := ∞) contDiffAt_fst (by simp)).clm_apply
    (contDiffAt_const (c := 1))).continuousAt

private theorem continuousAt_dp {z : ℝ × ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry U) z) :
    ContinuousAt (fun y : ℝ × ℝ => deriv (U y.1) y.2) z := by
  have hs : ContDiffAt ℝ ∞
      (Function.uncurry fun y : ℝ × ℝ => U y.1) (z, z.2) :=
    ContDiffAt.comp (f := fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2)) (z, z.2) h
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact ((hs.fderiv (m := ∞) contDiffAt_snd (by simp)).clm_apply
    (contDiffAt_const (c := 1))).continuousAt

/-- On a compact patch all estimates are trivial. -/
private theorem profileBounds_on_compact {K : Set (ℝ × ℝ)} (hk : IsCompact K)
    (hu : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry U) z)
    (hv : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry V) z)
    (hp : ∀ z ∈ K, 0 < U z.1 z.2)
    (hw : ∀ z ∈ K, deriv (V z.1) z.2 = z.2 * U z.1 z.2) :
    ∃ C, ∀ z ∈ K, ProfileBounds U V z.1 z.2 C C := by
  let fee (z : ℝ × ℝ) :=
    max (z.2 ^ 2 * U z.1 z.2) <|
    max (U z.1 z.2)⁻¹ <|
    max (Real.exp (V z.1 z.2) * √(U z.1 z.2)) <|
    max (Real.exp (V z.1 z.2) * √(U z.1 z.2))⁻¹ <|
    max (|z.2 * U z.1 z.2 + deriv (U z.1) z.2 / (2 * U z.1 z.2)| / √(U z.1 z.2)) <|
    max |dq U z.1 z.2 / U z.1 z.2| |dq V z.1 z.2|
  have hc : ContinuousOn fee K := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    have u : ContinuousAt (fun y : ℝ × ℝ => U y.1 y.2) z := (hu z hz).continuousAt
    have v : ContinuousAt (fun y : ℝ × ℝ => V y.1 y.2) z := (hv z hz).continuousAt
    have w := v.rexp.mul u.sqrt
    have pos := hp z hz
    refine ContinuousAt.sup ((continuousAt_snd.pow 2).mul u) ?_
    refine ContinuousAt.sup (u.inv₀ pos.ne') ?_
    refine ContinuousAt.sup w ?_
    refine ContinuousAt.sup (w.inv₀ <|
       mul_ne_zero (Real.exp_ne_zero _) (Real.sqrt_pos.mpr pos).ne') ?_
    refine ContinuousAt.sup ?_ (ContinuousAt.sup ?_ (continuousAt_dq (hv z hz)).abs)
    · have s := (continuousAt_dp (hu z hz)).div ((continuousAt_const (y := 2)).mul u)
        (mul_ne_zero (by norm_num) pos.ne')
      exact (((continuousAt_snd.mul u).add s).abs).div u.sqrt (Real.sqrt_pos.mpr pos).ne'
    · exact ((continuousAt_dq (hu z hz)).div u pos.ne').abs
  obtain ⟨C, hC⟩ := hk.bddAbove_image hc
  refine ⟨C, fun z hz => ?_⟩
  have h : fee z ≤ C := hC ⟨z, hz, rfl⟩
  simp only [fee, max_le_iff] at h
  rcases h with ⟨hr, ha, hq, hqi, hl, hsu, hsv⟩
  exact ⟨hu z hz, hv z hz, hp z hz, hw z hz, hr, ha, hq, hqi, hl, hsu, hsv⟩

end

/-!
## Restoration program

Shape coordinate d is negative log pin size; at the fat end b of shape space
blend linearly to the geodesic profile. Positive metric coefficient along the
blend is a convexity feature. Shape itself runs slowly back and forth across
the X cylinder, so during motion the effective error in torsion is tiny.
-/

section

/-- The fat end; pin size there is 1/256. -/
@[expose] def logCutoff : ℝ := Real.log 256

theorem logCutoff_pos : 0 < logCutoff :=
  Real.log_pos (by norm_num)

namespace Blend
@[expose] section

/-- Regularity assumptions on the fixed pair. -/
structure Fixed (F G : ℝ → ℝ) : Prop where
  smoothF : ContDiff ℝ ∞ F
  smoothG : ContDiff ℝ ∞ G
  pos : ∀ p, 0 < F p
  wave : ∀ p, deriv G p = p * F p

/-- Uniform profile bounds on pinching input. Here first profile argument is
the pin size s and not shape coordinate. -/
def UniformProfileBounds (U V : Profile₂) : Prop :=
  ∃ C ≥ 1, ∀ s, 0 < s → s ≤ 1 / 256 → ∀ p, |p| ≤ 1 →
    ProfileBounds U V s p C (C / s)

def size (d : ℝ) : ℝ := Real.exp (-d)

def phase (d : ℝ) : ℝ := Real.smoothTransition (d - logCutoff)

/-- Blend two radial profiles; same formula for U and V. -/
def mix (F : ℝ → ℝ) (U : Profile₂) : Profile₂ :=
  fun d p => (1 - phase d) * F p + phase d * U (size d) p

end

variable {F G : ℝ → ℝ} {U V : Profile₂} {d p : ℝ}

private theorem size_pos (d : ℝ) : 0 < size d := Real.exp_pos _

theorem size_le (hd : logCutoff ≤ d) : size d ≤ 1 / 256 := by
  have h := Real.exp_le_exp.mpr (neg_le_neg hd)
  rwa [logCutoff, Real.exp_neg (Real.log 256), Real.exp_log (by norm_num), ← one_div] at h

theorem mix_logCutoff (F : ℝ → ℝ) (U : Profile₂) : mix F U logCutoff = F := by
  funext p
  simp [mix, phase]

theorem mix_thin (F : ℝ → ℝ) (U : Profile₂) (hd : logCutoff + 1 ≤ d) :
    mix F U d = U (size d) := by
  have h : 1 ≤ d - logCutoff := by linarith
  funext p
  simp [mix, phase, Real.smoothTransition.one_of_one_le h]

theorem mix_agree (h : U (size d) p = F p) :
    mix F U d p = F p := by
  unfold mix
  rw [h]
  ring

theorem mix_even (hf : F (-p) = F p) (hu : U (size d) (-p) = U (size d) p) :
    mix F U d (-p) = mix F U d p := by
  unfold mix
  rw [hf, hu]

private theorem mix_smooth (hf : ContDiff ℝ ∞ F)
    (hu : ContDiffAt ℝ ∞ (Function.uncurry (U ∘ size)) (d, p)) :
    ContDiffAt ℝ ∞ (Function.uncurry (mix F U)) (d, p) := by
  have hb : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => phase z.1) (d, p) :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_fst.sub (contDiff_const (c := logCutoff)))).contDiffAt
  exact (((contDiffAt_const (c := (1:ℝ))).sub hb).mul
    ((hf.comp contDiff_snd).contDiffAt)).add (hb.mul hu)

private theorem mix_pos (hf : 0 < F p) (hu : 0 < U (size d) p) :
    0 < mix F U d p := by
  have h₀ : 0 ≤ phase d := Real.smoothTransition.nonneg _
  have h₁ : phase d ≤ 1 := Real.smoothTransition.le_one _
  rcases h₁.eq_or_lt with h|h
  · simpa only [mix, h, sub_self, zero_mul, one_mul, zero_add] using hu
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hf) (mul_nonneg h₀ hu.le)

private theorem mix_wave (fixed : Fixed F G) {C : ℝ}
    (h : ProfileBounds (U ∘ size) (V ∘ size) d p C C) :
    deriv (mix G V d) p = p * mix F U d p := by
  have dg := ((fixed.smoothG.differentiable (by simp)) p).hasDerivAt
  rw [fixed.wave] at dg
  have dv : DifferentiableAt ℝ ((V ∘ size) d) p :=
    (h.smoothV.differentiableAt (by simp)).comp (f := fun t => (d, t)) p
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have dv' := dv.hasDerivAt
  rw [h.wave] at dv'
  calc
    deriv (mix G V d) p = (1 - phase d) * (p * F p) + phase d * (p * U (size d) p) :=
      ((dg.const_mul _).add (dv'.const_mul _)).deriv
    _ = p * mix F U d p := by unfold mix; ring

theorem uniform (fixed : Fixed F G) (pinch : UniformProfileBounds U V) :
    ∃ C ≥ 1, ∀ d, logCutoff ≤ d → ∀ p, |p| ≤ 1 →
      ProfileBounds (mix F U) (mix G V) d p C C := by
  obtain ⟨C₁, hc₁, h₁⟩ := pinch
  have slim (d : ℝ) (hd : logCutoff ≤ d) (p : ℝ) (hp : |p| ≤ 1) :
      ProfileBounds (U ∘ size) (V ∘ size) d p C₁ C₁ := by
    have h := h₁ _ (size_pos d) (size_le hd) p hp
    have hdif : ContDiffAt ℝ ∞ size d := by unfold size; fun_prop
    have hds : deriv size d = -size d := by
      unfold size
      simpa using (hasDerivAt_id' d).neg.exp.deriv
    have h := h.reparam hdif
    rwa [hds, abs_neg, abs_of_pos (size_pos d), div_mul_cancel₀ _ (size_pos d).ne'] at h
  have kd : IsCompact (Icc logCutoff (logCutoff + 1)) := isCompact_Icc
  have kp : IsCompact (Icc (-1:ℝ) 1) := isCompact_Icc
  have hK (z) (hz : z ∈ Icc logCutoff (logCutoff + 1) ×ˢ Icc (-1) 1) :=
    slim z.1 hz.1.1 z.2 (abs_le.mpr hz.2)
  obtain ⟨C₂, h₂⟩ := profileBounds_on_compact (kd.prod kp) (U := mix F U) (V := mix G V)
    (fun z hz => mix_smooth fixed.smoothF (hK z hz).smoothU)
    (fun z hz => mix_smooth fixed.smoothG (hK z hz).smoothV)
    (fun z hz => mix_pos (fixed.pos _) (hK z hz).pos)
    (fun z hz => mix_wave fixed (hK z hz))
  refine ⟨max C₁ C₂, hc₁.trans (le_max_left _ _), ?_⟩
  intro d hd p hp
  rcases le_or_gt d (logCutoff + 1) with hd'|hd'
  · exact (h₂ (d,p) ⟨⟨hd,hd'⟩, abs_le.mp hp⟩).mono (le_max_right _ _) (le_max_right _ _)
  · apply ((slim d hd p hp).mono (le_max_left _ _) (le_max_left _ _)).congr
    · exact (eventually_gt_nhds hd').mono fun _ h => mix_thin _ _ h.le
    · exact (eventually_gt_nhds hd').mono fun _ h => mix_thin _ _ h.le

end Blend

/-! ### Depth program -/

private def dial : ContDiffBump (0.25 : ℝ) :=
  ⟨0.06, 0.1, by norm_num, by norm_num⟩

@[expose] def fraction (S R x : ℝ) : ℝ :=
  -Real.log x / (S * R)

/-- Shape in the X cylinder x>0. -/
def shape (S R x : ℝ) : ℝ :=
  R - (R - logCutoff) * dial (fraction S R x)

variable {S R x : ℝ}

theorem logCutoff_le_shape (S : ℝ) (hR : logCutoff ≤ R) (x : ℝ) :
    logCutoff ≤ shape S R x := by
  apply le_sub_comm.mpr
  exact mul_le_of_le_one_right (sub_nonneg.mpr hR) dial.le_one

private theorem fraction_smooth (S R : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fraction S R) x := by unfold fraction; fun_prop (disch := positivity)

theorem shape_smooth (S R : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (shape S R) x :=
  ContDiffAt.sub contDiffAt_const
    (ContDiffAt.mul contDiffAt_const (dial.contDiffAt.comp _ (fraction_smooth S R hx)))

theorem shape_full (hx : 0 < x)
    (lo : 0.2 ≤ fraction S R x) (hi : fraction S R x ≤ 0.3) :
    ∀ᶠ y in 𝓝 x, shape S R y = logCutoff := by
  have h : fraction S R x ∈ Metric.ball 0.25 dial.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change (-0.06 < _ ∧ _ < (0.06 : ℝ))
    constructor <;> linarith
  filter_upwards [(dial.eventuallyEq_one_of_mem_ball h).comp_tendsto
      (fraction_smooth S R hx).continuousAt] with y hy
  change dial (fraction S R y) = 1 at hy
  rw [shape, hy]
  ring

theorem shape_rest (hx : 0 < x)
    (h : fraction S R x ≤ 0.125 ∨ 0.45 ≤ fraction S R x) :
    ∀ᶠ y in 𝓝 x, shape S R y = R := by
  have hdist : dial.rOut < dist (fraction S R x) 0.25 := by
    change 0.1 < _
    rw [Real.dist_eq, lt_abs]
    rcases h with h|h
    · right; linarith
    · left; linarith
  filter_upwards [((fraction_smooth S R hx).continuousAt.dist continuousAt_const).eventually
    (eventually_gt_nhds hdist)] with y hy
  change dial.rOut < dist (fraction S R y) 0.25 at hy
  rw [shape, dial.zero_of_le_dist hy.le, mul_zero, sub_zero]

theorem shape_speed :
    ∃ K ≥ (1:ℝ), ∀ {S R x}, 0 < S → logCutoff ≤ R → 0 < x →
      x * |deriv (shape S R) x| ≤ K / S := by
  obtain ⟨B,hB⟩ := dial.contDiff.continuous_deriv_one.norm.bddAbove_range_of_hasCompactSupport
    dial.hasCompactSupport.deriv.norm
  refine ⟨max B 1, le_max_right _ _, ?_⟩
  intro S R x hS hR hx
  have hp := logCutoff_pos.trans_le hR
  have dy : HasDerivAt (fraction S R) (-(x⁻¹) / (S*R)) x :=
    (Real.hasDerivAt_log hx.ne').neg.div_const _
  have hd := (dial.contDiff (n:=1)).differentiable (by simp)
  let y := fraction S R x
  have ds : HasDerivAt (shape S R)
      (-((R-logCutoff) * (deriv dial y * (-(x⁻¹) / (S*R))))) x :=
    (((hd y).hasDerivAt.comp x dy).const_mul _).const_sub _
  rw [ds.deriv, abs_neg, abs_mul, abs_mul, abs_div, abs_neg, abs_inv, abs_of_pos hx,
      abs_of_pos (mul_pos hS hp), abs_of_nonneg (sub_nonneg.mpr hR)]
  have hb : |deriv dial y| ≤ B :=
    hB ⟨y, Real.norm_eq_abs _⟩
  calc
    _ ≤ x * (R * (max B 1 * (x⁻¹ / (S*R)))) := by
      gcongr
      · exact sub_le_self _ logCutoff_pos.le
      · exact hb.trans (le_max_left _ _)
    _ = _ := by field_simp

end

/-!
## Diagonal toric data with varying profile

Attach an exact cusp in the first coordinate. The two torsions reduce
to the transverse derivatives alone, by ∂pV=pU in the second coordinate.
We estimate using `ProfileBounds`.
-/

@[expose] section

open ToricCorner
open scoped Matrix

private theorem grad_pair {U : Profile₂} {z : Vec}
    (hu : DifferentiableAt ℝ (Function.uncurry U) (z 0, z 1)) :
    grad2 (fun y => U (y 0) (y 1)) z =
      ![dq U (z 0) (z 1), deriv (U (z 0)) (z 1)] := by
  let p : Vec →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let f := Function.uncurry U
  let d := fderiv ℝ f (z 0, z 1)
  have hz : HasFDerivAt (fun y => U (y 0) (y 1)) (d.comp p) z :=
    hu.hasFDerivAt.comp (f := p) z p.hasFDerivAt
  have h0 : HasDerivAt (fun x => U x (z 1)) (d (1,0)) (z 0) :=
    hu.hasFDerivAt.comp_hasDerivAt (f := fun x => (x,z 1)) (z 0)
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have h1 : HasDerivAt (U (z 0)) (d (0,1)) (z 1) :=
    hu.hasFDerivAt.comp_hasDerivAt (f := fun x => (z 0,x)) (z 1)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  rw [dq, h0.deriv, h1.deriv]
  funext i
  rw [grad2, hz.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases i <;> simp [p]

/-- Cusp × profile with varying shape. -/
def mixed (U V : Profile₂) (z : Vec) : MetricCoefficients :=
  MetricCoefficients.pack
    !![((z 0)^2)⁻¹, 0; 0, U (z 0) (z 1)]
    (Real.log (z 0) + V (z 0) (z 1))

namespace mixed

variable {U V : Profile₂} {z : Vec} {C speed : ℝ}

theorem smooth (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    ContDiffAt ℝ ∞ (mixed U V) z := by
  let a : Vec → ℝ := fun y => y 0
  let b : Vec → ℝ := fun y => y 1
  have ha : ContDiffAt ℝ ∞ a z := by unfold a; fun_prop
  have hb : ContDiffAt ℝ ∞ b z := by unfold b; fun_prop
  refine ContDiffAt.prodMk ?_ ((ha.log hx.ne').add
    (h.smoothV.comp (f := fun y => (a y, b y)) z (ha.prodMk hb)))
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  fin_cases i <;> fin_cases j
  · exact (ha.pow 2).inv (pow_ne_zero _ hx.ne')
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact h.smoothU.comp (f := fun y => (a y, b y)) z (ha.prodMk hb)

theorem matrix (U V : Profile₂) (z : Vec) :
    (mixed U V z).matrix = !![((z 0)^2)⁻¹, 0; 0, U (z 0) (z 1)] := rfl

private theorem det (U V : Profile₂) (z : Vec) :
    (mixed U V z).matrix.det = ((z 0)^2)⁻¹ * U (z 0) (z 1) := by
  simp [matrix, Matrix.det_fin_two]

theorem good (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    (mixed U V z).IsPositive := by
  rw [MetricCoefficients.good_iff, det, matrix]
  have := inv_pos.mpr (pow_pos hx 2)
  exact ⟨rfl, this, mul_pos this h.pos⟩

theorem inverse (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    (mixed U V z).matrix⁻¹ = !![(z 0)^2, 0; 0, (U (z 0) (z 1))⁻¹] := by
  apply Matrix.inv_eq_left_inv
  rw [matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx.ne', h.pos.ne']

private theorem logWeight (V : Profile₂) (hx : 0 < z 0) (hu : 0 < U (z 0) (z 1)) :
    (mixed U V z).logWeight = V (z 0) (z 1) + Real.log (U (z 0) (z 1)) / 2 := by
  rw [MetricCoefficients.logWeight, det, Real.log_mul (by positivity) hu.ne', Real.log_inv, Real.log_pow]
  simp only [mixed, MetricCoefficients.pack]
  push_cast
  ring

theorem weight (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    (mixed U V z).weight = Real.exp (V (z 0) (z 1)) * √(U (z 0) (z 1)) := by
  rw [MetricCoefficients.weight, logWeight _ hx h.pos, Real.exp_add,
    ← Real.log_sqrt h.pos.le, Real.exp_log (Real.sqrt_pos.mpr h.pos)]

private theorem sqrt_add_sq_le (a b : ℝ) : √(a^2 + b^2) ≤ |a| + |b| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_abs, sq_abs]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private theorem dual (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) (a b : ℝ) :
    (mixed U V z).angularNorm ![a,b] ≤ z 0 * |a| + |b| / √(U (z 0) (z 1)) := by
  have hn : ![a,b] ⬝ᵥ ((mixed U V z).matrix⁻¹ *ᵥ ![a,b]) =
      (z 0 * a)^2 + (b / √(U (z 0) (z 1)))^2 := by
    rw [inverse hx h, div_pow, Real.sq_sqrt h.pos.le]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [MetricCoefficients.angularNorm, hn]
  apply (sqrt_add_sq_le _ _).trans
  rw [abs_mul, abs_of_pos hx, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem curl (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    curlVec (mixed U V) z = ![0,dq U (z 0) (z 1)] := by
  have hc (i) : grad2 (fun _ => 0) z i = 0 := by simp [grad2]
  let H : Profile₂ := fun x _ => (x^2)⁻¹
  have hh : DifferentiableAt ℝ (Function.uncurry H) (z 0, z 1) :=
    (differentiableAt_fst.pow 2).inv (pow_ne_zero _ hx.ne')
  funext i
  fin_cases i
  · change grad2 (fun _ => 0) z 0 - grad2 (fun y => H (y 0) (y 1)) z 1 = 0
    rw [hc, grad_pair hh]
    simp [H]
  · change grad2 (fun y => U (y 0) (y 1)) z 0 - grad2 (fun _ => 0) z 1 = _
    rw [hc, grad_pair (h.smoothU.differentiableAt (by simp)), sub_zero]
    rfl

/-- The curl error comes from changing the radial metric coefficient. -/
theorem p_le (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    normalizedCurl (mixed U V) z ≤ z 0 * speed := by
  let u := U (z 0) (z 1)
  let r := dq U (z 0) (z 1)
  have hu : 0 < u := h.pos
  have hr : |r / u| ≤ speed := h.speedU
  rw [normalizedCurl, curl hx h]
  apply (div_le_div_of_nonneg_right (dual hx h 0 r) (Real.sqrt_nonneg _)).trans
  rw [abs_zero, mul_zero, zero_add, det, Real.sqrt_mul (by positivity),
    Real.sqrt_inv, Real.sqrt_sq hx.le]
  calc
    |r| / √u / ((z 0)⁻¹ * √u) = z 0 * |r / u| := by
      rw [abs_div, abs_of_pos hu]
      field_simp
      rw [Real.sq_sqrt hu.le]
    _ ≤ z 0 * speed := mul_le_mul_of_nonneg_left hr hx.le

private theorem partials {G : Profile₂}
    (h : ContDiffAt ℝ ∞ (Function.uncurry G) (z 0, z 1)) :
    HasDerivAt (G · (z 1)) (dq G (z 0) (z 1)) (z 0) ∧
    HasDerivAt (G (z 0)) (deriv (G (z 0)) (z 1)) (z 1) := by
  have hp : DifferentiableAt ℝ (G (z 0)) (z 1) :=
    (h.differentiableAt (by simp)).comp (f := fun t => (z 0, t)) (z 1)
      ((differentiableAt_const _).prodMk differentiableAt_id)
  exact ⟨(differentiableAt_shape h).hasDerivAt, hp.hasDerivAt⟩

private theorem defect (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    defectVec (mixed U V) z = ![dq V (z 0) (z 1),0] := by
  let G : Profile₂ := fun x p => Real.log x + V x p
  have hg : DifferentiableAt ℝ (Function.uncurry G) (z 0, z 1) :=
    ((differentiableAt_fst (p := (z 0,z 1))).log hx.ne').add (h.smoothV.differentiableAt (by simp))
  obtain ⟨vx,vp⟩ := partials h.smoothV
  have gx : dq G (z 0) (z 1) = (z 0)⁻¹ + dq V (z 0) (z 1) :=
    ((Real.hasDerivAt_log hx.ne').add vx).deriv
  have gp : deriv (G (z 0)) (z 1) = z 1 * U (z 0) (z 1) :=
    ((vp.const_add (Real.log (z 0))).deriv).trans h.wave
  change grad2 (fun y => G (y 0) (y 1)) z - _ = _
  rw [grad_pair hg, gx, gp, matrix]
  have hi : ((z 0)^2)⁻¹ * z 0 = (z 0)⁻¹ := by field_simp
  funext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, hi]
  ring

/-- The Legendre defect comes from changing the v-companion potential. -/
theorem q_le (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    defectNorm (mixed U V) z ≤ z 0 * speed := by
  rw [defectNorm, defect hx h]
  apply (dual hx h _ _).trans
  rw [abs_zero, zero_div, add_zero]
  exact mul_le_mul_of_nonneg_left h.speedV hx.le

/-- Log weight gradient in normalized metric. -/
theorem grad_le (hx : 0 < z 0) (h : ProfileBounds U V (z 0) (z 1) C speed) :
    logWeightGradientNorm (mixed U V) z ≤ z 0 * (speed + speed / 2) + C := by
  let G : Profile₂ := fun x p => V x p + Real.log (U x p) / 2
  have du := h.smoothU.differentiableAt (by simp)
  have dv := h.smoothV.differentiableAt (by simp)
  have pos : Function.uncurry U (z 0, z 1) ≠ 0 := h.pos.ne'
  have hg : DifferentiableAt ℝ (Function.uncurry G) (z 0, z 1) :=
    dv.add ((du.log pos).mul_const ((2:ℝ)⁻¹))
  have he : (fun y => (mixed U V y).logWeight) =ᶠ[𝓝 z] fun y => G (y 0) (y 1) := by
    have hu : ContinuousAt (fun y : Vec => U (y 0) (y 1)) z :=
      du.continuousAt.comp (x := z) (f := fun y : Vec => (y 0, y 1)) (by fun_prop)
    filter_upwards [(continuous_apply (0 : Fin 2)).continuousAt.eventually
      (eventually_gt_nhds hx), hu.eventually (eventually_gt_nhds h.pos)]
      with y hy hy'
    exact logWeight V hy hy'
  obtain ⟨ux,up⟩ := partials h.smoothU
  obtain ⟨vx,vp⟩ := partials h.smoothV
  have gx : dq G (z 0) (z 1) =
      dq V (z 0) (z 1) + (dq U (z 0) (z 1) / U (z 0) (z 1)) / 2 :=
    (vx.add ((ux.log h.pos.ne').div_const 2)).deriv
  have gp : deriv (G (z 0)) (z 1) =
      z 1 * U (z 0) (z 1) + deriv (U (z 0)) (z 1) / (2 * U (z 0) (z 1)) := by
    rw [mul_comm 2, ← div_div, ← h.wave]
    exact (vp.add ((up.log h.pos.ne').div_const 2)).deriv
  rw [logWeightGradientNorm, grad2_congr he, grad_pair hg, gx, gp]
  apply (dual hx h _ _).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hx.le) h.slope
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add h.speedV (div_le_div_of_nonneg_right h.speedU (by norm_num))

def mirror : Mat := !![1, 0; 0, -1]

theorem mirror_det : mirror.det = -1 := by
  simp [mirror, Matrix.det_fin_two]

theorem mirror_vec (z : Vec) : mirror *ᵥ z = ![z 0, -z 1] := by
  funext i
  fin_cases i <;> simp [mirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mirror_transpose : mirrorᵀ = mirror := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mirror_pull (hu : ∀ x p, U x (-p) = U x p) (hv : ∀ x p, V x (-p) = V x p) :
    pullCoord mirror (mixed U V) = mixed U V := by
  funext z
  rw [pullCoord, mirror_vec,
    show mixed U V ![z 0, -z 1] = mixed U V z by simp [mixed, hu, hv]]
  apply MetricCoefficients.ext_matrix
  · rw [MetricCoefficients.pull_matrix, mirror_transpose, matrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mirror, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [MetricCoefficients.pull, MetricCoefficients.pack, mirror_det]

end mixed
end

end Yamabe.Surgery.ArcTorus.Restoration

end

end

end OAI
