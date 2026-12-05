module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceConvertedData
import Mathlib.Analysis.Calculus.Deriv.CompMul

namespace OAI

/-!
# Scalar analysis of converted profiles
-/

public section
noncomputable section
namespace Yamabe.Surgery.ProductGeometry

namespace SurfaceCoframes
open Filter Topology
open scoped ContDiff

variable {s c p : ℝ}

/-! ### Hyperbolic model -/

lemma hyperV_contDiffAt (h : 0 < p^2 + c^2) : ContDiffAt ℝ ∞ (hyperV c) p :=
  (((contDiffAt_id.pow 2).add contDiffAt_const).sqrt h.ne').log
    (Real.sqrt_pos.mpr h).ne'

lemma hyperV_deriv (h : 0 < p^2 + c^2) : HasDerivAt (hyperV c) (p * hyperU c p) p := by
  have H := Real.sqrt_pos.mpr h
  have d : HasDerivAt (fun r : ℝ => r^2+c^2) (2*p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (c^2)
  convert! (d.sqrt h.ne').log H.ne' using 1
  unfold hyperU
  field_simp
  rw [Real.sq_sqrt h.le]

lemma hyperU_deriv (h : 0 < p^2 + c^2) :
    HasDerivAt (hyperU c) (-(2*p)/(p^2+c^2)^2) p := by
  have d : HasDerivAt (fun r : ℝ => r^2+c^2) (2*p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (c^2)
  exact d.inv h.ne'

lemma hyperU_neg (c p : ℝ) : hyperU c (-p) = hyperU c p := by simp [hyperU]
lemma hyperV_neg (c p : ℝ) : hyperV c (-p) = hyperV c p := by simp [hyperV, hyperH]
lemma hyperU_zero (p : ℝ) : hyperU 0 p = (p^2)⁻¹ := by simp [hyperU]
lemma hyperV_zero (p : ℝ) :
    hyperV 0 p = Real.log p := by simp [hyperV, hyperH, Real.sqrt_sq_eq_abs, Real.log_abs]

lemma deriv_even {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) (x : ℝ) :
    deriv f (-x) = -deriv f x :=
  neg_eq_iff_eq_neg.mp (by rw [← deriv_comp_neg, show (fun x => f (-x)) = f from funext h])

/-! ### Fixed correction inserted between the pin and the geodesic -/

open Converted

local notation "w" => convertWidth
local notation "c₀" => Klein.C

lemma width_pos : 0 < w := by norm_num [convertWidth]

lemma cutoff_inner (hp : |p| ≤ w) : cutoff =ᶠ[𝓝 p] fun _ => 0 := by
  have hw := width_pos
  have h : p^2 < 2*w^2 :=
    lt_of_le_of_lt (sq_le_sq.mpr (hp.trans (le_abs_self _))) (by nlinarith)
  filter_upwards [(continuousAt_id.pow 2).eventually (gt_mem_nhds h)] with t ht
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_lt_iff₀ (pow_pos hw _)).mpr ht).le)

lemma cutoff_outer (hp : 2*w ≤ |p|) : cutoff =ᶠ[𝓝 p] fun _ => 1 := by
  have hw := width_pos
  have h : 3*w^2 < p^2 :=
    lt_of_lt_of_le (show 3*w^2 < (2*w)^2 by nlinarith)
      (sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos zero_lt_two hw)]))
  filter_upwards [(continuousAt_id.pow 2).eventually (lt_mem_nhds h)] with t ht
  exact Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
    ((le_div_iff₀ (pow_pos hw _)).mpr (by norm_num; exact le_of_lt ht)))

lemma deltaV_inner (hp : |p| ≤ w) : deltaV =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [cutoff_inner hp] with t ht
  rw [deltaV, ht, zero_mul]

lemma deltaU_inner (hp : |p| ≤ w) : deltaU =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(deltaV_inner hp).deriv] with t ht
  rw [deltaU, ht]; simp

lemma deltaV_neg (p : ℝ) : deltaV (-p) = deltaV p := by
  simp [deltaV, cutoff, hyperV, hyperH, Real.log_neg_eq_log]

lemma deltaU_neg (p : ℝ) : deltaU (-p) = deltaU p := by
  rw [deltaU, deriv_even deltaV_neg, neg_div_neg_eq, deltaU]

lemma sq_pos_add (hp : p ≠ 0) : 0 < p^2 + c^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)

lemma cutoff_contDiff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).div_const _).sub contDiff_const)

lemma deltaV_contDiff : ContDiff ℝ ∞ deltaV := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · subst p
    exact contDiffAt_const.congr_of_eventuallyEq
      (deltaV_inner (by simpa using width_pos.le))
  · exact cutoff_contDiff.contDiffAt.mul
      ((hyperV_contDiffAt (sq_pos_add hp)).sub (Real.contDiffAt_log.mpr hp))

lemma deltaU_contDiff : ContDiff ℝ ∞ deltaU := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · subst p
    exact contDiffAt_const.congr_of_eventuallyEq
      (deltaU_inner (by simpa using width_pos.le))
  · exact (contDiff_infty_iff_deriv.mp deltaV_contDiff).2.contDiffAt.div contDiffAt_id hp

lemma deltaV_deriv (p : ℝ) : HasDerivAt deltaV (p * deltaU p) p := by
  by_cases hp : p = 0
  · subst p
    rw [zero_mul]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq
      (deltaV_inner (by simpa using width_pos.le))
  · rw [deltaU, mul_div_cancel₀ _ hp]
    exact (deltaV_contDiff.differentiable (by simp) p).hasDerivAt

lemma staticV_outer (hp : 2*w ≤ |p|) :
    (fun t => Real.log t + deltaV t) =ᶠ[𝓝 p] hyperV c₀ := by
  filter_upwards [cutoff_outer hp] with t ht
  rw [deltaV, ht, one_mul, add_sub_cancel]

lemma staticV_deriv (hp : p ≠ 0) :
    HasDerivAt (fun t => Real.log t + deltaV t) (p * ((p^2)⁻¹ + deltaU p)) p := by
  rw [mul_add, show p * (p^2)⁻¹ = p⁻¹ by field_simp]
  exact (Real.hasDerivAt_log hp).add (deltaV_deriv p)

lemma staticU_outer (hp : 2*w ≤ |p|) :
    (fun t => (t^2)⁻¹ + deltaU t) =ᶠ[𝓝 p] hyperU c₀ := by
  have hne : p ≠ 0 := abs_pos.mp ((mul_pos zero_lt_two width_pos).trans_le hp)
  filter_upwards [(staticV_outer hp).deriv, eventually_ne_nhds hne] with t ht hne'
  exact mul_left_cancel₀ hne'
    ((staticV_deriv hne').deriv.symm.trans
      (ht.trans (hyperV_deriv (sq_pos_add hne')).deriv))

lemma staticU_pos (hp : p ≠ 0) : 0 < (p^2)⁻¹ + deltaU p := by
  -- The monotone interpolation in V increases U relative to convex interpolation.
  have h := sq_pos_add (c := c₀) hp
  have hgap : 0 ≤ hyperV c₀ p - Real.log p := by
    apply sub_nonneg.mpr
    rw [← Real.log_abs]
    exact Real.log_le_log (abs_pos.mpr hp)
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hcut : 0 ≤ deriv cutoff p / p := by

    let g := fun r : ℝ => Real.smoothTransition (r / w^2 - 2)
    have hm : Monotone g := fun _ _ hxy =>
      Real.smoothTransition.monotone
        (sub_le_sub_right (div_le_div_of_nonneg_right hxy (sq_nonneg _)) _)
    have hd : ContDiff ℝ ∞ g :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)
    have dd : HasDerivAt cutoff (deriv g (p^2) * (2*p)) p :=
      (hd.differentiable (by simp) _).hasDerivAt.comp p
        (show HasDerivAt (fun r : ℝ => r^2) (2*p) p from by simpa using hasDerivAt_pow 2 p)
    rw [dd.deriv, ← mul_assoc, mul_div_cancel_right₀ _ hp]
    exact mul_nonneg hm.deriv_nonneg zero_le_two
  have d : HasDerivAt deltaV
      (deriv cutoff p * (hyperV c₀ p - Real.log p) +
        cutoff p * (p * hyperU c₀ p - p⁻¹)) p :=
    (cutoff_contDiff.differentiable (by simp) _).hasDerivAt.mul
      ((hyperV_deriv h).sub (Real.hasDerivAt_log hp))
  rw [deltaU, d.deriv]
  convert! add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (show 0 < hyperU c₀ p from inv_pos.mpr h)
      (mul_nonneg (show 0 ≤ 1-cutoff p from sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (show 0 ≤ (p^2)⁻¹ - hyperU c₀ p from sub_nonneg.mpr
          (inv_anti₀ (sq_pos_of_ne_zero hp) (le_add_of_nonneg_right (sq_nonneg _))))))
    (mul_nonneg hcut hgap) using 1
  field_simp
  ring

/-! ### Converted profiles -/

lemma U_neg (s p : ℝ) : U s (-p) = U s p := by
  simp [U, ToricCorner.ExceptionalProfile.U_neg, deltaU_neg]
lemma V_neg (s p : ℝ) : V s (-p) = V s p := by
  simp [V, ToricCorner.ExceptionalProfile.V_neg, deltaV_neg, Real.log_neg_eq_log]

lemma U_seed (hs : 0 < s) (p : ℝ) :
    U s p = ToricCorner.ExceptionalProfile.U s p + deltaU p := by simp [U, hs]
lemma V_seed (hs : 0 < s) (p : ℝ) :
    V s p = ToricCorner.ExceptionalProfile.V s p + deltaV p := by simp [V, hs]

lemma U_base (hs : s ≤ |p|) : U s p = (p^2)⁻¹ + deltaU p := by
  unfold U; split
  · rw [ToricCorner.ExceptionalProfile.U_tail (by assumption) hs]
  · rfl
lemma V_base (hs : s ≤ |p|) : V s p = Real.log p + deltaV p := by
  unfold V; split
  · rw [ToricCorner.ExceptionalProfile.V_tail (by assumption) hs]
  · rfl

lemma U_static (hs : s < |p|) : U s p = U 0 p :=
  (U_base hs.le).trans (U_base (abs_nonneg _)).symm
lemma V_static (hs : s < |p|) : V s p = V 0 p :=
  (V_base hs.le).trans (V_base (abs_nonneg _)).symm
lemma U_static_ev (hs : s < |p|) : U s =ᶠ[𝓝 p] U 0 := by
  filter_upwards [continuousAt_id.abs.eventually (lt_mem_nhds hs)] with t using U_static

lemma U_pinchedCollar_ev (hs : 0 < s) (hp : |p| ≤ w) :
    U s =ᶠ[𝓝 p] ToricCorner.ExceptionalProfile.U s := by
  filter_upwards [deltaU_inner hp] with t ht
  rw [U_seed hs, ht, add_zero]

lemma U_pinchedCollar (hs : 0 < s) (hp : |p| ≤ w) :
    U s p = ToricCorner.ExceptionalProfile.U s p := (U_pinchedCollar_ev hs hp).eq_of_nhds

lemma V_pinchedCollar (hs : 0 < s) (hp : |p| ≤ w) : V s p = ToricCorner.ExceptionalProfile.V s p := by
  rw [V_seed hs, (deltaV_inner hp).eq_of_nhds, add_zero]

lemma U_cusp (hs : s ≤ |p|) (hp : |p| ≤ w) : U s p = hyperU 0 p := by
  rw [U_base hs, (deltaU_inner hp).eq_of_nhds, add_zero, hyperU_zero]
lemma V_cusp (hs : s ≤ |p|) (hp : |p| ≤ w) : V s p = hyperV 0 p := by
  rw [V_base hs, (deltaV_inner hp).eq_of_nhds, add_zero, hyperV_zero]

lemma U_cusp_ev (hs : s < |p|) (hp : |p| ≤ w) : U s =ᶠ[𝓝 p] hyperU 0 := by
  filter_upwards [deltaU_inner hp, continuousAt_id.abs.eventually (lt_mem_nhds hs)] with t ht hs'
  rw [U_base (show s ≤ |t| from le_of_lt hs'), ht, add_zero, hyperU_zero]

lemma U_hyper_ev (hs : s ≤ w) (hp : 2*w ≤ |p|) :
    U s =ᶠ[𝓝 p] hyperU c₀ := by
  have hp' : s < |p| := lt_of_le_of_lt hs (lt_of_lt_of_le (by linarith [width_pos]) hp)
  filter_upwards [staticU_outer hp, continuousAt_id.abs.eventually (lt_mem_nhds hp')]
    with t ht hp''
  exact (U_base (le_of_lt hp'')).trans ht

lemma U_hyper (hs : s ≤ w) (hp : 2*w ≤ |p|) :
    U s p = hyperU c₀ p := (U_hyper_ev hs hp).eq_of_nhds

lemma V_hyper (hs : s ≤ w) (hp : 2*w ≤ |p|) :
    V s p = hyperV c₀ p := by
  have hp' : s < |p| := lt_of_le_of_lt hs (lt_of_lt_of_le (by linarith [width_pos]) hp)
  exact (V_base hp'.le).trans (staticV_outer hp).eq_of_nhds

lemma U_pos (hs : s ≤ w) (hp : 0 < s ∨ p ≠ 0) : 0 < U s p := by
  rcases le_or_gt s |p| with h | h
  · have hn : p ≠ 0 := hp.elim (fun hs => abs_pos.mp (hs.trans_le h)) id
    rw [U_base h]
    exact staticU_pos hn
  · have hs' := (abs_nonneg p).trans_lt h
    rw [U_pinchedCollar hs' (h.le.trans hs)]
    exact ToricCorner.ExceptionalProfile.U_pos hs' _

lemma V_deriv (hp : 0 < s ∨ p ≠ 0) : HasDerivAt (V s) (p * U s p) p := by
  by_cases hs : 0 < s
  · rw [show V s = fun t => ToricCorner.ExceptionalProfile.V s t + deltaV t from funext (V_seed hs), U_seed hs, mul_add]
    exact (ToricCorner.ExceptionalProfile.V_hasDerivAt hs _).add (deltaV_deriv p)
  · have h (t : ℝ) : s ≤ |t| := (not_lt.mp hs).trans (abs_nonneg _)
    rw [show V s = fun t => Real.log t + deltaV t from funext (fun t => V_base (h t)), U_base (h p)]
    exact staticV_deriv (hp.resolve_left hs)

lemma pinchedCollarU_contDiffAt (hs : 0 < s) :
    ContDiffAt ℝ ∞ (Function.uncurry ToricCorner.ExceptionalProfile.U) (s,p) :=
  (ToricCorner.ExceptionalProfile.j_contDiff.contDiffAt.comp (s,p)
    (contDiffAt_snd.div contDiffAt_fst hs.ne')).div (contDiffAt_fst.pow _) (pow_ne_zero _ hs.ne')

lemma pinchedCollarV_contDiffAt (hs : 0 < s) :
    ContDiffAt ℝ ∞ (Function.uncurry ToricCorner.ExceptionalProfile.V) (s,p) :=
  (ToricCorner.ExceptionalProfile.v_contDiff.contDiffAt.comp (s,p)
    (contDiffAt_snd.div contDiffAt_fst hs.ne')).add (contDiffAt_fst.log hs.ne')

lemma U_contDiffAt (hp : 0 < s ∨ p ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry U) (s,p) := by
  by_cases hs : 0 < s
  · apply ((pinchedCollarU_contDiffAt hs).add
      (deltaU_contDiff.contDiffAt.comp (s,p) contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs)] with z hz
    exact U_seed hz _
  · have hn := hp.resolve_left hs
    have hs' : s < |p| := (not_lt.mp hs).trans_lt (abs_pos.mpr hn)
    apply (((contDiffAt_snd.pow 2).inv (pow_ne_zero _ hn)).add
      (deltaU_contDiff.contDiffAt.comp (s,p) contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_lt continuousAt_snd.abs hs'] with z hz
    exact U_base hz.le

lemma V_contDiffAt (hp : 0 < s ∨ p ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry V) (s,p) := by
  by_cases hs : 0 < s
  · apply ((pinchedCollarV_contDiffAt hs).add
      (deltaV_contDiff.contDiffAt.comp (s,p) contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs)] with z hz
    exact V_seed hz _
  · have hn := hp.resolve_left hs
    have hs' : s < |p| := (not_lt.mp hs).trans_lt (abs_pos.mpr hn)
    apply ((contDiffAt_snd.log hn).add
      (deltaV_contDiff.contDiffAt.comp (s,p) contDiffAt_snd)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually_lt continuousAt_snd.abs hs'] with z hz
    exact V_base hz.le

/-! ### Estimates

Near the origin the two-variable model is homogeneous. All estimates
except the lower bound on U have scale degree zero. Normalize away from
the origin before invoking compactness.
-/

variable {a : ℝ}

lemma slope_dilate {u v : ℝ → ℝ} (ha : 0 < a)
    (h : u =ᶠ[𝓝 p] fun t => a^2 * v (a*t)) :
    |Profile.logSlope u p| / Real.sqrt (u p) =
      |Profile.logSlope v (a*p)| / Real.sqrt (v (a*p)) := by
  have hm : Profile.logSlope u p = a * Profile.logSlope v (a*p) := by
    rw [Profile.logSlope, Profile.logSlope, h.eq_of_nhds, h.deriv_eq, deriv_const_mul_field,
      deriv_comp_mul_left, smul_eq_mul]
    rw [mul_add, show 2 * (a^2 * v (a*p)) = a^2 * (2 * v (a*p)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
    ring
  rw [hm, h.eq_of_nhds, abs_mul, abs_of_pos ha, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha.le, mul_div_mul_left _ _ ha.ne']

lemma pinchedCollarU_dilate (ha : 0 < a) (s p : ℝ) :
    ToricCorner.ExceptionalProfile.U s p = a^2 * ToricCorner.ExceptionalProfile.U (a*s) (a*p) := by
  unfold ToricCorner.ExceptionalProfile.U
  rw [mul_div_mul_left _ _ ha.ne', mul_pow, ← mul_div_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]

lemma U_dilate (ha : 0 < a) (hp : |p| ≤ w) (hap : |a*p| ≤ w) :
    ∀ᶠ t in 𝓝 p, ∀ s, U s t = a^2 * U (a*s) (a*t) := by
  filter_upwards [deltaU_inner hp,
    (continuousAt_const.mul continuousAt_id).eventually (deltaU_inner hap)] with t ht ht' s
  rw [U, U, ht, show deltaU (a*t) = 0 from ht', add_zero, add_zero]
  simp only [mul_pos_iff_of_pos_left ha]
  split
  · exact pinchedCollarU_dilate ha _ _
  · rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]

lemma V_dilate (ha : 0 < a) (hp : |p| ≤ w) (hap : |a*p| ≤ w) (hn : 0 < s ∨ p ≠ 0) :
    (fun t => V t p) =ᶠ[𝓝 s] fun t => V (a*t) (a*p) - Real.log a := by
  have ev : ∀ᶠ t in 𝓝 s, 0 < t ∨ p ≠ 0 :=
    hn.elim (fun h => (lt_mem_nhds h).mono fun _ => Or.inl)
      (fun h => Eventually.of_forall (fun _ => Or.inr h))
  filter_upwards [ev] with t ht
  simp only [V, (deltaV_inner hp).eq_of_nhds, (deltaV_inner hap).eq_of_nhds, add_zero,
    mul_pos_iff_of_pos_left ha]
  split
  · rename_i h
    unfold ToricCorner.ExceptionalProfile.V
    rw [mul_div_mul_left _ _ ha.ne', Real.log_mul ha.ne' h.ne']
    ring
  · rename_i h
    rw [Real.log_mul ha.ne' (ht.resolve_left h)]
    ring

def profileBound (s p : ℝ) : ℝ :=
  max (U s p)⁻¹ <|
  max (p^2 * U s p) <|
  max (Profile.q (U s) (V s) p)⁻¹ <|
  max (Profile.q (U s) (V s) p) <|
  max |s * deriv (fun t => U t p) s / U s p| <|
  max |s * deriv (fun t => V t p) s| <|
    |Profile.logSlope (U s) p| / Real.sqrt (U s p)

lemma profileBound_dilate (ha' : 1 ≤ a) (hs : s ≤ w) (hp : |p| ≤ w)
    (hap : |a*p| ≤ w) (hn : 0 < s ∨ p ≠ 0) :
    profileBound s p ≤ profileBound (a*s) (a*p) := by
  have ha := zero_lt_one.trans_le ha'
  have huall : ∀ t, U t p = a^2 * U (a*t) (a*p) :=
    (U_dilate ha hp hap).self_of_nhds
  have hu := huall s
  have hv := V_dilate ha hp hap hn
  have slope := slope_dilate (u := U s) (v := U (a*s)) (p := p) ha
    ((U_dilate ha hp hap).mono fun _ h => h s)
  have q : Profile.q (U s) (V s) p = Profile.q (U (a*s)) (V (a*s)) (a*p) := by
    rw [Profile.q, Profile.q, hu, show V s p = _ from hv.eq_of_nhds, Real.exp_sub,
      Real.exp_log ha, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
    field_simp

  have quad : p^2 * U s p = (a*p)^2 * U (a*s) (a*p) := by rw [hu]; ring
  have du : s * deriv (fun t => U t p) s / U s p =
      a*s * deriv (fun t => U t (a*p)) (a*s) / U (a*s) (a*p) := by
    rw [funext huall, deriv_const_mul_field, deriv_comp_mul_left a (fun t => U t (a*p)),
      smul_eq_mul, hu]
    field_simp
  have dv : s * deriv (fun t => V t p) s =
      a*s * deriv (fun t => V t (a*p)) (a*s) := by
    rw [hv.deriv_eq, deriv_sub_const, deriv_comp_mul_left a (fun t => V t (a*p)), smul_eq_mul]
    ring
  unfold profileBound
  rw [quad, q, slope, du, dv]
  refine max_le_max ?_ le_rfl
  have hpos : 0 < U (a*s) (a*p) :=
    (mul_pos_iff_of_pos_left (pow_pos ha 2)).mp (hu ▸ U_pos hs hn)
  rw [hu]
  exact inv_anti₀ hpos (le_mul_of_one_le_left hpos.le (one_le_pow₀ ha'))

lemma cder_first {f : ℝ → ℝ → ℝ} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (s,p)) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (fun t => f t z.2) z.1) (s,p) := by
  let g := fun (z : ℝ × ℝ) (t : ℝ) => f t z.2
  have h : ContDiffAt ℝ ∞ (Function.uncurry g) ((s,p), s) :=
    hf.comp ((s,p), s) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have h' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => fderiv ℝ (g z) z.1) (s,p) :=
    h.fderiv contDiffAt_fst (by simp)
  exact h'.continuousAt.clm_apply continuousAt_const

lemma cder_second {f : ℝ → ℝ → ℝ} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (s,p)) :
    ContinuousAt (fun z : ℝ × ℝ => deriv (f z.1) z.2) (s,p) := by
  exact (cder_first (f := fun t r => f r t)
    (hf.comp (p,s) (contDiffAt_snd.prodMk contDiffAt_fst))).comp_of_eq (x := (s,p))
      (continuousAt_snd.prodMk continuousAt_fst) rfl

lemma profileBound_continuous (hs : s ≤ w) (hn : 0 < s ∨ p ≠ 0) :
    ContinuousAt (Function.uncurry profileBound) (s,p) := by
  have hu := U_contDiffAt hn
  have hv := V_contDiffAt hn
  have up := U_pos hs hn
  have u := hu.continuousAt
  have q := hv.continuousAt.rexp.mul u.sqrt
  refine (u.inv₀ up.ne').max ?_
  refine ((continuousAt_snd.pow 2).mul u).max ?_
  refine (q.inv₀ (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr up)).ne').max ?_
  refine q.max ?_
  refine ((continuousAt_fst.mul (cder_first hu)).div u up.ne').abs.max ?_
  refine (continuousAt_fst.mul (cder_first hv)).abs.max ?_
  exact ((continuousAt_snd.mul u).add
    ((cder_second hu).div (continuousAt_const.mul u) (mul_pos zero_lt_two up).ne')).abs.div
      u.sqrt (Real.sqrt_pos.mpr up).ne'

lemma normalize (hn : 0 < s ∨ p ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ max (a*s) |a*p| = w ∧ (max s |p| < w → 1 ≤ a) := by
  have hm : 0 < max s |p| := lt_max_iff.mpr (hn.imp_right abs_pos.mpr)
  have ha := div_pos width_pos hm
  refine ⟨_,ha,?_,fun h => (one_le_div hm).mpr h.le⟩
  rw [abs_mul, abs_of_pos ha, ← mul_max_of_nonneg _ _ ha.le, div_mul_cancel₀ _ hm.ne']

lemma profileBound_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ s p, 0 ≤ s → s ≤ w → (0 < s ∨ p ≠ 0) → |p| ≤ 1 →
    profileBound s p ≤ K := by
  let shell := (Set.Icc 0 w ×ˢ Set.Icc (-1) (1 : ℝ)) ∩
    {z | w ≤ max z.1 |z.2|}
  have hc : IsCompact shell := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.max continuous_snd.abs))
  have hw := width_pos
  have hco : ContinuousOn (Function.uncurry profileBound) shell := by
    rintro ⟨s,p⟩ ⟨⟨hs,_⟩,hh⟩
    have hn : 0 < max s |p| := hw.trans_le hh
    exact (profileBound_continuous hs.2 ((lt_max_iff.mp hn).imp_right abs_pos.mp)).continuousWithinAt
  obtain ⟨K,hK⟩ := hc.bddAbove_image hco
  have hk (s p : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ w) (hp : |p| ≤ 1) (h : w ≤ max s |p|) :
      profileBound s p ≤ max K 1 :=
    (hK (Set.mem_image_of_mem _ (show (s,p) ∈ shell from
      ⟨⟨⟨hs0,hs⟩,abs_le.mp hp⟩,h⟩))).trans (le_max_left _ _)
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro s p hs0 hs hn hp
  by_cases hh : w ≤ max s |p|
  · exact hk s p hs0 hs hp hh

  obtain ⟨a,ha,h,ha'⟩ := normalize hn
  have hm := lt_of_not_ge hh
  obtain ⟨hs',hp'⟩ := max_le_iff.mp h.le
  refine (profileBound_dilate (ha' hm) hs (max_le_iff.mp hm.le).2 hp' hn).trans ?_
  exact hk _ _ (mul_nonneg ha.le hs0) hs' (hp'.trans (by norm_num [convertWidth])) h.ge

lemma converted_bounds : ∃ K : ℝ, 1 ≤ K ∧ ∀ s p, 0 ≤ s → s ≤ convertWidth →
    (0 < s ∨ p ≠ 0) → |p| ≤ 1 →
      K⁻¹ ≤ Converted.U s p ∧ p^2 * Converted.U s p ≤ K ∧
        K⁻¹ ≤ Profile.q (Converted.U s) (Converted.V s) p ∧
        Profile.q (Converted.U s) (Converted.V s) p ≤ K ∧
        |s * deriv (fun t => Converted.U t p) s / Converted.U s p| ≤ K ∧
        |s * deriv (fun t => Converted.V t p) s| ≤ K ∧
        |Profile.logSlope (Converted.U s) p| ≤ K * Real.sqrt (Converted.U s p) := by
  obtain ⟨K,hK,h⟩ := profileBound_bound
  refine ⟨K,hK,?_⟩
  intro s p hs0 hs hn hp
  specialize h s p hs0 hs hn hp
  simp only [profileBound, max_le_iff] at h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have hu := U_pos hs hn
  have hsq := Real.sqrt_pos.mpr hu
  have hq := mul_pos (Real.exp_pos (V s p)) hsq
  exact ⟨(inv_le_comm₀ (zero_lt_one.trans_le hK) hu).mpr h₁, h₂,
    (inv_le_comm₀ (zero_lt_one.trans_le hK) hq).mpr h₃,h₄,h₅,h₆,(div_le_iff₀ hsq).mp h₇⟩

lemma pinchedCollar_slope_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ s p, 0 < s →
    |Profile.logSlope (ToricCorner.ExceptionalProfile.U s) p| ≤ K * Real.sqrt (ToricCorner.ExceptionalProfile.U s p) := by
  obtain ⟨K,hK,h⟩ := converted_bounds
  refine ⟨K,hK,?_⟩
  intro s p hs
  obtain ⟨a,ha,hw,_⟩ := normalize (Or.inl hs : 0 < s ∨ p ≠ 0)
  obtain ⟨hs',hp'⟩ := max_le_iff.mp hw.le
  have has := mul_pos ha hs
  have he : ToricCorner.ExceptionalProfile.U s =ᶠ[𝓝 p] fun t => a^2 * U (a*s) (a*t) := by
    filter_upwards [(continuousAt_const.mul continuousAt_id).eventually (U_pinchedCollar_ev has hp')]
      with t ht
    rw [show U (a*s) (a*t) = ToricCorner.ExceptionalProfile.U (a*s) (a*t) from ht]
    exact pinchedCollarU_dilate ha _ _
  rw [← div_le_iff₀ (Real.sqrt_pos.mpr (ToricCorner.ExceptionalProfile.U_pos hs p)),
    slope_dilate (v := U (a*s)) ha he, div_le_iff₀ (Real.sqrt_pos.mpr (U_pos hs' (Or.inl has)))]
  exact (h _ _ has.le hs' (Or.inl has)
    (hp'.trans (by norm_num [convertWidth]))).2.2.2.2.2.2

/-! ### Scalar formulas underlying profile identities -/

lemma sqrt_hyperU (p c : ℝ) :
    Real.sqrt (hyperU c p) = (hyperH c p)⁻¹ := Real.sqrt_inv _

lemma hyper_q (h : 0 < p^2 + c^2) :
    Profile.q (hyperU c) (hyperV c) p = 1 := by
  have hh : 0 < hyperH c p := Real.sqrt_pos.mpr h
  rw [Profile.q, hyperV, Real.exp_log hh, sqrt_hyperU, mul_inv_cancel₀ hh.ne']

lemma hyper_slope (h : 0 < p^2 + c^2) :
    Profile.logSlope (hyperU c) p = 0 := by
  rw [Profile.logSlope, (hyperU_deriv h).deriv, hyperU]
  field_simp
  ring

lemma logSlope_neg {u : ℝ → ℝ} (hu : ∀ p, u (-p) = u p) (p : ℝ) :
    Profile.logSlope u (-p) = -Profile.logSlope u p := by
  rw [Profile.logSlope, Profile.logSlope, deriv_even hu, hu]
  ring

lemma q_deriv {u v : ℝ → ℝ} (hu : DifferentiableAt ℝ u p)
    (hv : HasDerivAt v (p * u p) p) (hp : 0 < u p) :
    HasDerivAt (Profile.q u v) (Profile.q u v p * Profile.logSlope u p) p := by
  convert! hv.exp.mul (hu.hasDerivAt.sqrt hp.ne') using 1
  rw [Profile.q, Profile.logSlope]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  grind [Real.sq_sqrt]

lemma logq_deriv {u v : ℝ → ℝ} (hu : DifferentiableAt ℝ u p)
    (hv : HasDerivAt v (p * u p) p) (hp : 0 < u p) :
    HasDerivAt (fun p => Real.log (Profile.q u v p)) (Profile.logSlope u p) p := by
  have hq : 0 < Profile.q u v p :=
    mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hp)
  simpa only [mul_div_cancel_left₀ _ hq.ne'] using (q_deriv hu hv hp).log hq.ne'

lemma angular_deriv {u : ℝ → ℝ} (hu : DifferentiableAt ℝ u p) (hp : 0 < u p) :
    HasDerivAt (fun p => (Real.sqrt (u p))⁻¹)
      (p * Real.sqrt (u p) - Profile.logSlope u p * (Real.sqrt (u p))⁻¹) p := by
  have hs := Real.sqrt_pos.mpr hp
  convert! (hu.hasDerivAt.sqrt hp.ne').inv hs.ne' using 1
  rw [Profile.logSlope]
  field_simp
  grind [Real.sq_sqrt]

lemma l_bound_model {u b K : ℝ} (hu : 0 < u) (hb : |b| ≤ K * Real.sqrt u)
    (v : ℝ×ℝ) (hv : u * v.1 * v.1 + u⁻¹ * v.2 * v.2 ≤ 1) :
    |b * v.1| ≤ K := by
  have hs := Real.sqrt_pos.mpr hu
  have hk : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) hs
  have h : Real.sqrt u * |v.1| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hu.le, sq_abs, sq, ← mul_assoc, one_pow]
    exact (le_add_of_nonneg_right (by
      rw [mul_assoc, ← sq]
      exact mul_nonneg (inv_nonneg.mpr hu.le) (sq_nonneg _))).trans hv
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right hk h)

lemma pinchedCollar_metric_bound (hs : 0 < s) (hs' : s ≤ 1) (hp : |p| ≤ 1) (v : ℝ × ℝ) :
    p^2 * (ToricCorner.ExceptionalProfile.U s p * v.1 * v.1 + (ToricCorner.ExceptionalProfile.U s p)⁻¹ * v.2 * v.2) ≤ 1602 * ‖v‖^2 := by
  have hx : p^2 * ToricCorner.ExceptionalProfile.U s p ≤ 1600 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_left₀ (abs_nonneg p) (le_max_left |p| s) 2)
      (ToricCorner.ExceptionalProfile.U_pos hs p).le).trans (ToricCorner.ExceptionalProfile.U_max hs p)
  have hp' : p^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg p) hp 2
  have hy : p^2 * (ToricCorner.ExceptionalProfile.U s p)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (show 0 < (p^2 + s^2)⁻¹ by positivity) (ToricCorner.ExceptionalProfile.U_lower hs p)
    rw [inv_inv] at h
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (ToricCorner.ExceptionalProfile.U_pos hs p).le) hp').trans
      (h.trans (by nlinarith))
  calc
    _ = p^2 * ToricCorner.ExceptionalProfile.U s p * ‖v.1‖^2 + p^2 * (ToricCorner.ExceptionalProfile.U s p)⁻¹ * ‖v.2‖^2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    _ ≤ 1600 * ‖v‖^2 + 2 * ‖v‖^2 := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = 1602 * ‖v‖^2 := by ring

end SurfaceCoframes
end Yamabe.Surgery.ProductGeometry

end

end

end OAI
