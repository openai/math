module

public import OAI.Yamabe.Surgery.Drilling.AnnulusProfile
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Estimates on the radial annulus

The unit of radial momentum is `k = exp(−R)/40`. Near the outer radius
`exp(0.56 R)`, the product of the radius and the metric Jacobian is of
order `exp(−0.88 R)`. The short angular lengths and the momentum there
are of order `exp(−0.44 R)`.
-/

namespace OAI

@[expose] public noncomputable section

open Set Filter
open Real (exp log)
open scoped Real

namespace Yamabe.Surgery.Drilling.HolonomyTransfer

/-- Radius of the outside end. -/
def reach (R : ℝ) : ℝ := exp (0.56 * R)

def k (R : ℝ) : ℝ := exp (-R) / 40

lemma k_pos (R : ℝ) : 0 < k R := div_pos (Real.exp_pos _) (by norm_num)

/-- Normalized angular length profile in normalized momentum units. -/
def shape (P : CornerProfile) (x : ℝ) : ℝ := 40 * P.angularLength (x / 40)

lemma shape_pos (P : CornerProfile) (x : ℝ) : 0 < shape P x :=
  mul_pos (by norm_num) (P.H0_pos _)

lemma shape_even (P : CornerProfile) (x : ℝ) : shape P (-x) = shape P x := by
  rw [shape, neg_div, P.H0_even]; rfl

lemma shape_flat (P : CornerProfile) {x : ℝ} (hx : |x| ≤ 10) : shape P x = 1 := by
  rw [shape, P.H0_core]
  · norm_num
  · rw [abs_div]; norm_num; linarith

lemma H_eq_shape (P : CornerProfile) (R x : ℝ) : P.scaledLength R (k R * x) = k R * shape P x := by
  have e : k R * x / exp (-R) = x / 40 := by
    rw [div_eq_iff (Real.exp_pos _).ne', k]; ring
  rw [CornerProfile.scaledLength, e, shape, k]; ring

/-- Growth upper bound (used at |x| ≤ r) and lower bound (crucial
for the length of r ∂r). -/
structure ProfileBound (P : CornerProfile) (C : ℝ) : Prop where
  pos : 0 < C
  upper {x r} : |x| ≤ r → 1 ≤ r → shape P x ≤ C * r
  lower (x) : |x| / shape P x ≤ C

theorem profileBound (P : CornerProfile) : ∃ C, ProfileBound P C := by
  obtain ⟨T, ht⟩ := P.H0_tail
  let K := Icc (-(40 * T)) (40 * T)
  have hK : IsCompact K := isCompact_Icc
  have out (x) (hx : x ∉ K) : shape P x = |x| := by
    rw [shape, ht, abs_div]
    · norm_num; ring
    · have : 40 * T < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
      rw [abs_div]; norm_num; linarith
  have hc : Continuous (shape P) :=
    continuous_const.mul (P.H0_smooth.continuous.comp (continuous_id.div_const _))
  have hc' : Continuous (fun x => |x| / shape P x) :=
    continuous_id.abs.div hc fun x => (shape_pos P x).ne'
  obtain ⟨A, hA⟩ := hK.bddAbove_image hc.continuousOn
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc'.continuousOn
  let C := max 1 (max A B)
  have hC : 1 ≤ C := le_max_left ..
  have Cpos := zero_lt_one.trans_le hC
  refine ⟨C, Cpos, ?_, ?_⟩
  · intro x r hx hr
    by_cases h : x ∈ K
    · have : shape P x ≤ A := hA (mem_image_of_mem _ h)
      exact le_trans (le_trans this ((le_max_left _ B).trans (le_max_right 1 _)))
        (le_mul_of_one_le_right Cpos.le hr)
    · rw [out _ h]
      exact hx.trans (le_mul_of_one_le_left ((abs_nonneg x).trans hx) hC)
  · intro x
    by_cases h : x ∈ K
    · exact (hB (mem_image_of_mem _ h)).trans ((le_max_right A _).trans (le_max_right 1 _))
    · rw [← out _ h, div_self (shape_pos ..).ne']; exact hC

/-- Arithmetic conditions on R. Given δ > 0 and the constants
C of `ProfileBound`, Cm and CM of taper estimates (bounds on
r/mer and ‖frame‖²/det), true for all sufficiently large R. -/
structure ScaleConditions (δ C Cm CM R : ℝ) : Prop where
  one : 1 ≤ R
  reaches : 10 < reach R / 2
  inside : k R * reach R < δ
  logbound {r} : exp (-2 * R) ≤ r → log (reach R) - log r ≤ exp (0.01 * R)
  thin : π * (k R * reach R) ^ 2 ≤ exp (-0.86 * R)
  thick : exp (-0.90 * R) ≤ π * (k R * reach R) ^ 2 / 4
  speed : 42 * C * (k R * reach R) ≤ 1
  tiny : 42 * (k R * reach R) ≤ exp (-0.01 * R)
  ak : 1764 * C ^ 4 ≤ exp (0.79 * R)
  taper : 8 * Cm * CM * exp (0.75 * R) ≤ exp (0.79 * R)

private lemma compare (A a B b : ℝ) (hB : 0 < B) (h : a < b) :
    ∀ᶠ R in atTop, A * exp (a * R) < B * exp (b * R) := by
  have ht : Tendsto (fun R => B * exp ((b - a) * R)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))).const_mul_atTop hB
  filter_upwards [ht.eventually (eventually_gt_atTop A)] with R hR
  change A < B * exp ((b - a) * R) at hR
  rw [sub_mul, Real.exp_sub, ← mul_div_assoc, lt_div_iff₀ (Real.exp_pos _)] at hR
  exact hR

private lemma kr (R : ℝ) : k R * reach R = exp (-0.44 * R) / 40 := by
  rw [k, reach, div_mul_eq_mul_div, ← Real.exp_add]; ring_nf

private lemma kr2 (R : ℝ) : (k R * reach R) ^ 2 = exp (-0.88 * R) / 1600 := by
  rw [kr, div_pow, sq, ← Real.exp_add]; ring_nf

theorem eventually_large {δ : ℝ} (hδ : 0 < δ) (C Cm CM : ℝ) :
    ∀ᶠ R in atTop, ScaleConditions δ C Cm CM R := by
  filter_upwards [
    eventually_ge_atTop (10 ^ 5),
    compare 10 0 (1 / 2) 0.56 (by norm_num) (by norm_num),
    compare (1 / 40) (-0.44) δ 0 hδ (by norm_num),
    compare (π / 1600) (-0.88) 1 (-0.86) zero_lt_one (by norm_num),
    compare 1 (-0.90) (π / 6400) (-0.88) (by positivity) (by norm_num),
    compare (42 * C / 40) (-0.44) 1 0 zero_lt_one (by norm_num),
    compare (42 / 40) (-0.44) 1 (-0.01) zero_lt_one (by norm_num),
    compare (1764 * C ^ 4) 0 1 0.79 zero_lt_one (by norm_num),
    compare (8 * Cm * CM) 0.75 1 0.79 zero_lt_one (by norm_num)
    ] with R hR ha hb hc hd he hf hg hh
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul] at *
  constructor
  · exact le_trans (by norm_num) hR
  · rw [reach]; linear_combination ha
  · rw [kr]; linear_combination hb
  · intro r hr
    have hl := Real.log_le_log (Real.exp_pos _) hr
    rw [Real.log_exp] at hl
    rw [reach, Real.log_exp]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg (by linarith only [hR]))
    nlinarith only [hR, hl]
  · rw [kr2]; linear_combination hc
  · rw [kr2]; linear_combination hd
  · rw [kr]; linear_combination he
  · rw [kr]; linear_combination hf
  · exact hg.le
  · exact hh.le

/-!
## Pointwise response in the reference corner

Write z for the choice of unit direction of momentum in the raw chart,
a phase at half the *first* torus angle. Our response matrices
will be even in z. Thus they are unambiguously defined on the annulus
itself; smoothness and geometric properties can then use local square roots.

On the annulus with coordinates (r,x,y,z'), the periodic coframe has
normal block applied to (dr,dx); short block applied to (dx/2+dy,dz').
-/

/-- Normal response. Before the final rotation z, the two components
are the negative of the first orthonormal momentum covector, and
the second orthonormal momentum covector. -/
def normal (P : CornerProfile) (r : ℝ) (z : ℂ) (dr dx : ℝ) : ℂ :=
  let u := z * Complex.mk dr (π * r * dx)
  z * Complex.mk (-u.re / shape P (r * z.re)) (u.im / shape P (r * z.im))

def mixC (u v : ℝ) := 8 * u - 21 * v
def mixF (u v : ℝ) := -3 * u + 8 * v

/-- Short response; inputs are dx/2+dy, dz'. -/
def short (P : CornerProfile) (R r : ℝ) (z : ℂ) (u v : ℝ) : ℝ × ℝ :=
  (k R * shape P (r * z.re) * mixC u v, k R * shape P (r * z.im) * mixF u v)

/-- The potential evaluated on the input. -/
def potential (R r : ℝ) (z : ℂ) (u v : ℝ) :=
  k R * (r * z.re) * mixC u v + k R * (r * z.im) * mixF u v

lemma normal_zero (P : CornerProfile) (r : ℝ) (z : ℂ) : normal P r z 0 0 = 0 := by
  simp [normal, show Complex.mk 0 0 = 0 from rfl]

lemma short_zero (P : CornerProfile) (R r : ℝ) (z : ℂ) : short P R r z 0 0 = (0, 0) := by
  simp [short, mixC, mixF]

lemma normal_even (P : CornerProfile) (r : ℝ) (z : ℂ) (a b : ℝ) :
    normal P r (-z) a b = normal P r z a b := by
  simp only [normal, neg_mul, Complex.neg_re, Complex.neg_im, mul_neg, shape_even]
  rw [← mul_neg]
  congr 1
  apply Complex.ext <;> simp <;> ring

lemma short_even (P : CornerProfile) (R r : ℝ) (z : ℂ) (u v : ℝ) :
    short P R r (-z) u v = short P R r z u v := by
  simp [short, shape_even]

variable {P : CornerProfile} {δ C Cm CM R r : ℝ} {z : ℂ}

private lemma projC (hr : 0 ≤ r) (hz : ‖z‖ = 1) : |r * z.re| ≤ r := by
  rw [abs_mul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr ((Complex.abs_re_le_norm z).trans hz.le)

private lemma projF (hr : 0 ≤ r) (hz : ‖z‖ = 1) : |r * z.im| ≤ r := by
  rw [abs_mul, abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr ((Complex.abs_im_le_norm z).trans hz.le)

private lemma unit_id (hz : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]

lemma normal_flat (hr : 0 ≤ r) (hs : r ≤ 10) (hz : ‖z‖ = 1) (a b : ℝ) :
    normal P r z a b = Complex.mk (-a) (π * r * b) := by
  simp only [normal, shape_flat P ((projC hr hz).trans hs),
    shape_flat P ((projF hr hz).trans hs), div_one]
  apply Complex.ext
  · simp; linear_combination -a * unit_id hz
  · simp; linear_combination π * r * b * unit_id hz

lemma short_flat (hr : 0 ≤ r) (hs : r ≤ 10) (hz : ‖z‖ = 1) (u v : ℝ) :
    short P R r z u v = (k R * mixC u v, k R * mixF u v) := by
  rw [short, shape_flat P ((projC hr hz).trans hs), shape_flat P ((projF hr hz).trans hs),
    mul_one]

def complexArea (u v : ℂ) := u.re * v.im - v.re * u.im
def areaR (u v : ℝ × ℝ) := u.1 * v.2 - v.1 * u.2

private lemma area_rot (hz : ‖z‖ = 1) (u v : ℂ) : complexArea (z * u) (z * v) = complexArea u v := by
  simp only [complexArea, Complex.mul_re, Complex.mul_im]
  linear_combination (u.re * v.im - v.re * u.im) * unit_id hz

private lemma area_stretch (u v : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    complexArea (Complex.mk (-u.re / s) (u.im / t)) (Complex.mk (-v.re / s) (v.im / t)) * (s * t) =
      -complexArea u v := by
  simp only [complexArea]
  field_simp
  ring

private lemma area_short :
    areaR (short P R r z 1 0) (short P R r z 0 1) =
      shape P (r * z.re) * shape P (r * z.im) * k R ^ 2 := by
  simp only [areaR, short, mixC, mixF]; ring

/-- Product of block determinants. The shape factors cancel. -/
lemma ak_det (hz : ‖z‖ = 1) :
    complexArea (normal P r z 1 0) (normal P r z 0 1) *
      areaR (short P R r z 1 0) (short P R r z 0 1) =
        -(π * k R ^ 2 * r) := by
  simp only [normal]
  rw [area_rot hz, area_short, ← mul_assoc,
    area_stretch _ _ (shape_pos ..) (shape_pos ..), area_rot hz]
  simp only [complexArea]
  ring

private lemma normal_rad_aux (hb : ProfileBound P C) (x : ℝ) :
    r ^ 2 * (x / shape P (r * x)) ^ 2 ≤ C ^ 2 := by
  rw [← mul_pow, ← mul_div_assoc]
  apply sq_le_sq.mpr
  rw [abs_div, abs_of_pos (shape_pos ..), abs_of_pos hb.pos]
  exact hb.lower _

/-- Uniform length bound on the image of r ∂r. -/
lemma normal_rad (hb : ProfileBound P C) (hz : ‖z‖ = 1) :
    ‖normal P r z 1 0‖ ^ 2 * r ^ 2 ≤ 2 * C ^ 2 := by
  simp only [normal, mul_zero, show Complex.mk 1 0 = 1 from rfl, mul_one]
  rw [norm_mul, hz, one_mul, Complex.sq_norm, Complex.normSq_apply]
  dsimp
  linear_combination normal_rad_aux (r := r) hb z.re + normal_rad_aux (r := r) hb z.im

def sqr (w : ℝ × ℝ) := w.1 ^ 2 + w.2 ^ 2

/-- Either short angular basis direction. -/
def Axis (u v : ℝ) : Prop := (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1)

variable {u v : ℝ}

private lemma Axis.lbC (h : Axis u v) : |mixC u v| ≤ 21 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [mixC]

private lemma Axis.lbF (h : Axis u v) : |mixF u v| ≤ 21 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [mixF]

/-- Length bound O(kr) on images of short angular basis vectors (r ≥ 1). -/
lemma short_angular (hb : ProfileBound P C) (hr : 1 ≤ r) (hz : ‖z‖ = 1) (ha : Axis u v) :
    sqr (short P R r z u v) ≤ 882 * (k R * C) ^ 2 * r ^ 2 := by
  have hk := k_pos R
  have hr' := zero_le_one.trans hr
  have hc := hb.pos
  have aux (x l : ℝ) (hx : |x| ≤ r) (hl : |l| ≤ 21) :
      (k R * shape P x * l) ^ 2 ≤ (k R * (C * r) * 21) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ k R * (C * r) * 21 by positivity), abs_mul,
      abs_of_pos (mul_pos hk (shape_pos ..))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hb.upper hx hr) hk.le) hl (abs_nonneg _)
      (by positivity)
  simp only [sqr, short]
  refine (add_le_add (aux _ _ (projC hr' hz) ha.lbC) (aux _ _ (projF hr' hz) ha.lbF)).trans ?_
  apply le_of_eq; ring

/-- For r ≥ 1, the two length bounds already give bounded strip distortion,
so they suffice for distortion ≤ exp(0.79 R). -/
lemma ScaleConditions.distortion_ak (h : ScaleConditions δ C Cm CM R) (hb : ProfileBound P C)
    (hr : 1 ≤ r) (hz : ‖z‖ = 1) (ha : Axis u v) :
    r * ‖normal P r z 1 0‖ ^ 2 * sqr (short P R r z u v) ≤
      exp (0.79 * R) * (π * k R ^ 2 * r) := by
  have hr' := zero_le_one.trans hr
  have hπ : 1 ≤ π := by linarith only [Real.two_le_pi]
  rw [mul_assoc, ← mul_assoc _ (π * _), mul_comm _ r]
  apply mul_le_mul_of_nonneg_left _ hr'
  calc
    _ ≤ ‖normal P r z 1 0‖ ^ 2 * (882 * (k R * C) ^ 2 * r ^ 2) :=
      mul_le_mul_of_nonneg_left (short_angular hb hr hz ha) (sq_nonneg _)
    _ = ‖normal P r z 1 0‖ ^ 2 * r ^ 2 * (882 * (k R * C) ^ 2) := by ring
    _ ≤ 2 * C ^ 2 * (882 * (k R * C) ^ 2) :=
      mul_le_mul_of_nonneg_right (normal_rad hb hz) (by positivity)
    _ = 1764 * C ^ 4 * k R ^ 2 := by ring
    _ ≤ _ := mul_le_mul h.ak (le_mul_of_one_le_left (sq_nonneg _) hπ) (sq_nonneg _)
      (Real.exp_pos _).le

lemma ScaleConditions.short_sq (h : ScaleConditions δ C Cm CM R) (hb : ProfileBound P C)
    (hr : 1 ≤ r) (hs : r ≤ reach R) (hz : ‖z‖ = 1) (ha : Axis u v) :
    sqr (short P R r z u v) ≤ 1 := by
  have hr' := zero_le_one.trans hr
  have hk := k_pos R
  have hc := hb.pos
  calc
    _ ≤ 882 * (k R * C) ^ 2 * r ^ 2 := short_angular hb hr hz ha
    _ ≤ 1764 * (k R * C) ^ 2 * (reach R) ^ 2 := by gcongr; norm_num
    _ = (42 * C * (k R * reach R)) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ (by have := hr'.trans hs; positivity) h.speed

lemma ScaleConditions.potential_le (h : ScaleConditions δ C Cm CM R) (hr : 0 ≤ r) (hs : r ≤ reach R)
    (hz : ‖z‖ = 1) (ha : Axis u v) :
    |potential R r z u v| ≤ exp (-0.01 * R) := by
  have hk := k_pos R
  have hrea := hr.trans hs
  have aux (x l : ℝ) (hx : |x| ≤ r) (hl : |l| ≤ 21) :
      |k R * x * l| ≤ k R * reach R * 21 := by
    rw [abs_mul, abs_mul, abs_of_pos hk]
    gcongr
    exact hx.trans hs
  unfold potential
  refine (abs_add_le ..).trans ((add_le_add (aux _ _ (projC hr hz) ha.lbC)
    (aux _ _ (projF hr hz) ha.lbF)).trans ?_)
  linear_combination h.tiny

lemma ScaleConditions.thin_of_jac (h : ScaleConditions δ C Cm CM R) (hr : 0 ≤ r) (hs : r ≤ reach R) :
    r * (π * k R ^ 2 * r) ≤ exp (-0.86 * R) := by
  have hk := k_pos R
  calc
    _ = π * (k R * r) ^ 2 := by ring
    _ ≤ π * (k R * reach R) ^ 2 := by gcongr
    _ ≤ _ := h.thin

lemma ScaleConditions.thick_of_jac (h : ScaleConditions δ C Cm CM R) (hr : reach R / 2 ≤ r) :
    exp (-0.90 * R) ≤ r * (π * k R ^ 2 * r) := by
  have hk := k_pos R
  have : 0 < reach R / 2 := by linarith only [h.reaches]
  calc
    _ ≤ π * (k R * reach R) ^ 2 / 4 := h.thick
    _ = π * (k R * (reach R / 2)) ^ 2 := by ring
    _ ≤ π * (k R * r) ^ 2 := by gcongr
    _ = _ := by ring

/-!
## Pointwise distortion in the taper

A separate estimate where radial coefficient β may be very large,
but distortion in the short plane stays controlled.
-/

private lemma short_mat (M : ℝ × ℝ →L[ℝ] ℝ × ℝ) (ha : Axis u v) :
    sqr (M (u, v)) ≤ 2 * ‖M‖ ^ 2 := by
  have : ‖(u, v)‖ = 1 := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Prod.norm_def]
  have h := M.le_opNorm (u, v)
  rw [this, mul_one, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
  rw [sqr, two_mul]
  exact add_le_add (sq_le_sq.mpr (h.1.trans (le_abs_self _)))
    (sq_le_sq.mpr (h.2.trans (le_abs_self _)))

/-- Here β, m, M will be radial coefficient, meridian
coefficient and short-plane frame, and d = det M.
Key: squared short length controlled by d.
Thus distortion is O(β), hence O(exp(0.75 R)). -/
lemma ScaleConditions.distortion_taper (h : ScaleConditions δ C Cm CM R) {β m d : ℝ}
    {M : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hr : 0 ≤ r)
    (hb : 0 ≤ β) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hv : β ≤ 1 + exp (0.75 * R)) (hrm : r ≤ Cm * m) (hM : ‖M‖ ^ 2 ≤ CM * d)
    (ha : Axis u v) :
    r * β ^ 2 * sqr (M (u, v)) ≤ exp (0.79 * R) * (β * (m / 2) * d) := by
  have hb' : β ^ 2 ≤ β * (2 * exp (0.75 * R)) := by
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ hb
    have : 1 ≤ exp (0.75 * R) := Real.one_le_exp (by linarith only [h.one])
    linarith only [hv, this]
  have hshort := (short_mat M ha).trans (mul_le_mul_of_nonneg_left hM (by norm_num))
  calc
    _ ≤ (Cm * m) * (β * (2 * exp (0.75 * R))) * (2 * (CM * d)) :=
      mul_le_mul (mul_le_mul hrm hb' (sq_nonneg _) (hr.trans hrm)) hshort
        (by unfold sqr; positivity)
        (mul_nonneg (hr.trans hrm) ((sq_nonneg _).trans hb'))
    _ = (8 * Cm * CM * exp (0.75 * R)) * (β * (m / 2) * d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.taper (by positivity)

end Yamabe.Surgery.Drilling.HolonomyTransfer

end

end OAI
