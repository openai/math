module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Knife
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# The scalar tail band around the operating strike
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Real

namespace Regime

variable {m : Micro} {s H R : ℝ} (h : Regime m s H R)
include h

lemma jig_pos : 0 < jig m H := mul_pos (by positivity) h.height
lemma r_pos : 0 < R := h.height.trans_le h.width
lemma late_pos : 0 < late m H := mul_pos (by positivity) h.height

lemma peak : m.M ≤ m.peak ∧ m.peak ≤ m.M ^ (1.001:ℝ) := by
  constructor <;> growth unfold [Micro.peak,Micro.nu] [h.massive]

/-- Convenient facts for growth comparisons. -/
lemma data : Massive m ∧ |s| ≤ m.lg ∧ 0 < H ∧
    m.M ≤ m.peak ∧ m.peak ≤ m.M ^ (1.001:ℝ) :=
  ⟨h.massive,h.score,h.height,h.peak⟩

lemma bank : reserve m ≤ weight m s := by
  growth unfold [reserve,weight,Micro.tail] [h.data,Real.pi_pos,Real.pi_le_four]

lemma band {a} (ha : |a| ≤ m.M⁻¹) :
    |m.leafTail (s+a) - weight m s| ≤ m.M ^ (-0.5:ℝ) * weight m s := by
  apply (abs_sub_le _ (m.tail * exp (-(s+a))) _).trans
  refine (add_le_add (m.leafTail_bound (by growth [h.data,ha])) le_rfl).trans ?_
  have e : m.tail * exp (-(s+a)) = weight m s * exp (-a) := by
    rw [weight,mul_assoc,← exp_add, neg_add]
  rw [e]
  conv_lhs => rhs; rw [← mul_sub_one, abs_mul, abs_of_pos (weight_pos ..)]
  have hb := Real.abs_exp_sub_one_le (x := -a) (by growth [h.massive,ha])
  growth [h.data,ha,hb,weight_pos m s]

lemma band₀ :
    |m.leafTail s - weight m s| ≤ m.M ^ (-0.5:ℝ) * weight m s := by
  simpa using h.band (a := 0) (by rw [abs_zero]; positivity)

lemma band_upper {a} (ha : |a| ≤ m.M⁻¹) :
    m.leafTail (s+a) ≤ 2 * weight m s := by
  linarith only [(abs_le.mp (h.band ha)).2,
    show m.M ^ (-0.5:ℝ) * weight m s ≤ weight m s by growth [h.massive, weight_pos m s]]

lemma rate : m.leafTail s ≤ 2 * weight m s := by
  simpa using h.band_upper (a := 0) (by rw [abs_zero]; positivity)

lemma small {d b : ℝ} (hd : 0 ≤ d)
    (he : (m.M / H)^2/2 * d^2 - (m.M/H)*b ≤ -((strike m s / m.peak)^2)/2) :
    price d b ≤ jig m H * weight m s := by
  have hr := div_pos m.M_pos h.height
  refine (price_tangent hd hr (le_refl 0) (he.trans (sub_zero _).symm.le)).trans ?_
  rw [neg_zero, exp_zero, mul_one, strike, ← m.leafTail_eq_normal]
  growth unfold [jig] [h.data,h.rate,m.leafTail_pos s]

lemma fee :
    |price m.peak (strike m s)| ≤ 4 * weight m s := by
  rw [price_eq m.peak_pos, abs_of_pos (mul_pos m.peak_pos (Normal.call_pos _))]
  have hb : m.peak ≤ 2 * (strike m s / m.peak) := by
    rw [← mul_div_assoc, le_div_iff₀ m.peak_pos, strike]
    have : |s| ≤ m.peak ^ 2 / 2 := by growth [h.data]
    linarith only [(abs_le.mp this).1]
  calc
    _ ≤ _ := mul_le_mul hb (Normal.call_le_tail
      (by linarith only [hb,m.peak_pos])) (Normal.call_pos _).le (m.peak_pos.le.trans hb)
    _ ≤ _ := by
      rw [mul_assoc, mul_div_cancel₀ _ (by linarith only [hb,m.peak_pos]),
          strike, ← m.leafTail_eq_normal]
      linarith only [h.rate]

lemma correlate {u b : ℝ} (hu : 0 < u)
    (hb : |b - strike m s * u| ≤ m.M⁻¹ * u) :
    |price (m.peak * u) b - u * price m.peak (strike m s)| ≤
      2 * weight m s * |b - strike m s * u| := by
  let x := strike m s * u
  let d := m.peak * u
  have hd : 0 < d := mul_pos m.peak_pos hu
  have e : price d x = u * price m.peak (strike m s) := by
    rw [price_eq hd, price_eq m.peak_pos, show x/d = strike m s / m.peak from
      mul_div_mul_right _ _ hu.ne']
    dsimp [d]
    ring
  rw [← e, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => -Normal.tail (t/d)) ?_ ?_
    (convex_Icc (x-m.M⁻¹*u) (x+m.M⁻¹*u))
  · exact ⟨sub_le_self _ (by positivity), le_add_of_nonneg_right (by positivity)⟩
  · constructor <;> linarith only [(abs_le.mp (show |b - x| ≤ _ from hb)).1,
      (abs_le.mp (show |b - x| ≤ _ from hb)).2]
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    rw [show price d = _ from funext (price_eq hd)]
    convert! ((Normal.call_deriv _).comp t ((hasDerivAt_id' t).div_const d)).const_mul d using 1
    field_simp
  · rintro t ⟨tl,tr⟩
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Normal.tail_pos _)]
    rw [show t/d = (m.peak^2+(s+(t-x)/u))/m.peak by
      dsimp [x,d,strike]
      have := m.peak_pos
      field_simp
      ring, ← m.leafTail_eq_normal]
    apply h.band_upper
    rw [abs_div, abs_of_pos hu, div_le_iff₀ hu, abs_le]
    constructor <;> linarith only [tl,tr]

lemma bill {d a : ℝ} (hd : 0 ≤ d)
    (he : |d^2 - (late m H - early m H)^2 * m.peak^2| ≤ m.M^(-1.9:ℝ)*H^2)
    (ha : |a| ≤ 2*jig m H) :
    |price d (strike m s*(late m H - early m H) - a) - due m s H| ≤
      10*jig m H*weight m s := by
  let t := late m H - early m H
  let u := d / m.peak
  have e : d = m.peak*u := (mul_div_cancel₀ d m.peak_pos.ne').symm
  rw [e, mul_pow, mul_comm (m.peak^2), ← sub_mul, sq_sub_sq, abs_mul, abs_mul] at he
  have hu := div_nonneg hd m.peak_pos.le
  have c : |u-t| ≤ (m.M^10)⁻¹*H := by
    growth unfold [early, late] [h.data,hu,he]
  have b : m.M^40*H ≤ u := by
    growth unfold [early, late] [h.data,c]
  have up : 0 < u := lt_of_lt_of_le (mul_pos (by positivity) h.height) b
  let z := strike m s*t - a
  have dz : |z - strike m s*u| ≤ 3*jig m H := by
    have : |strike m s*(u-t)| ≤ jig m H := by
      growth unfold [strike,jig] [h.data,c]
    dsimp [z]
    rw [abs_le] at ha this ⊢
    constructor <;> linarith only [ha.1,ha.2,this.1,this.2]
  rw [e]
  refine (abs_sub_le _ (u * price m.peak (strike m s)) _).trans ?_
  have cc : |u-t| ≤ jig m H := c.trans (by growth unfold [jig] [h.data])
  refine (add_le_add ((h.correlate up (dz.trans
    (by growth unfold [jig] [h.data,b]))).trans
    (mul_le_mul_of_nonneg_left dz (by positivity))) (show _ ≤ jig m H * (4 * weight m s) from
    ?_)).trans (by linarith only)
  rw [due, ← sub_mul, abs_mul]
  exact mul_le_mul cc h.fee (abs_nonneg _) h.jig_pos.le

end OAI.NumberTheory.Langlands.LatticeModifications.Crop.Regime
