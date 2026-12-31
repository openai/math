module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating a convex slope estimate at a vertical boundary
-/

namespace OAI.NumberTheory.Langlands.Price

open Set Filter MeasureTheory

/-- A chosen supporting slope at each positive point. -/
@[expose] public def SupportingSlope (f g : ℝ → ℝ) : Prop :=
  ∀ ⦃x y⦄, 0 < x → 0 < y → (y-x)*g x ≤ f y - f x

namespace SupportingSlope

variable {f g : ℝ → ℝ} (h : SupportingSlope f g)
include h

public theorem mono : MonotoneOn g (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
  linarith [h hx hy, h hy hx]

variable {a b : ℝ}

omit h in
private theorem pos (ha : 0 < a) (hab : a ≤ b) : uIcc a b ⊆ Ioi 0 := by
  rw [uIcc_of_le hab]
  exact fun _ hx => ha.trans_le hx.1

private theorem int (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
  (h.mono.mono (pos ha hab)).intervalIntegrable

private theorem ac (ha : 0 < a) (hab : a ≤ b) : AbsolutelyContinuousOnInterval f a b := by
  let K := |g a| + |g b|
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨K, by unfold K; positivity⟩)
  apply LipschitzOnWith.of_dist_le_mul
  have aux : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, f x - f y ≤ K * dist x y := by
    intro x hx y hy
    have hx0 := pos ha hab hx
    have ht := h hx0 (pos ha hab hy)
    rw [uIcc_of_le hab] at hx
    have hk : |g x| ≤ K := by
      rw [abs_le]
      constructor
      · refine le_trans ?_ (h.mono ha hx0 hx.1)
        dsimp [K]
        linarith [neg_le_abs (g a), abs_nonneg (g b)]
      · apply (h.mono hx0 (ha.trans_le hab) hx.2).trans
        exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [Real.dist_eq]
    calc
      _ ≤ g x * (x-y) := by linarith
      _ ≤ |g x| * |x-y| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ _ := by gcongr
  intro x hx y hy
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨aux x hx y hy, by rw [dist_comm]; exact aux y hy x hx⟩

private theorem integral (ha : 0 < a) (hab : a ≤ b) : ∫ x in a..b, g x = f b - f a := by
  have hc := h.ac ha hab
  rw [← hc.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hc.ae_differentiableAt] with x hd hx
  have hx' := uIoc_subset_uIcc hx
  have hx0 : 0 < x := pos ha hab hx'
  have hm : IsLocalMin (fun y => f y - y * g x) x := by
    filter_upwards [lt_mem_nhds hx0] with y hy
    linarith [h hx0 hy]
  have := hm.hasDerivAt_eq_zero ((hd hx').hasDerivAt.sub
    ((hasDerivAt_id' x).mul_const (g x)))
  linarith

omit h in
private theorem weight (ha : 0 < a) (hab : a ≤ b) (c : ℝ)
    (hc : c = (√b + √a)/2) :
    IntervalIntegrable (fun x => c / √x - 1) volume a b ∧
      ∫ x in a..b, c / √x - 1 = 0 := by
  have hi : ContinuousOn (fun x => c / √x - 1) (uIcc a b) :=
    (continuousOn_const.div continuousOn_id.sqrt
      (fun _ hx => (Real.sqrt_pos.mpr (pos ha hab hx)).ne')).sub continuousOn_const
  refine ⟨hi.intervalIntegrable, ?_⟩
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => (2*c)*√y - y) (c / √x - 1) x := by
    intro x hx
    have hx0 : 0 < x := pos ha hab hx
    rw [show c / √x = (2*c)*(1/(2*√x)) by field_simp]
    exact ((Real.hasDerivAt_sqrt hx0.ne').const_mul _).sub (hasDerivAt_id' x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable, hc]
  linarith [Real.sq_sqrt ha.le, Real.sq_sqrt (ha.le.trans hab)]

private theorem pointwise {x c d : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hd : x * d^2 ≤ g x) (k : ℝ) :
    2*k*c*d ≤ k^2 + g x + (k^2 + g (c^2))*(c/√x-1) := by
  have hs : 0 < √x := by positivity
  calc
    _ = (2*k*(√x*d))*(c/√x) := by field_simp
    _ ≤ (k^2 + g x)*(c/√x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hd' : (√x*d)^2 ≤ g x := by rw [mul_pow, Real.sq_sqrt hx.le]; exact hd
      linarith [sq_nonneg (k-√x*d)]
    _ = k^2 + g x + (k^2 + g x)*(c/√x-1) := by ring
    _ ≤ _ := by
      have hc' : 0 < c^2 := by positivity
      apply add_le_add le_rfl
      rcases le_total x (c^2) with hy | hy
      · apply mul_le_mul_of_nonneg_right (add_le_add le_rfl (h.mono hx hc' hy))
        rw [sub_nonneg, le_div_iff₀ hs, one_mul]
        simpa [Real.sqrt_sq hc.le] using Real.sqrt_le_sqrt hy
      · apply mul_le_mul_of_nonpos_right (add_le_add le_rfl (h.mono hc' hx hy))
        rw [sub_nonpos, div_le_iff₀ hs, one_mul]
        simpa [Real.sqrt_sq hc.le] using Real.sqrt_le_sqrt hy

open intervalIntegral in
private theorem dual {r d : ℝ → ℝ} (hr : SupportingSlope r d)
    (hd : ∀ x, 0 < x → x * (d x)^2 ≤ g x)
    (ha : 0 < a) (hab : a ≤ b) (k : ℝ) :
    k*(√b + √a)*(r b - r a) ≤ (b-a)*k^2 + (f b - f a) := by
  let c := (√b + √a)/2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hi, hw⟩ := weight ha hab c rfl
  calc
    _ = ∫ x in a..b, 2*k*c*d x := by
      rw [intervalIntegral.integral_const_mul, hr.integral ha hab]
      unfold c
      ring
    _ ≤ ∫ x in a..b, k^2+g x + (k^2 + g (c^2))*(c/√x-1) :=
      integral_mono_on hab ((hr.int ha hab).const_mul _)
        ((intervalIntegrable_const.add (h.int ha hab)).add (hi.const_mul _))
        (fun _ hx => h.pointwise (ha.trans_le hx.1) hc (hd _ (ha.trans_le hx.1)) k)
    _ = _ := by
      rw [integral_add (intervalIntegrable_const.add (h.int ha hab)) (hi.const_mul _),
        integral_add intervalIntegrable_const (h.int ha hab), h.integral ha hab,
        intervalIntegral.integral_const_mul, hw, intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero]

/-- The integrated speed estimate. Uses a dual form of Cauchy--Schwarz
and the opposition of the weight and the slope (combined pointwise). -/
public theorem speed_sq {r d : ℝ → ℝ} (hr : SupportingSlope r d)
    (hd : ∀ x, 0 < x → x * (d x)^2 ≤ g x)
    (ha : 0 < a) (hab : a ≤ b) :
    (r b - r a)^2 ≤ 4 * (f b - f a) * ((√b - √a)/(√b + √a)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hx : 0 < √b - √a := sub_pos.mpr (Real.sqrt_lt_sqrt ha.le hab)
  have hy : 0 < √b + √a := by positivity
  have hxy : b-a = (√b - √a)*(√b + √a) := by
    linarith [Real.sq_sqrt ha.le, Real.sq_sqrt (ha.trans hab).le]
  have hi := h.dual hr hd ha hab.le ((r b - r a)/(2*(√b - √a)))
  rw [hxy] at hi
  field_simp at hi ⊢
  linarith

public theorem secant {c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    (c-a)*(f b - f a) ≤ (b-a)*(f c - f a) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  linarith [mul_le_mul_of_nonneg_left (h hb ha) (sub_nonneg.mpr hbc),
    mul_le_mul_of_nonneg_left (h hb hc) (sub_nonneg.mpr hab)]

public theorem speed (hf : ∀ x, 0 < x → 0 ≤ f x) {r d : ℝ → ℝ} (hr : SupportingSlope r d)
    (hd : ∀ x, 0 < x → x * (d x)^2 ≤ f x * g x)
    (ha : 0 < a) (hab : a ≤ b) :
    |r b - r a| ≤ √(2 * (f b^2 - f a^2) * ((√b - √a)/(√b + √a))) := by
  have hsq : SupportingSlope (fun x => f x^2/2) (fun x => f x * g x) := by
    intro x y hx hy
    linarith [mul_le_mul_of_nonneg_left (h hx hy) (hf x hx), sq_nonneg (f y - f x)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, show 2 * (f b^2 - f a^2) = 4 * (f b^2/2 - f a^2/2) by ring]
  exact hsq.speed_sq hr hd ha hab

end SupportingSlope

end OAI.NumberTheory.Langlands.Price
