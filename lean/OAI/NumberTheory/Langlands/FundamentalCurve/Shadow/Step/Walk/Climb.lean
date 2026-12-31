module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Integrating a product lower bound for increasing right derivatives

A variant of Chebyshev's inequality to control evaluated rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

open Set

structure Walk where
  val : ℝ → ℝ
  rate : ℝ → ℝ
  zero : val 0 = 0
  cont : Continuous val
  deriv {x} : 0 ≤ x → HasDerivWithinAt val (rate x) (Ioi x) x

namespace Walk

variable (p q r : Walk)

private def plus : Walk where
  val x := p.val x + q.val x
  rate x := p.rate x + q.rate x
  zero := by rw [p.zero,q.zero,add_zero]
  cont := p.cont.add q.cont
  deriv h := (p.deriv h).add (q.deriv h)

private def mul (t : ℝ) : Walk where
  val x := p.val x * t
  rate x := p.rate x * t
  zero := by rw [p.zero,zero_mul]
  cont := p.cont.mul continuous_const
  deriv h := (p.deriv h).mul_const _

private def line (a : ℝ) : Walk where
  val x := x * a
  rate _ := a
  zero := zero_mul _
  cont := continuous_id.mul continuous_const
  deriv := by
    intro x _
    simpa using (hasDerivWithinAt_id x (Ioi x)).mul_const a


private def dilation {t : ℝ} (ht : 0 < t) : Walk where
  val x := p.val (x * t) / t
  rate x := p.rate (x * t)
  zero := by rw [zero_mul,p.zero,zero_div]
  cont := (p.cont.comp (continuous_id.mul continuous_const)).div_const _
  deriv := by
    intro x hx
    have g : MapsTo (line t).val (Ioi x) (Ioi (x*t)) :=
      fun _ hy => mul_lt_mul_of_pos_right hy ht
    have h := ((p.deriv (mul_nonneg hx ht.le)).comp x ((line t).deriv hx) g).div_const t
    simpa [line,Function.comp,ht.ne'] using h

def Rising : Prop := MonotoneOn p.rate (Ici 0)

private theorem dil_rising (up : p.Rising) {t : ℝ} (ht : 0 < t) :
    (p.dilation ht).Rising := fun _ hx _ hy h =>
  up (mul_nonneg hx ht.le) (mul_nonneg hy ht.le) (mul_le_mul_of_nonneg_right h ht.le)

theorem endpoint (h : ∀ x : ℝ, 0 ≤ x → p.rate x ≤ q.rate x) : p.val 1 ≤ q.val 1 :=
  image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    p.cont.continuousOn (fun _ hx => (p.deriv hx.1).Ici_of_Ioi)
    (by rw [p.zero,q.zero]) q.cont.continuousOn (fun _ hx => (q.deriv hx.1).Ici_of_Ioi)
    (fun _ hx => h _ hx.1) ⟨zero_le_one,le_rfl⟩

theorem avg_mono (up : p.Rising) {s t} (hs : 0 < s) (h : s ≤ t) :
    p.val s / s ≤ p.val t / t := by
  have ht := hs.trans_le h

  simpa [dilation] using endpoint (p.dilation hs) (p.dilation ht) (fun _ hx =>
    up (mul_nonneg hx hs.le) (mul_nonneg hx ht.le) (mul_le_mul_of_nonneg_left h hx))

theorem rate_zero_le (up : p.Rising) {s} (hs : 0 < s) :
    p.rate 0 ≤ p.val s / s := by
  simpa [dilation,line] using endpoint (line (p.rate 0)) (p.dilation hs) (fun _ hx =>
    up self_mem_Ici (mul_nonneg hx hs.le) (mul_nonneg hx hs.le))

private theorem linear (a b c : ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → p.rate x * a + q.rate x * b ≤ r.rate x + c) :
    p.val 1 * a + q.val 1 * b ≤ r.val 1 + c := by
  simpa [plus,mul,line] using
    endpoint ((p.mul a).plus (q.mul b)) (r.plus (line c)) h

theorem endpoint_mul (hp : p.Rising) (hq : q.Rising)
    (h : ∀ x : ℝ, 0 ≤ x → p.rate x * q.rate x ≤ r.rate x) :
    p.val 1 * q.val 1 ≤ r.val 1 := by
  have symm (x) (hx : 0 ≤ x) (y) (hy : 0 ≤ y) :
      p.rate x * q.rate y + q.rate x * p.rate y ≤ r.rate x + r.rate y := by
    have d : 0 ≤ (p.rate y - p.rate x) * (q.rate y - q.rate x) := by
      rcases le_total x y with l|l
      · exact mul_nonneg (sub_nonneg.mpr (hp hx hy l)) (sub_nonneg.mpr (hq hx hy l))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hp hy hx l)) (sub_nonpos.mpr (hq hy hx l))
    linarith [h x hx,h y hy]
  have e (y) (hy : 0 ≤ y) :
      p.rate y * q.val 1 + q.rate y * p.val 1 ≤ r.rate y + r.val 1 := by
    linarith [linear p q r (q.rate y) (p.rate y) (r.rate y) (fun x hx => symm x hx y hy)]
  linarith [linear p q r _ _ _ e]

theorem avg_mul (hp : p.Rising) (hq : q.Rising)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → p.rate x * q.rate y ≤ r.rate (x+y))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    p.val s / s * (q.val t / t) ≤ r.val (s+t) / (s+t) := by
  simpa [dilation] using endpoint_mul (p.dilation hs) (q.dilation ht)
    (r.dilation (add_pos hs ht)) (p.dil_rising hp hs) (q.dil_rising hq ht)
    (fun x hx => by
      change _ ≤ r.rate _
      rw [mul_add]
      exact h _ _ (mul_nonneg hx hs.le) (mul_nonneg hx ht.le))

end Walk
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
