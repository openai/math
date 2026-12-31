module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Micro.Giant
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Price geometry of one row

A ticket for a pin band (one row, row-time and raw beam units).
Uniformly thin error even for charges interpolated across knobs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Rates

variable (m : Micro) (u : ℝ)

/-- Error budget after interpolation. -/
def dull := u / m.M^60

/-- One-shot prices at a direction of interest. -/
structure Ticket (m : Micro) (u : ℝ) (J : Pin)
    (A : Type*) [Zero A] [MetricSpace A] where
  probe : Knob → A
  base : ℝ
  le : base ≤ m.lg ^ 101
  op : J.Open
  short {x} (hx : J.Fits x) : dist 0 (probe x) ≤ m.lg ^ 7 * x.h
  sq {x y} (hx : J.Fits x) (hy : J.Fits y) :
    |dist (probe x) (probe y) ^ 2 - J.sq base x y| ≤ (u / m.M^100)^2

/-- Mix two knobs. -/
def blend (x y : Knob) (t : ℝ) : Knob :=
  ⟨(1-t)*x.h+t*y.h, (1-t)*x.a+t*y.a, (1-t)*x.b+t*y.b⟩

variable {m u} {J : Pin} {A : Type*} [Zero A] [MetricSpace A]

lemma Fits.blend {x y} (hx : J.Fits x) (hy : J.Fits y) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : J.Fits (blend x y t) := by
  have ht' := sub_nonneg.mpr ht.2
  have ht := ht.1
  constructor <;> dsimp only [Pin.blend]
  · exact add_nonneg (mul_nonneg ht' hx.a_nonneg) (mul_nonneg ht hy.a_nonneg)
  · exact add_nonneg (mul_nonneg ht' hx.b_nonneg) (mul_nonneg ht hy.b_nonneg)
  · linear_combination (1-t) * hx.a_le + t * hy.a_le
  · linear_combination (1-t) * hx.b_le + t * hy.b_le
  · linear_combination (1-t) * hx.le + t * hy.le

lemma sq_blend_left (J : Pin) (b x y t) :
    J.sq b x (blend x y t) = t^2 * J.sq b x y := by
  unfold blend sq
  dsimp only
  ring

lemma sq_blend_right (J : Pin) (b x y t) :
    J.sq b y (blend x y t) = (1-t)^2 * J.sq b x y := by
  unfold blend sq
  dsimp only
  ring

namespace Ticket

variable (T : Ticket m u J A)

structure Heard (T : Ticket m u J A) (ξ : Tits A) (d : ℝ) (exact : Prop) : Prop where
  speed : dist ξ 0 ≤ m.M ^ 10
  price {x} (hx : J.Fits x) :
    Price exact (u / m.M^100) (J.bill T.base d x) (beta ξ 0 (T.probe x))

lemma zero : T.probe 0 = 0 := by
  have h := T.short T.op.fits_zero
  change _ ≤ _ * 0 at h
  rw [mul_zero] at h
  exact (dist_eq_zero.mp (h.antisymm dist_nonneg)).symm

variable [CAT0 A]

lemma interp_dist (hu : 0 < u) {x y} (hx : J.Fits x) (hy : J.Fits y)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    dist (interp (T.probe x) (T.probe y) t) (T.probe (blend x y t)) ≤ 2 * (u / m.M^100) := by
  have hb := hx.blend hy ht
  have gx := (abs_le.mp (T.sq hx hb)).2
  have gy := (abs_le.mp (T.sq hy hb)).2
  have g := (abs_le.mp (T.sq hx hy)).1
  rw [sq_blend_left] at gx
  rw [sq_blend_right] at gy
  have ht' := sub_nonneg.mpr ht.2
  have ht0 := ht.1
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  refine le_trans (dist_interp_sq_le _ _ _ ht.1 ht.2) ?_
  have sl : 0 ≤ (3-t*(1-t)) * (u / m.M^100)^2 :=
    mul_nonneg (by linarith [sq_nonneg (t-1/2)]) (sq_nonneg _)
  linear_combination (1-t) * gx + t * gy + t*(1-t) * g + sl

variable {T}

lemma Heard.interp_price (hm : m.Giant) (hu : 0 < u) {ξ d exact}
    (h : T.Heard ξ d exact) {x y} (hx : J.Fits x) (hy : J.Fits y)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Price exact (dull m u) (J.bill T.base d (blend x y t))
      (beta ξ 0 (interp (T.probe x) (T.probe y) t)) := by
  refine ((h.price (hx.blend hy ht)).trans (f := 2 * (u / m.M^100) * m.M^10) (.abs ?_)).mono ?_
  · rw [beta, beta, neg_sub_neg, Tits.busemann_sub]
    exact (ξ.abs_busemann ..).trans
      (mul_le_mul (T.interp_dist hu hx hy ht) h.speed dist_nonneg (by positivity))
  · growth unfold [dull] [hm,hu]

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
