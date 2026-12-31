module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Lathe
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Coupon

/-!
# The seed coupon

One shifted grid of groups per tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed
open Pin Rates Lathe

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {x : Chip} {m : Micro} {L : Lathe c x m}
  {u : ℝ} {T : Type}

structure Turntable (L : Lathe c x m) (u : ℝ) (T : Type) where
  loss : T → ℝ
  roll : ∀ t, Gingham L.v L.a (loss t) L.pace
  hu : 0 < u

namespace Turntable
variable (B : Turntable L u T)

abbrev Group := Σ t, ↥(B.roll t).slopes

abbrev k (g : B.Group) := g.2.val

abbrev focus (g) := L.focus (B.k g)

abbrev rent (g h) := B.k g ⬝ᵥ B.focus h

lemma mem g : B.k g ∈ L.field := ((B.roll _).mem _ g.2.property).1

lemma low g : B.loss g.1 ≤ L.v ⬝ᵥ B.k g := ((B.roll _).mem _ g.2.property).2

open scoped Classical

def coupon : Coupon B.Group where
  step := u * jump m
  down g := u * (L.top - (L.ask (B.k g) + jump m))
  fee g h := u * (if g.1 = h.1 then max (B.rent g h - pad m) 0 else L.top)
  step_pos := mul_pos B.hu (jump_pos _)
  down_nn _ := mul_nonneg B.hu.le (sub_nonneg.mpr ((L.ask_le _).trans L.high))
  fee_nn _ _ := mul_nonneg B.hu.le (by split; exact le_max_right ..; exact L.bound.pos.le)

lemma reach (g) : u * L.top - u * L.b ≤ B.coupon.down g := by
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (L.ask_le _) _) B.hu.le

lemma fee {g h : B.Group} (e : g.1 = h.1) :
    B.coupon.fee g h = max (u * (B.rent g h - pad m)) 0 := by
  simp only [coupon,ite_eq_left e,mul_max_of_nonneg _ _ B.hu.le,mul_zero]

lemma foreign {g h : B.Group} (e : g.1 ≠ h.1) :
    B.coupon.fee g h = u * L.top := by simp [coupon,e]

/-- Shift over own raw worker rent at the target. -/
abbrev excess (g) := L.ask (B.k g) - B.rent g g

lemma mute {g h : B.Group} (e : g.1 = h.1) :
    u * L.top - B.coupon.mute g h ≤
      u * (B.excess g + hinge L.d (B.focus g) (B.focus h) + pad m) := by
  rw [Coupon.mute,Coupon.plus,B.fee e]
  grw [← le_max_left]
  simp only [coupon]
  split
  · rename_i he; subst h; rw [hinge_self]; unfold excess; exact le_of_eq (by ring)
  · rename_i ne
    have hit : jump m ≤ L.ask (B.k g) - L.ask (B.k h) + (B.rent g h - B.rent g g)
        + hinge L.d (B.focus g) (B.focus h) := by
      obtain ⟨t,w⟩ := g
      obtain ⟨s,v⟩ := h
      obtain rfl : t = s := e
      refine L.sword ?_ ((B.roll _).sep _ v.property _ w.property)
      intro eq
      exact ne (congrArg _ (Subtype.ext eq.symm))
    unfold excess
    linarith only [mul_le_mul_of_nonneg_left hit B.hu.le]

lemma dead {g h : B.Group} (e : g.1 ≠ h.1) : u * L.top - B.coupon.mute g h ≤ 0 := by
  have ne : g ≠ h := fun he => e (congrArg _ he)
  rw [Coupon.mute,Coupon.plus,B.foreign e,ite_eq_right ne,add_zero]
  exact sub_nonpos.mpr (le_add_of_nonneg_right (B.coupon.down_nn _))

lemma live (g) :
    u * (B.excess g + jump m) ≤ u * L.top - B.coupon.plus g g := by
  have rent_nn : 0 ≤ B.rent g g :=
    dotProduct_nonneg_of_nonneg (B.mem _).1 (L.focus_nonneg (B.mem _))
  have fee_hi : B.coupon.fee g g ≤ u * B.rent g g := by
    rw [B.fee rfl]
    exact max_le (mul_le_mul_of_nonneg_left (sub_le_self _ (pad_pos m).le) B.hu.le)
      (mul_nonneg B.hu.le rent_nn)
  rw [Coupon.plus]
  grw [fee_hi]
  simp only [coupon,excess]
  exact le_of_eq (by ring)

/-- Choose a single rebate for scanner pricing this packet. -/
def rebate (g) (intercept : ℝ) := intercept - u * (B.excess g + 4 * pad m)

def lift : ℝ := (1-notch m)*B.coupon.step

lemma lift_pos : 0 < B.lift :=
  mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ m.lg_gt)) B.coupon.step_pos

lemma lift_le : B.lift ≤ u * L.top :=
  (mul_le_of_le_one_left B.coupon.step_pos.le (sub_le_self _ (notch_pos m).le)).trans
    (mul_le_mul_of_nonneg_left L.jump_le B.hu.le)

variable {X : Type*} [MetricSpace X] {o b : X} {i : ℝ} {g h : B.Group}

include B
lemma sale (hs : dist o b ≤ u / (m.M * m.lg^100)) {score} (hq : |score| ≤ m.shoe) :
    SaleOK m u (u * L.top) score o b := by
  refine ⟨B.hu,mul_pos B.hu L.bound.pos,?_,?_,?_⟩ <;>
    growth [L.hm,L.bound,B.hu,hq,hs]

lemma live_here (hi : i ≤ u/m.lg) (hs : dist o b ≤ u / (m.M * m.lg^100))
    (g) (ξ : Tits X) :
    SaleLive m u ξ o b b (B.rebate g i) := by
  left
  rw [rebate,neg_sub,le_sub_iff_add_le]
  have he : (L.b - L.a)/4 ≤ B.excess g := L.offset (B.mem g)
  growth unfold [saleSlack,Micro.peak,Micro.nu,pad] [L.hm,B.hu,L.hb,he,hi,hs]

/-- Raw scanner price needed on competitors (only the current
tile is tested). -/
def Should (o b : X) (i : ℝ) (g h : B.Group) (ξ : Tits X) : Prop :=
  g.1 = h.1 → Price True (u/m.M)
    (i + u * hinge L.d (B.focus g) (B.focus h)) (beta ξ o b)

lemma quiet {ξ} (hq : B.Should o b i g h ξ) :
    SaleLow m u (u * L.top) ξ o b (B.rebate g i)
      (u * L.top - B.coupon.mute g h) := by
  by_cases e : g.1 = h.1
  · apply saleLow
    have t : saleSlack m u + u/m.M ≤ 3 * u * pad m := by
      growth unfold [saleSlack,pad] [L.hm,B.hu]
    unfold rebate
    linarith only [t,(hq e).lo,B.mute e]
  · exact .inl (B.dead e)

lemma loud {ξ} (hq : B.Should o b i g g ξ) :
    beta ξ o b - B.rebate g i + saleSlack m u + B.lift ≤
      min (u * L.top - B.coupon.plus g g) (u * L.top) := by
  rw [min_eq_left (sub_le_self _ (B.coupon.plus_nn ..))]
  refine le_trans ?_ (B.live g)
  have t := (hq rfl).hi trivial
  rw [hinge_self] at t
  have e : saleSlack m u + u/m.M + u * (4 * pad m) ≤ notch m * (u * jump m) := by
    growth unfold [saleSlack,pad,jump,notch] [L.hm,B.hu]
  simp only [lift,coupon,rebate]
  linarith only [t,e]

end Turntable
end OAI.NumberTheory.Langlands.LatticeModifications.Seed
