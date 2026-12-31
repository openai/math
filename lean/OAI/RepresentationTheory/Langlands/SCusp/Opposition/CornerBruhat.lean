module

public import OAI.RepresentationTheory.Langlands.SCusp.Opposition.CornerSplit

/-!
# Bruhat step in opposition

Take a vector violating opposition at a cut. Investigate nonzero
terms obtained by acting on it by a transvection in the upper rectangle
and then averaging over the lower rectangle. The split step forces
the transvection parameter to be right-invertible (assuming opposition
inductively at smaller cuts). Yet an invertible parameter cannot yield
a nonzero term, by a Bruhat identity.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Opposition

open Module

variable {R V : Type} [Ring R] [AddCommGroup V] [Module ℂ V]
variable {e f p q x y z : R} (π : Rˣ →* End ℂ V)

lemma right_split (h : Cut e f) (hx : InRect e f x) (hy : InRect f e y)
    (hi : x*y*x=x) : Split e f (x*y) (e-x*y) := by
  have hp := hx.mul hy
  have he : x*y*(x*y) = x*y := by rw [← mul_assoc, hi]
  exact ⟨h, ⟨he, by rw [sub_mul, mul_sub, mul_sub, h.ee, hp.l, hp.r, he, sub_self, sub_zero],
    by rw [mul_sub, hp.r, he, sub_self],
    by rw [sub_mul, hp.l, he, sub_self]⟩, by abel⟩

lemma act_swap (h : Cut e f) (hx : InRect e f x) (hy : InRect f e y)
    (hl : x*y=e) (hr : y*x=f) (hz : InRect e f z) (v) :
    act π x (act π (-y) (act π z v)) =
      act π (-(y*z*y)) (act π x (act π (-y) v)) := by
  let d := -(y*z*y)
  have hd : InRect f e d := ((hy.mul hz).mul hy).neg
  have he : trans x * trans (-y) * trans z = trans d * (trans x * trans (-y)) := Units.ext (by
    have ht : (trans x * trans (-y)).val = 1-y+x-e := by
      rw [Units.val_mul, trans_val (hx.sq h), trans_val (hy.neg.sq h.swap), add_mul,
        one_mul, mul_add, mul_one, mul_neg, hl]
      abel
    have hleft : (1-y+x-e)*z = -(y*z) := by
      rw [sub_mul, add_mul, sub_mul, hz.l, one_mul, hx.orth hz h.fe]; abel
    have hright : d*(1-y+x-e) = -(y*z) := by
      rw [mul_sub, mul_add, mul_sub, hd.r, mul_one, hd.orth hy h.ef, sub_zero,
        add_sub_cancel_left]
      rw [show d = -(y*z*y) from rfl, neg_mul, mul_assoc (y*z), hr, mul_assoc y, hz.r]
    rw [Units.val_mul (trans d), Units.val_mul, ht, trans_val (hz.sq h),
      trans_val (hd.sq h.swap), mul_add, hleft]
    conv_rhs => rw [add_mul, one_mul, hright]
    rw [mul_one])
  apply_fun π at he
  rw [map_mul, map_mul, map_mul, map_mul] at he
  exact DFunLike.congr_fun he v

variable [Finite R]

structure Witness (e f : R) (v : V) (x : R) : Prop where
  cut : Cut e f
  holds : Holds π f e v
  killed : avg π e f v = 0
  rect : InRect e f x
  ne : x ≠ 0
  term : avg π f e (act π x v) ≠ 0

variable {π} {v : V}

lemma exists_witness (h : Cut e f) (hv : Holds π f e v) (hz : avg π e f v = 0)
    (hn : v ≠ 0) : ∃ x, Witness π e f v x := by
  by_contra hn'
  have hz' := hz
  apply_fun avg π f e at hz
  rw [map_zero, avg_sum π e f, map_sum, Finset.sum_eq_single (0 : rect e f)] at hz
  · change avg π f e (act π 0 v) = 0 at hz
    simp [act_zero, hv.avg, count_ne, hn] at hz
  · intro x _ hx
    by_contra h'
    exact hn' ⟨x,h,hv,hz',in_rect x,fun he => hx (Subtype.ext he),h'⟩
  · simp

lemma Witness.impossible (w : Witness π e f v x) (hy : InRect f e y)
    (hl : x*y=e) (hr : y*x=f) : False := by
  let M := avg π f e * (act π x * act π (-y))
  have hm : M v = 0 := by
    refine zero_factor M (π := π) (e := e) (f := f) ?_ (by rw [w.killed,map_zero])
    intro z hz
    simp only [M, End.mul_apply]
    rw [act_swap _ w.cut w.rect hy hl hr hz, w.cut.swap.avg_act _ (((hy.mul hz).mul hy).neg)]
  apply w.term
  simp only [M, End.mul_apply, w.holds hy.neg] at hm
  exact hm

lemma Witness.right (w : Witness π e f v x)
    (ih : ∀ p, weight p < weight e → Cut p f → Inject π p f)
    (hy : InRect f e y) (hi : x*y*x=x) : x*y=e := by
  by_contra he
  have h := right_split w.cut w.rect hy hi
  have hp : x*y ≠ 0 := by
    intro hh
    rw [hh, zero_mul] at hi
    exact w.ne hi.symm
  have hq : e-x*y ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have hk := h.split_killed
    (ih _ (h.weight_lt hq) h.pf) (ih _ (h.swap.weight_lt hp) h.qf) w.holds w.killed
  apply w.term
  refine zero_factor (avg π f e * act π x) (π := π) (e := x*y) (f := e-x*y) ?_
    (by rw [hk,map_zero])
  intro z hz
  have ha := (hy.mul hz).right h.right
  have hxa : x * (y*z) = z := by rw [← mul_assoc, hz.l]
  have hax : y*z*x = 0 :=
    (hy.mul hz).orth_right (by rw [sub_mul, w.rect.l, hi, sub_self])
  have := act_comm π (w.rect.sq w.cut) (ha.sq w.cut.swap) hax v
  rw [hxa, w.holds ha] at this
  rw [End.mul_apply, End.mul_apply]
  conv_rhs => rw [this, w.cut.swap.avg_act _ ha]

end OAI.RepresentationTheory.Langlands.SCusp.Opposition
