module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Abel
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Corners of a ring

Elementary algebra of rectangular corners. Used for the
finite opposition argument.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Opposition

open Module

variable {R : Type} [Ring R] {e p q f x y : R}

/-- Support in the rectangle from `f` to `e`, typically idempotents. -/
structure InRect (e f x : R) : Prop where
  l : e*x = x
  r : x*f = x

def rect (e f : R) : AddSubgroup R where
  carrier := {x | InRect e f x}
  zero_mem' := ⟨mul_zero _,zero_mul _⟩
  add_mem' hx hy :=
    ⟨by rw [mul_add, hx.l, hy.l], by rw [add_mul, hx.r, hy.r]⟩
  neg_mem' hx := ⟨by rw [mul_neg, hx.l], by rw [neg_mul, hx.r]⟩

structure Cut (e f : R) : Prop where
  ee : e*e=e
  ff : f*f=f
  ef : e*f=0
  fe : f*e=0

lemma Cut.swap (h : Cut e f) : Cut f e :=
  ⟨h.ff,h.ee,h.fe,h.ef⟩

lemma in_rect (x : rect e f) : InRect e f x := x.property

scoped instance [Finite R] (e f : R) : Fintype (rect e f) := Fintype.ofFinite _

namespace InRect

lemma zero : InRect e f 0 := (rect e f).zero_mem

lemma add (hx : InRect e f x) (hy : InRect e f y) : InRect e f (x+y) :=
  (rect e f).add_mem hx hy

lemma neg (hx : InRect e f x) : InRect e f (-x) :=
  (rect e f).neg_mem hx

lemma mul (hx : InRect e f x) (hy : InRect p q y) : InRect e q (x*y) :=
  ⟨by rw [← mul_assoc, hx.l], by rw [mul_assoc, hy.r]⟩

lemma left (hx : InRect p f x) (hp : InRect e e p) : InRect e f x := by
  simpa [hx.l] using hp.mul hx

lemma right (hx : InRect f p x) (hp : InRect e e p) : InRect f e x := by
  simpa [hx.r] using hx.mul hp

lemma orth_left (hy : InRect p q y) (h : x*p=0) : x*y=0 := by
  rw [← hy.l, ← mul_assoc, h, zero_mul]

lemma orth_right (hx : InRect e f x) (h : f*y=0) : x*y=0 := by
  rw [← hx.r, mul_assoc, h, mul_zero]

lemma orth (hx : InRect e f x) (hy : InRect p q y) (h : f*p=0) : x*y=0 :=
  hx.orth_right (hy.orth_left h)

lemma sq (hx : InRect e f x) (h : Cut e f) : x*x=0 := hx.orth hx h.fe

end InRect

/-- Decomposition of the left endpoint of a cut. -/
structure Split (e f p q : R) : Prop where
  cut : Cut e f
  inner : Cut p q
  sum : p+q=e

/-- Size for induction. -/
def weight (e : R) := Nat.card (rect e e)

namespace Split

lemma swap (h : Split e f p q) : Split e f q p :=
  ⟨h.cut, h.inner.swap, by rw [add_comm, h.sum]⟩

lemma left (h : Split e f p q) : InRect e e p := by
  rw [← h.sum]
  exact ⟨by rw [add_mul,h.inner.ee,h.inner.fe,add_zero],
    by rw [mul_add,h.inner.ee,h.inner.ef,add_zero]⟩

lemma right (h : Split e f p q) : InRect e e q := h.swap.left

lemma pf (h : Split e f p q) : Cut p f :=
  ⟨h.inner.ee, h.cut.ff, h.left.orth_right h.cut.ef, h.left.orth_left h.cut.fe⟩

lemma qf (h : Split e f p q) : Cut q f := h.swap.pf

lemma decomp (h : Split e f p q) (hx : InRect e f x) :
    ∃ a, InRect p f a ∧ ∃ b, InRect q f b ∧ x = a+b :=
  ⟨p*x, ⟨by rw [← mul_assoc,h.inner.ee], by rw [mul_assoc,hx.r]⟩,
    q*x, ⟨by rw [← mul_assoc,h.inner.ff], by rw [mul_assoc,hx.r]⟩,
    by rw [← add_mul, h.sum, hx.l]⟩

lemma weight_lt [Finite R] (h : Split e f p q) (hq : q ≠ 0) :
    weight p < weight e := by
  let i (x : rect p p) : rect e e := ⟨x, ((in_rect x).left h.left).right h.left⟩
  rw [weight, weight, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem i
    (fun _ _ he => Subtype.ext (congrArg (@Subtype.val R (· ∈ rect e e)) he)) (b := ⟨q,h.right⟩) ?_
  rintro ⟨x,hx⟩
  have he : x.val = q := congrArg (@Subtype.val R (· ∈ rect e e)) hx
  have := (in_rect x).l
  rw [he, h.inner.ef] at this
  exact hq this.symm

end Split

end OAI.RepresentationTheory.Langlands.SCusp.Opposition
