module

public import OAI.RepresentationTheory.Langlands.SCusp.Opposition.CornerBruhat

/-!
# Finite opposition

For orthogonal idempotents e,f in a finite von Neumann regular
ring and a representation of its unit group, the average over the
upper rectangle `1 + eRf` is injective on the invariants by the
lower rectangle `1 + fRe`. Here "average" can be a plain sum.

Induct simultaneously for the ring and its opposite, on corner sizes.
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Opposition

open Module

open MulOpposite

variable {R V : Type} [Ring R] [AddCommGroup V] [Module ℂ V]
variable {e f p q x y z : R} (π : Rˣ →* End ℂ V)

def Regular (R : Type) [Ring R] := ∀ x : R, ∃ y, x*y*x=x

lemma Regular.rect (hr : Regular R) (h : Cut e f) (hx : InRect e f x) :
    ∃ y, InRect f e y ∧ x*y*x=x := by
  obtain ⟨y,hy⟩ := hr x
  exact ⟨f*(y*e), ⟨by rw [← mul_assoc, h.ff], by rw [mul_assoc, mul_assoc, h.ee]⟩,
    by rw [← mul_assoc x f, hx.r, ← mul_assoc x y, mul_assoc, hx.l, hy]⟩

lemma Regular.opp (hr : Regular R) : Regular Rᵐᵒᵖ := by
  intro x
  obtain ⟨y,hy⟩ := hr x.unop
  exact ⟨op y, unop_injective (by simpa [← mul_assoc] using hy)⟩

lemma Cut.opp (h : Cut e f) : Cut (op f) (op e) :=
  ⟨congrArg op h.ff, congrArg op h.ee, congrArg op h.ef, congrArg op h.fe⟩

lemma InRect.opp (hx : InRect e f x) : InRect (op f) (op e) (op x) :=
  ⟨congrArg op hx.r, congrArg op hx.l⟩

def rectOp (e f : R) : rect e f ≃ rect (op f) (op e) where
  toFun x := ⟨op (-x.val), (in_rect x).neg.opp⟩
  invFun x := ⟨(-x.val).unop, ⟨congrArg unop (in_rect x).neg.r, congrArg unop (in_rect x).neg.l⟩⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

lemma weight_opp (e : R) : weight (op e) = weight e :=
  (Nat.card_congr (rectOp e e)).symm

def unopUnit : (Rᵐᵒᵖ)ˣ →* Rˣ where
  toFun x := ⟨(x⁻¹).val.unop, x.val.unop, by rw [← unop_mul]; simp,
    by rw [← unop_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp)

def oppRep := π.comp unopUnit

lemma act_opp (hx : x*x=0) :
    act (oppRep π) (op (-x)) = act π x := by
  change π _ = π _
  congr 1
  apply Units.ext
  have hx' : op (-x)*op (-x)=0 := by rw [← op_mul, neg_mul_neg, hx, op_zero]
  change ((trans (op (-x)))⁻¹).val.unop = _
  rw [trans_inv hx', trans_val hx]
  simp

variable [Finite R]

local instance {α : Type} [Finite α] : Finite αᵐᵒᵖ := Finite.of_injective unop unop_injective

lemma avg_opp (h : Cut e f) :
    avg (oppRep π) (op f) (op e) = avg π e f :=
  (Fintype.sum_equiv (rectOp e f) _ _ fun x => (act_opp π ((in_rect x).sq h)).symm).symm

variable {π} {v : V}

lemma Witness.opp (w : Witness π e f v x) :
    Witness (oppRep π) (op f) (op e) v (op (-x)) where
  cut := w.cut.opp
  holds := by
    intro y hy
    obtain ⟨z,hz⟩ := (rectOp f e).surjective ⟨y,hy⟩
    have he : op (-z.val) = y := congrArg Subtype.val hz
    rw [← he, act_opp π ((in_rect z).sq w.cut.swap), w.holds (in_rect z)]
  killed := by rw [avg_opp _ w.cut, w.killed]
  rect := w.rect.neg.opp
  ne := by simpa using w.ne
  term := by rw [avg_opp _ w.cut.swap, act_opp π (w.rect.sq w.cut)]; exact w.term

lemma inject_weight (n : ℕ) :
    ∀ {R : Type} [Ring R] [Finite R], Regular R →
    ∀ (π : Rˣ →* End ℂ V) {e f}, Cut e f → weight e + weight f = n → Inject π e f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R _ _ hr π e f h hw v hv hz
    by_contra hn
    obtain ⟨x,w⟩ := exists_witness h hv hz hn
    obtain ⟨y,hy,hi⟩ := hr.rect h w.rect
    have hl : x*y=e :=
      w.right (fun p hp hc => ih (weight p + weight f) (by omega) hr π hc rfl) hy hi
    have hh : op (-x)*op (-y)=op f :=
      w.opp.right
        (fun p hp hc => ih (weight p + weight (op e))
          (by rw [weight_opp] at hp ⊢; omega)
          hr.opp (oppRep π) hc rfl)
        hy.neg.opp (by rw [← op_mul, ← op_mul, neg_mul_neg, neg_mul, ← mul_assoc, hi])
    exact w.impossible hy hl (by simpa using congrArg unop hh)

theorem inject (hr : Regular R) (h : Cut e f) : Inject π e f :=
  inject_weight _ hr π h rfl

end OAI.RepresentationTheory.Langlands.SCusp.Opposition
