module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotShift

/-!
# Aperture calculus before normalization
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard
open ArithmeticIntersections
open scoped Ac

variable {R : Arith} [R.Spot] {v : R.Place} {e : v.Eval}
  {A B C : R.Bundle} {a b : ℝ} {f : Mor A.gen B.gen}

def Opened (e : v.Eval) (A B : R.Bundle) (a : ℝ) (f : Mor A.gen B.gen) : Prop :=
  -↑a ≤ e.depth A B f

abbrev radius (e : v.Eval) (A B : R.Bundle) (a t : ℝ) (f : Mor A.gen B.gen) :=
  e.qShift A B f a t

namespace Opened

variable (h : Opened e A B a f)
include h

theorem seq {g : Mor B.gen C.gen} (k : Opened e B C b g) :
    Opened e A C (a+b) (f ≫ₐ g) := by
  unfold Opened
  rw [← EReal.coe_neg, neg_add, EReal.coe_add, EReal.coe_neg,EReal.coe_neg]
  exact (add_le_add h k).trans (e.spot.depth_seq ..)

omit [R.Spot] in
theorem depth : e.depth A B f ≠ ⊥ := by
  exact ne_bot_of_le_ne_bot (by rw [← EReal.coe_neg]; simp) h

theorem rat : A.Rat B f := e.spot.depth_rat h.depth

omit [R.Spot] in
theorem mono (i : a ≤ b) : Opened e A B b f :=
  le_trans (by rw [← EReal.coe_neg, ← EReal.coe_neg]; gcongr) h

theorem wr (pos : 0 < C.rank) :
    Opened e (A.tensor C) (B.tensor C) a (f ▷ₐ C.gen) := by
  unfold Opened
  rw [e.spot.depth_wr h.rat pos]
  exact h

end Opened

theorem opened_of_integral (h : A.Integral B f) : Opened e A B 0 f := by
  simpa [Opened] using e.spot.strict_iff.mp (e.spot.strict_integral h)

theorem opened_of_wr
    (r : (A.tensor C).Rat (B.tensor C) (f ▷ₐ C.gen) → A.Rat B f)
    (pos : 0 < C.rank)
    (h : Opened e (A.tensor C) (B.tensor C) a (f ▷ₐ C.gen)) :
    Opened e A B a f := by
  have hr := r h.rat
  unfold Opened at h
  rw [e.spot.depth_wr hr pos] at h
  exact h

section
variable {p : Mor A.gen B.gen} {q : Mor B.gen A.gen}
  (hp : Opened e A B 0 p) (hq : Opened e B A 0 q)
  {f : Mor A.gen A.gen}
include hp hq

theorem opened_u (h : Opened e A A a f) :
    Opened e B B a (q ≫ₐ f ≫ₐ p) := by
  simpa using hq.seq (h.seq hp)

theorem radius_u (h : Opened e A A a f) (t) :
    radius e B B a t (q ≫ₐ f ≫ₐ p) ≤ radius e A A a t f := by
  simpa using ((e.qShift_seq hq (h.seq hp) t).trans (min_le_right ..)).trans
    ((e.qShift_seq h hp t).trans (min_le_left ..))

variable (inv : p ≫ₐ q = aid _)
include inv

omit hp hq [R.Spot] in
private theorem back : p ≫ₐ (q ≫ₐ f ≫ₐ p) ≫ₐ q = f := by
  rw [Mor.seq_assoc, Mor.seq_assoc, inv, ← Mor.seq_assoc, inv]; simp

theorem opened_iff :
    Opened e B B a (q ≫ₐ f ≫ₐ p) ↔ Opened e A A a f :=
  ⟨fun h => by simpa only [back inv] using opened_u hq hp h, opened_u hp hq⟩

theorem radius_eq (h : Opened e A A a f) (t) :
    radius e B B a t (q ≫ₐ f ≫ₐ p) = radius e A A a t f :=
  le_antisymm (radius_u hp hq h t) (by
    simpa only [back inv] using radius_u hq hp (opened_u hp hq h) t)
end
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
