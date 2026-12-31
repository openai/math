module

public import OAI.NumberTheory.Langlands.ArithSSQ

/-! # Spectating on strict subquotients -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} {X Y X' Y' : R.Bundle} (q : SSQ X Y) (Z : R.Bundle)

def right : SSQ (X.tensor Z) (Y.tensor Z) :=
  ⟨q.M.tensor Z, q.i ▷ₐ Z.obj, q.p ▷ₐ Z.obj,
    q.sat.whiskerRight _, (R.exact_right Z.obj).map_epic q.epic⟩

lemma right_obj :
    (q.right Z).obj = (R.exact_right Z.obj).sq q.obj :=
  ((R.exact_right Z.obj).sq_span ..).symm

lemma right_gen :
    (q.right Z).gen = (tRight_exact Z.gen).sq q.gen := by
  rw [gen, gen, AF.Exact.sq_span]
  simp only [right]
  apply Sq.span_congr <;> rw [Bundle.map_tensor, Bundle.map_aid] <;> rfl

lemma right_pull (U : Y.Cut) :
    (q.right Z).gen.pull ((tRight Z.gen).sub U) = (tRight Z.gen).sub (q.gen.pull U) := by
  rw [right_gen, (tRight_exact _).sub_sq_pull]

lemma right_hi :
    (q.right Z).gen.hi = (tRight Z.gen).sub q.gen.hi := by
  rw [right_gen, AF.Exact.sq_hi]

lemma right_lo :
    (q.right Z).gen.lo = (tRight Z.gen).sub q.gen.lo := by
  rw [right_gen, AF.Exact.sq_lo]

variable {q}

lemma _root_.OAI.NumberTheory.Langlands.Sq.Square.right {r : SSQ X' Y'} {f g} (h : q.obj.Square r.obj f g) :
    (q.right Z).obj.Square (r.right Z).obj (f ▷ₐ Z.obj) (g ▷ₐ Z.obj) := by
  rw [right_obj, right_obj]
  exact (R.exact_right _).square h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ
