module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.OC.BudgetBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Single-field ordinary data: basic arrow API

For matrices budgeted by zero the axioms give integral lifts.
There are canonical integral comparison isomorphisms on wires
presenting the same space. Hence all wires evaluate to neutrals,
even if not assuming the ambient tensor slope axiom.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {F : LField} {d : Data s R} (h : d.Good F)
variable {A B C A' B' : Wire s}

section
variable {t : Divisor s F → R.Twist} (k : TwistLaw t)
include k

lemma TwistLaw.zero : t 0 = 0 := by simpa using (k.add 0 0).symm

lemma TwistLaw.neg (m) : t (-m) = - t m :=
  eq_neg_of_add_eq_zero_left (by rw [← k.add,neg_add_cancel,k.zero])

lemma TwistLaw.sub (m n) : t (m - n) = t m - t n := by
  rw [sub_eq_add_neg,k.add,k.neg,sub_eq_add_neg]

lemma TwistLaw.nonneg {m} (hm : 0 ≤ m) : 0 ≤ t m := k.zero ▸ k.mono hm

end

namespace Data.Good

include h

lemma zero (he : A.space.grade = B.space.grade) :
    d.map (F := F) A B 0 = 0 := by
  have z := (Mat.budget_zero he (0 : Divisor s F)).admissible
  simpa using (h.add (A := A) (B := B) z z).symm

lemma neg {M : Mat A.space B.space F} (hm : M.Admissible) :
    d.map A B (-M) = - d.map A B M := by
  apply eq_neg_of_add_eq_zero_left
  rw [← h.add hm.neg hm,neg_add_cancel,h.zero hm.grade]

lemma sub {M N : Mat A.space B.space F} (hm : M.Admissible) (hn : N.Admissible) :
    d.map A B (M - N) = d.map A B M - d.map A B N := by
  rw [sub_eq_add_neg,h.add hm hn.neg,h.neg hn,sub_eq_add_neg]

variable (A B C A' B')

lemma integral {M : Mat A.space B.space F} (hm : M.Budget 0) :
    (d.obj A).Integral (d.obj B) (d.map A B M) := by
  simpa only [h.twistLaw.zero,Arith.Bundle.budget_zero] using
    h.budget (A := A) (B := B) hm

def lift {M : Mat A.space B.space F} (hm : M.Budget 0) :
    Mor (d.obj A).obj (d.obj B).obj := (h.integral A B hm).lift

@[simp] lemma map_lift {M : Mat A.space B.space F} (hm : M.Budget 0) :
    (d.obj A).map (d.obj B) (h.lift A B hm) = d.map A B M :=
  (h.integral A B hm).map_lift

lemma lift_id : h.lift A A (Mat.budget_id F A.space) = aid _ := by
  apply (d.obj A).map_injective (d.obj A)
  rw [h.map_lift,h.id,Arith.Bundle.map_aid]

lemma lift_zero (he : A.space.grade = B.space.grade) :
    h.lift A B (Mat.budget_zero he _) = 0 := by
  apply (d.obj A).map_injective (d.obj B)
  rw [h.map_lift,h.zero he,Arith.Bundle.map_zero]

lemma lift_add {M N : Mat A.space B.space F} (hm : M.Budget 0) (hn : N.Budget 0) :
    h.lift A B hm + h.lift A B hn = h.lift A B (hm.add hn) := by
  apply (d.obj A).map_injective (d.obj B)
  rw [Arith.Bundle.map_add,h.map_lift,h.map_lift,h.map_lift,h.add hm.admissible hn.admissible]

lemma lift_seq {M : Mat A.space B.space F} {N : Mat B.space C.space F}
    (hm : M.Budget 0) (hn : N.Budget 0) :
    h.lift A B hm ≫ₐ h.lift B C hn =
      h.lift A C (M := M.seq N) (by simpa using hm.seq hn) := by
  apply (d.obj A).map_injective (d.obj C)
  rw [(d.obj A).map_seq (d.obj B),h.map_lift,h.map_lift,h.map_lift,
    h.seq (B := B) hm.admissible hn.admissible]

lemma lift_tensor {M : Mat A.space B.space F} {N : Mat A'.space B'.space F}
    (hm : M.Budget 0) (hn : N.Budget 0) :
    h.lift A B hm ⊗ₐ h.lift A' B' hn =
      h.lift (.pair A A') (.pair B B') (M := M.tensor N) (by simpa using hm.tensor hn) := by
  apply ((d.obj A).tensor (d.obj A')).map_injective ((d.obj B).tensor (d.obj B'))
  rw [Arith.Bundle.map_tensor,h.map_lift,h.map_lift]
  exact ((h.map_lift (.pair A A') (.pair B B') _).trans
    (h.tensor hm.admissible hn.admissible)).symm

lemma lift_congr {M N : Mat A.space B.space F} {hm : M.Budget 0} {hn : N.Budget 0}
    (he : ∀ᶠ i in s.U, M i = N i) :
    h.lift A B hm = h.lift A B hn := by
  apply (d.obj A).map_injective (d.obj B)
  rw [h.map_lift,h.map_lift,h.congr hm.admissible he]

lemma lift_eq {M N : Mat A.space B.space F} {hm : M.Budget 0} {hn : N.Budget 0}
    (he : M = N) : h.lift A B hm = h.lift A B hn := by subst he; rfl

/-- Comparison to the bundle evaluated as a single atom. -/
def compareLeaf : IsoA (d.obj A).obj (d.atom A.space).obj where
  hom := h.lift A (.leaf A.space) (Mat.budget_id F A.space)
  inv := h.lift (.leaf A.space) A (Mat.budget_id F A.space)
  hom_inv := by
    rw [lift_seq,← h.lift_id]
    apply h.lift_eq
    classical
    funext i
    simp [Mat.seq_apply,Mat.id_apply]
  inv_hom := by
    rw [lift_seq]
    refine Eq.trans ?_ (h.lift_id (.leaf A.space))
    apply h.lift_eq
    classical
    funext i
    simp [Mat.seq_apply,Mat.id_apply]

lemma obj_neutral : (d.obj A).Neutral :=
  (h.neutral A.space).of_iso (h.compareLeaf A)

end Data.Good
end OAI.NumberTheory.Langlands.OC
