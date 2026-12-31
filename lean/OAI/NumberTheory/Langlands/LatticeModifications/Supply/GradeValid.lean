module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-!
# Books of grades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open scoped Ac

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
variable (r : Graded N (α → ℤ))

omit [DecidableEq α] in
private theorem unit_cast (x : α → ℤ) (p : x = 0) :
    let u := castArrow rfl (congrArg r.v p.symm) r.unit.hom
    u.IsIso ∧ ∀ y,
      (∀ e : x + y = y, u ▷ₐ r.v y ≫ₐ r.mul e = (tLUnit _).hom) ∧
      (∀ e : y + x = y, r.v y ◁ₐ u ≫ₐ r.mul e = (tRUnit _).hom) := by
  subst x
  exact ⟨r.unit.hom_isIso, fun y => ⟨fun _ => r.lunit y,fun _ => r.runit y⟩⟩

lemma grade_valid (F : Finset α) : r.book.Valid F where
  unit_iso := (unit_cast r _ deg_empty).1
  assoc a b c d _ := by
    simp only [Graded.book,dite_eq_left a.add,dite_eq_left b.add,dite_eq_left c.add,dite_eq_left d.add]
    exact r.assoc ..
  braid {A B C} xy _ := by
    have w : deg B + deg A = deg C := (add_comm ..).trans xy.add
    simp only [Graded.book,dite_eq_left xy.add,dite_eq_left w]
    exact r.braid ..
  lunit {A} _ := by
    have e : deg ∅ + deg A = deg A := by rw [deg_empty,zero_add]
    simp only [Graded.book,dite_eq_left e]
    exact ((unit_cast r _ deg_empty).2 _).1 e
  runit {A} _ := by
    have e : deg A + deg ∅ = deg A := by rw [deg_empty,add_zero]
    simp only [Graded.book,dite_eq_left e]
    exact ((unit_cast r _ deg_empty).2 _).2 e

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
