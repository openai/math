module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.OC.Incarnation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat

/-!
# Generic action in bounded categories

Adds no new data to ordinary coordinates: arrows remain the same, with
a witness that they are bounded. We may act by zero when no witness exists,
so the incarnation is completely determined (even on illegal inputs)
without needing to reference proofs of invariants on the ordinary coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.OC.Data

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {s : Scale} (d : Data s R) (W : Set R.Place) (F : LField)

abbrev boundObj (A : Wire s) : R.boundCat W := d.obj A

open Classical in
/-- Generic incarnation in the bounded category for a given set of places. -/
def act : Incarnation s (R.boundCat W) F where
  atom := d.atom
  map A B M := if h : Bundle.InBounds W (d.obj A) (d.obj B) (d.map A B M) then ⟨_, h⟩ else 0

/-- Hypothesis that the generic incarnation in the bounded category succeeds. -/
def Lands : Prop := ∀ ⦃A B : Wire s⦄ {M}, Mat.Admissible M →
  Bundle.InBounds W (d.obj A) (d.obj B) (d.map (F := F) A B M)

variable {d W F}

theorem act_eq {A B : Wire s} {M} {g : Mor (d.boundObj W A) (d.boundObj W B)}
    (e : d.map A B M = g.1) : (d.act W F).map A B M = g := by
  have h : Bundle.InBounds W (d.obj A) (d.obj B) (d.map A B M) := e.symm ▸ g.2
  dsimp only [act]
  erw [dite_eq_left h]
  exact Subtype.ext e

namespace Lands

theorem val (h : d.Lands W F) (A B : Wire s) {M} (hm : Mat.Admissible M) :
    ((d.act W F).map A B M).1 = d.map A B M := by
  dsimp only [act]
  erw [dite_eq_left (h hm)]

theorem val_eq (h : d.Lands W F) (A B : Wire s) {M}
    (hm : Mat.Admissible M) {g : Mor (d.boundObj W A) (d.boundObj W B)} :
    (d.act W F).map A B M = g ↔ d.map A B M = g.1 :=
  ⟨by rintro rfl; exact (h.val A B hm).symm, act_eq⟩

theorem budget (h : d.Lands W F) (q : d.Good F) (A B : Wire s) {M} {m : Divisor s F}
    (hm : Mat.Budget M m) :
    (d.obj A).Budget (d.obj B) ((d.act W F).map A B M).1 (d.twist m) := by
  rw [h.val A B ⟨_, hm⟩]
  exact q.budget hm

theorem incl (h : d.Lands W F) (q : d.Full) {E : LField} (i : F ≤ E) {A B} {M}
    (hm : Mat.Admissible M) :
    (d.act W E).map A B (M.map (LField.incl i)) = (d.act W F).map A B M := by
  apply act_eq
  rw [q.incl i hm, h.val A B hm]

theorem law (h : d.Lands W F) (q : d.Good F) : (d.act W F).Law Mat.Admissible where
  congr hm e := by
    symm
    apply act_eq
    rw [← q.congr hm e, h.val _ _ hm]
  id A := act_eq (q.id A)
  seq hm hn := by
    apply act_eq
    rw [q.seq hm hn, ← h.val _ _ hm, ← h.val _ _ hn]
    rfl
  add hm hn := by
    apply act_eq
    rw [q.add hm hn, ← h.val _ _ hm, ← h.val _ _ hn]
    rfl
  tensor hm hn := by
    apply act_eq
    rw [q.tensor hm hn, ← h.val _ _ hm, ← h.val _ _ hn]
    rfl
  braid A B := act_eq (q.braid A B)
  assoc A B C := act_eq (q.assoc A B C)
  lUnit A := act_eq (q.lUnit A)
  rUnit A := act_eq (q.rUnit A)

end Lands
end OAI.NumberTheory.Langlands.OC.Data

