module

public import OAI.NumberTheory.Langlands.TriCat.Stable
public import Mathlib.CategoryTheory.Retract
import OAI.NumberTheory.Langlands.TriCat.StableOrth

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat


/-!
Thick predicates and thick closure.
-/

open CategoryTheory Limits

variable {C D : TriCat}

/-- Stable class closed under retracts. -/
structure Thick (C : TriCat) (p : C → Prop) : Prop extends C.Stable p where
  retract {X Y} : Retract X Y → p Y → p X

theorem thick_zero (C : TriCat) : C.Thick IsZero where
  toStable := C.stable_zero
  retract {X Y} r h := by
    rw [IsZero.iff_id_eq_zero,← r.retract,h.eq_of_src r.r 0,comp_zero]

theorem thick_forall {ι : Sort*} {p : ι → C → Prop} (h : ∀ i, C.Thick (p i)) :
    C.Thick (fun X => ∀ i, p i X) where
  toStable := stable_forall (fun i => (h i).toStable)
  retract r y i := (h i).retract r (y i)

variable {p q : C → Prop}

theorem Thick.comap (h : C.Thick p) {F : D ⥤ C} (hf : Exact F) :
    D.Thick (fun X => p (F.obj X)) where
  toStable := h.toStable.comap hf
  retract r := h.retract (r.map F)

/-- The least thick class containing an object predicate. -/
def thick (C : TriCat) (p : C → Prop) (X : C) : Prop :=
  ∀ q : C → Prop, C.Thick q → p ≤ q → q X

theorem thick_isThick (C : TriCat) (p : C → Prop) : C.Thick (C.thick p) :=
  thick_forall (fun _ => thick_forall (fun h => thick_forall (fun _ => h)))

theorem le_thick (C : TriCat) (p : C → Prop) : p ≤ C.thick p :=
  fun X px _ _ h => h X px

theorem Thick.thick_le (h : C.Thick q) (e : p ≤ q) : C.thick p ≤ q :=
  fun _ hx => hx q h e

theorem thick_mono (e : p ≤ q) : C.thick p ≤ C.thick q :=
  (C.thick_isThick q).thick_le (le_trans e (C.le_thick q))

theorem Thick.thick_eq (h : C.Thick p) : C.thick p = p :=
  le_antisymm (h.thick_le le_rfl) (C.le_thick p)

theorem thick_map {q : D → Prop} {F : C ⥤ D} (hf : Exact F)
    (e : ∀ X, p X → D.thick q (F.obj X)) :
    ∀ X, C.thick p X → D.thick q (F.obj X) :=
  ((D.thick_isThick q).comap hf).thick_le e

theorem thick_kills {F : C ⥤ D} (hf : Exact F)
    (e : ∀ X, p X → IsZero (F.obj X)) :
    ∀ X, C.thick p X → IsZero (F.obj X) :=
  (D.thick_zero.comap hf).thick_le e

end OAI.NumberTheory.Langlands.TriCat
