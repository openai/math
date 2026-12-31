module

public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Descent of a price along a functor: two formal conditions suffice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat

variable {C D : TriCat.{0}}

/-- Exists a pullback price, making given functor a display, if
orthogonality and cut existence pull back. -/
theorem displayCriterion {F : C ⥤ D} (Q : Price D) (hex : Exact F)
    (orth : ∀ p (X Y : C), Q.High p (F.obj X) → Q.Low p (F.obj Y) → ∀ f : X ⟶ Y, f = 0)
    (cut : ∀ p (X : C), ∃ A B, Q.High p (F.obj A) ∧ Q.Low p (F.obj B) ∧ C.ext A X B) :
    ∃ P : Price C, P.Display Q F := by
  have det (X : C) (hz : IsZero (F.obj X)) : IsZero X := by
    exact (IsZero.iff_id_eq_zero _).mpr (orth 0 X X (Q.high_zero _ hz) (Q.low_zero _ hz) _)
  let P : Price C :=
    { High := fun p X => Q.High p (F.obj X)
      Low := fun p X => Q.Low p (F.obj X)
      high_iso := fun h e => Q.high_iso h (F.mapIso e)
      low_iso := fun h e => Q.low_iso h (F.mapIso e)
      high_susp := fun s => Q.high_susp (s.map hex)
      low_susp := fun s => Q.low_susp (s.map hex)
      orth := orth _ _ _
      high_mono := fun h => Q.high_mono h
      low_mono := fun h => Q.low_mono h
      exists_cut := cut
      bounded := fun X => Q.bounded (F.obj X)
      Z := fun X => Q.Z (F.obj X)
      add := fun e => Q.add (e.map hex)
      sector := fun hab hb h l hn => Q.sector hab hb h l (fun hz => hn (det _ hz)) }
  exact ⟨P, hex, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩

end OAI.NumberTheory.Langlands.Probe
