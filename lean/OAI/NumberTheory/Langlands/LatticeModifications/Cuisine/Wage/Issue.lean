module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Compare
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage.Stride

/-!
# Issue a renewal test from the booked grid

Finally, sprint terms turn into a renewal demand.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage

open PIT Supply Sleeve

variable {I : Type} {M : Machine I} {s : Station I} {v : Viewer M}
variable [Serre.Available.{0}] [s.U.CI]
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {w : Wage s.U v.lamp Z}
variable {post : Post M} {m : I → Marker}

lemma Seats.test (h : Seats s w) (floats : FloatsBox M s)
    (real : post.Real s) (reserve : post.Reserves s m)
    {u : Qty} {g : ℚ} (step : w.Stride u g)
    {n} {φ : Flight M n} (valid : φ.Valid s u) (first : φ.First s)
    (steps : ∀ j, ∀ᶠ i in s.U.f, (φ.Y j i).Steps)
    (pays : ∀ {x b A E c}, w.pose x b → 0 < c →
      Grid s.U post φ.f A m (rates x u) E c →
      w.Honors (φ.tour A E) (rates x u) (rates b g)) :
    w.Test s v u g φ m := by
  intro x b pose c pos
  obtain ⟨_,_,book⟩ := reserve valid first steps (h.white pose) pos.le
  exact ⟨_, book.placed real, (h.works_iff floats step valid pose (real book.starts)
    book.apart book.before (fun j => real (book.grid.slot j))).mpr
      (pays pose pos book.grid)⟩


variable {q : Spot w.recipe} {t : Station I} {r : Route M} {d : ℕ}

theorem SprintTerms.demand (terms : w.SprintTerms post q t r d)
    (h : Seats s w) (floats : FloatsBox M s)
    (real : post.Real s) (reserve : post.Reserves s m)
    (runway : w.Runway t r.pitch)
    (stock : WellStocked t.U t.K t.F) (e : AddRoom t s)
    (mat : w.Matches post q) :
    w.Demand s v r m := by
  intro u g pitch r many A spare
  obtain ⟨_, sprint, admit⟩ := terms u g pitch
  obtain ⟨φ,vt,vs,first,free,paid⟩ := e.flight sprint.stock stock
    (runway.support pitch) (runway.width pitch) (d+1) many spare
  have step : w.Stride u g := runway.stride pitch
  refine ⟨_,_,admit φ vt paid,free,h.test floats real reserve step vs first.1
    (by rw [← e.eqU]; exact paid.steps) ?_⟩
  intro x b _ _ _ pose _ grid
  exact (sprint.pays paid grid (step.spins pose)).honors h grid
    (fun _ => step.repeat_pose pose _) real mat

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Wage
