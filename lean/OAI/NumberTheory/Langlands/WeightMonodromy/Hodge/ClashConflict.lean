module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Archive
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.CounterTrip
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.Cash

/-!
# Archived runs imply both clash exclusions

The strategy uses two-row tests in both cases,
and, in E, the common tripped point against all experiments at once.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

lemma Board.Sound.counters {B : Blocks p} {t : Run} {J} {ρ} {D : Board A B t J ρ}
    (s : D.Sound) : D.Counters where
  trip θ := D.trip θ s
  w := Board.w_counter s
  e := Board.e_counter s
  pack := s.pack

public theorem ClashAPI.of_archived (a : Arsenal) (r : Rules p A)
    (h : ∀ (B : Blocks p) (t : Run), a B t → Archived r B t) : ClashAPI a r :=
  Archive.clash a r h (fun s => s.wBound s.es.counters)
    (fun s => s.eBound s.ds.counters s.es.counters)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
