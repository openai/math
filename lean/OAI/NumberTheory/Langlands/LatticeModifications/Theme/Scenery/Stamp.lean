module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader

/-!
# Final stamp
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Filter

namespace Theme.Scenery
variable {I : Type} {U : UFrame I} {S : Theme I}
variable (s : S.Scenery) (x : S.Records)

@[instance_reducible]
def stamp (F : Face) : Stamp (s.machine x) where
  mark := x.mark F
  aux := s.payment x F

variable {s x}

theorem Valid.final (h : s.Valid U) {F : Face} {d : Deck U} (dx : x.decks d F) :
    (s.stamp x F).Final (x.station U F) := by
  have q := dx.finalMarker
  refine ⟨⟨⟨q.valid.mono (fun _ => And.right),
    q.valid.mono fun _ e => e.1.2.2⟩, ?_, q.roleSpare, ?_⟩,?_⟩
  · exact (q.valid.and (dx.growing.eventually (eventually_ge_atTop 5))).mono fun _ g => ⟨g.1.1,fun _ => g.2⟩
  · exact (h.payment dx).congr fun _ => mul_comm ..
  · exact fun _ a sp => q.later _ sp a.valid

end Theme.Scenery

end OAI.NumberTheory.Langlands.LatticeModifications
