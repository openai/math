module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Streak
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints

/-! # Sweep criteria -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG Collapse Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  (A : Scene L) (m : Seal.Mode)

/-- Seed shift instructions: a ray of representations. -/
abbrev Score :=
  Ray (A.seed.Rep (A.sec m).C.Obj)

/-- A shift with real price velocity v playing given seed instructions.
No specific framing at zero. -/
def Plays (v : ι → ℝ) (x : Score A m) (S : Streak (A.sec m).C) : Prop :=
  Runs (A.sec m) S v ∧ (S.on (A.gen m)).Tracks x

variable (W : Venue M) (p : Route ι κ) (P : (A.sec m).C ⟶ W.C)

/-- The requested instructions are respected in the target along an
entering route. -/
structure Relay (v : ι → ℝ) (x : Score A m) (T : Streak W.C) : Prop where
  finite_left : Finite ι
  finite_right : Finite κ
  enters : p.Enters L M
  passport : ∃ r, (A.sec m).Passport W p r P
  ready : A.Ready
  tiny : A.Tiny m
  seated : W.Seated m
  source : ∃ b, (A.sec m).P.Bench b
  target : ∃ b, W.P.Bench b
  runs : Runs W T (p.vec v)
  tracks : (x.post P.h).Tracks (T.on ((A.gen m).post P.h))

/-- Streak lifting criterion on a given pair of venues:

* If there is a streak realizing the required instructions after P,
and the instructions at 0 are indeed by identity, the source admits
a streak realizing them.
* Whichever such source streak we use, its marking backs that of
the target streak.
-/
structure Stagehands : Prop where
  stage {v x T} :
    Relay A m W p P v x T →
    Nonempty (x.obj 0 ≅ A.gen m) →
    ∃ S, Plays A m v x S
  backs {v x S T u w} :
    Relay A m W p P v x T →
    Plays A m v x S →
    S.Hits u → T.Hits w →
    u.BacksMap w P

/-- Seam. -/
class PlayLaw : Prop where
  staff {ι κ : Type} {L : Lab ι} {M : Lab κ}
    (A : Scene L) (m) (W : Venue M) (p) (P) : Stagehands A m W p P

namespace Relay

variable [PlayLaw] {A m W p P} {v : ι → ℝ} {x : Score A m} {T : Streak W.C}

theorem stage (r : Relay A m W p P v x T) (z : Nonempty (x.obj 0 ≅ A.gen m)) :
    ∃ S, Plays A m v x S :=
  (PlayLaw.staff A m W p P).stage r z

theorem backs {S u w} (r : Relay A m W p P v x T)
    (b : Plays A m v x S) (e : S.Hits u) (f : T.Hits w) :
    u.BacksMap w P :=
  (PlayLaw.staff A m W p P).backs r b e f

end Relay
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
