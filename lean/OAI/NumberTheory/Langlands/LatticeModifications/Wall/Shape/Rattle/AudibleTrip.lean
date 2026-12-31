module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.JointsTrip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mark

/-!
# Joining matrices preserves trip in wall notation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : R.Alg} {x : S.atlas ⊤ A} {y : r.dst.atlas ⊤ A}

lemma Joins.trip (j : r.Joins 0 x y) (i) :
    S.trip x i = r.dst.trip y i := by
  unfold Shape.trip
  exact ((j i).map (R.jetRat A) fun _ => R.jetRat_tag_zero).trip (fun _ => rfl)

lemma Joins.mark_iff (j : r.Joins 0 x y) (i) (g : R.RatGauge A) :
    S.Mark x i g ↔ r.dst.Mark y i g := by
  rw [Mark,Mark,j.trip]

lemma Rivets.close_eq {u : S.Actor ⊤ A} {v : r.dst.Actor ⊤ A}
    (e : r.Rivets u v) (i) :
    Actor.close i u = Actor.close i v :=
  congrArg (Gauge.map (R.jetRat A)) (e.close i)


end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
