module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Wave

/-!
# Slotwise print

Data type of the individual operation as read from the full incidence cycle.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  (z : r.Hot)

section
variable {l m : ℕ∞} (k : S.Fits m l)

def view : z.optic k ⟶ z.pier :=
  pb.fst .. ≫ uGear.core ..

lemma view_pb :
    IsPullback (z.view k) (pb.snd ..) z.inlet (r.streams k ≫ pi.π _ z) := by
  rw [r.streams_slot, ← z.study_voyage]
  exact (pb.isPullback ..).paste_horiz (uGear.core_isPullback ..)

lemma proj_square :
    (pb.fst r.flow (r.streams k) ≫ pi.π _ z) ≫ z.inlet =
      pb.snd .. ≫ r.streams k ≫ pi.π _ z :=
  congrArg (· ≫ pi.π _ z) (pb.condition r.flow (r.streams k))

def focus : r.basin k ⟶ z.optic k :=
  (z.view_pb k).lift _ _ (proj_square z k)

lemma focus_view : z.focus k ≫ z.view k = pb.fst .. ≫ pi.π _ z :=
  (z.view_pb k).lift_fst ..

lemma focus_base : z.focus k ≫ pb.snd .. = pb.snd .. :=
  (z.view_pb k).lift_snd ..

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]

structure Print {l m : ℕ} [NeZero l] (k : S.Fits m l)
    (y : CH (r.basin k))
    (c : Op (z.pane m)) : Prop where
  proper : BProper (z.focus k)
  degree : c.HasDegree 0
  matches_ [Good (S.atlas l)] :
    c.act (pb.isPullback ..) ((S.atlasOp l).eval (ptClass _)) =
      push (z.focus k) y

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
