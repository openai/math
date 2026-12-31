module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallAngle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Comb

/-!
Total raw coordinate orientation. Always time first.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Ground

variable (G : Ground)

def lineMeadow : G.line ≅ G.meadow Unit where
  hom := ⟨fun x _ => x, fun _ _ => rfl⟩
  inv := ⟨fun x => x (), fun _ _ => rfl⟩

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]

def lineOp : Op (toPt G.line) :=
  G.chartOp _ G.lineMeadow.hom

/-- Time then coordinates. -/
def river {X : Space G.k} (α : Op (toPt X)) : Op (toPt (G.line ×ₛ X)) :=
  G.lineOp.thenAs (α.base (prod.isPullback ..).flip) (Subsingleton.elim ..)

def stream (ι : Type) : Op (toPt (G.line ×ₛ G.meadow ι)) :=
  G.river (G.meadowOp ι)

end Ground

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def Shape.strand (S : Shape R) (l : ℕ) [NeZero l] :
    Op (toPt (R.line ×ₛ S.atlas l)) :=
  R.river (S.atlasOp l)

variable {S : Shape R} {l : ℕ} [NeZero l]

def Shape.loomOp (S : Shape R) (l : ℕ) :
    Op (toPt ((R.line ×ₛ R.meadow S.Rung) ×ₛ R.meadow (S.Wing l))) :=
  (R.stream _).thenAs
    ((R.meadowOp _).base (prod.isPullback ..).flip) (Subsingleton.elim ..)

namespace Comb

variable {x : S.atlas l (baseAlg R.k)} (c : Comb x)

def aim : c.X ⟶ R.line ×ₛ R.meadow S.Rung := prod.lift c.time c.z

def cut : c.X ⟶ (R.line ×ₛ R.meadow S.Rung) ×ₛ R.meadow (S.Wing l) :=
  prod.lift c.aim c.W

/-- Coordinate map is open and normalized with respect to the
standard meadow product orientation. -/
structure Oriented : Prop where
  op : OpenImm c.cut
  compat :
    (S.strand l).thenAs (flatOp c.inc) (Subsingleton.elim .. : _ = toPt c.X) =
    (S.loomOp l).thenAs (flatOp c.cut) (Subsingleton.elim ..)

end Comb

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
