module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MarkerPiece.Root
public import OAI.NumberTheory.Langlands.AG.GD.Pixel
import OAI.NumberTheory.Langlands.AG.RedCore

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


namespace MarkerPiece
variable (p : MarkerPiece Y D)

lemma cover_core (x : p.space A) :
    ∃ y, p.space.map (core.proj R.p A) y = x := by
  refine ⟨p.of x.1 x.2, Subtype.ext ?_⟩
  change ((frames Y).map (core.map _ _) (p.of x.1 x.2).1 : RootPt Y _) = x.1
  rw [core.map_proj_self]
  exact p.root_of x.1 x.2

lemma reduced : Reduced p.space := by
  intro A x
  obtain ⟨y,rfl⟩ := p.cover_core x
  have := isReduced_of_pfrob_bij R.p (core R.p A)
  exact (p.space.red _).map _ ((mem_red_iff _).mpr (fun _ => trivial))

lemma selected (x : p.space.Pt) : ptMap p.map x ∈ p.s := by
  cases x with
  | point _ y q =>
    rw [ptMap_point]
    change point (Y.space.map _ y.1.pt) _ ∈ _
    rw [point_map]
    exact y.2.selected _

end MarkerPiece


def Reading.piece (r : Reading D O) (s : Y.gd.Pixel) (a : ℕ) (d : D.Stone) :
    MarkerPiece Y D :=
  ⟨r, s.set, a, d⟩

namespace Reading
variable (r : Reading D O) (s : Y.gd.Pixel) (a : ℕ) (d : D.Stone)

def slice : (r.piece s a d).space ⟶ s.space :=
  s.lift (MarkerPiece.reduced _) (r.piece s a d).selected

def sliceMap : (r.piece s a d).gd.Map s.gd (r.slice s a d) :=
  s.liftMap _ (MarkerPiece.mapGD _) _

end Reading

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
