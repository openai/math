module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Recover
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Bill

/-!
# Wh: record arrows for horizontal scenes

P4 §99, P5 row. The arrow is into an arbitrary bare seed. We ask that at
the paid venue it reads as the relief arrow at that seed, at the specified
yaw, through a ticket.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Supply PIT Emission XP


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

/-- The paid version of a seed, with yaw. -/
abbrev atYaw (w : (x.scene U F m).seed.Obj) (y : ℚ) : (t.scene U F a m).seed.Obj :=
  (w.1,y)

def ease (w : (x.scene U F m).seed.Obj) {y : ℚ} (h : 0 ≤ y) :
    (t.scene U F a m).seed.edge (atYaw t U F a m w y) ((t.entrance U F a m).obj w) :=
  .vertical _ ⟨show 0 ≤ y - 0 from (sub_zero y).symm ▸ h⟩


/-- Record predicate. `c` and `z` are the sealing modes for the bare and paid
scenes, respectively. -/
def Wh (c z : Seal.Mode) (w : (x.scene U F m).seed.Obj) (y : ℚ)
    {B : (x.venue U c F m).C.Obj} (f : B ⟶ ((x.scene U F m).gen c).obj w) : Prop :=
  ∃ h : 0 ≤ y,
    Recover (x.scene U F m) c (t.venue U F a m z) (Route.ofRat (only ℚ))
      (((t.scene U F a m).gen z).pre (t.entrance U F a m)) w
      (((t.scene U F a m).gen z).map (ease t U F a m w h)) f

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
