module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.PostalBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch

/-!
# The functorial step of descending observations

At the addressed room there is the representation by the **original**
seed graph: send it directly from the source, i.e. `g.post p.send.h`.
Suppose we already have a Watch here. It pulls back along send.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG Licence

variable {ι : Type} [Fintype ι] {U : Studio ι}
variable {s : Stamp U} {m : Seal.Mode} {d : ι → ℕ}

-- Reduce defeq costs for diagram isos
set_option backward.isDefEq.lazyProjDelta false

namespace Posted

variable {V : (Lab.orthant ι).Venue} {g : U.seed.Rep V.C.Obj} (p : Posted s (Lab.orthant ι) m V g)

variable {S : Test ι} {M : Metal} {R : Roll U.seed S.Packet M.C.Obj}
variable (u : Watch d M R (s.address (Lab.orthant ι) m).P.price (g.post p.send.h))

def rewind : Watch d M R V.P.price g := by
  refine ⟨p.send ≫ u.view, ?_, ?_⟩
  · intro Q c z hz
    apply DMap.shows_one.mp
    simpa only [one_mul] using! (p.shows hz).trans (DMap.shows_one.mpr (u.display c hz))
  · exact u.frame.ofIso (Graph.Rep.isoPost (g.postIso (p.send.hComp u.view)) (S.observe M.C))

/-- All packets compare via a single natural iso of the viewed diagrams. -/
def isoView :
    (p.rewind u).view.h ⋙ S.observe M.C ≅ p.send.h ⋙ (u.view.h ⋙ S.observe M.C) :=
  Functor.isoWhiskerRight (p.send.hComp u.view) (S.observe M.C)

/-- Comparison of evaluations on any object, natural in the object. -/
def isoSeen (t : S.Packet) :
    (p.rewind u).seen t ≅ p.send.h ⋙ u.seen t :=
  Functor.isoWhiskerRight (p.isoView u) ((evaluation ..).obj t)

theorem rewind_iso (i : U.seed.Obj) (t : S.Packet) (l : R.live i t) :
    (p.rewind u).iso i t l = (p.isoSeen u t).app (g.obj i) ≪≫ u.iso i t l := rfl

theorem isoSeen_app (t : S.Packet) (x : V.C.Obj) :
    (p.isoSeen u t).app x = ((p.isoView u).app x).app t := rfl

end Posted

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
