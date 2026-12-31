module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Pull
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Posted.Rewind

/-!
# Descending observations

First reread: on the representation by the **original** seeds,
still in the addressed room (so, same observer, new frame).
Next rewind: pull the Watch back along send.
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

variable (h : s.Good 1) (a : s.Matches) (k : p.Pin)
variable (Y : Mint s.heart)
variable (w : Watch d Y.metal (s.roll.post Y.up)
  (s.address (Lab.orthant ι) m).P.price ((s.studio.stage (Lab.orthant ι)).gen m))

def reread :
    Watch d Y.metal (U.roll.post (s.pull Y).up)
      (s.address (Lab.orthant ι) m).P.price (g.post p.send.h) where
  view := w.view
  display := w.display
  frame :=
    ((w.pre s.inc).frame.restrict (Stamp.pullMatch h a Y)).ofIso
      (Graph.Rep.isoPost (Graph.Rep.isoPost k w.view.h) (U.test.observe Y.metal.C))

theorem reread_iso (i : U.seed.Obj) (t : U.test.Packet) (l : U.roll.live i t) :
    (p.reread h a k Y w).iso i t l =
      (w.seen t).mapIso (k.atObj i) ≪≫
        w.iso (s.inc.obj i) t (h.live l) ≪≫
          Y.up.mapIso (a.iso i t (h.live l)).symm :=
  rfl

theorem reread_view :
    (p.reread h a k Y w).view = w.view :=
  rfl

end Posted

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
