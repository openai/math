module

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.FaceLab
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-!
# Show booth and horizontal comparisons
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Theme.Show

open _root_.CategoryTheory DG Supply PIT Travel
open scoped Classical

variable {I : Type} {S : Theme I} {U : UFrame I} (x : S.Show U)

@[instance_reducible]
def bill (F : Face) (m : S.Records) : Playbill (x.machine m) Idle F where
  edict := x.edict m F
  reader := x.reader m F
  grove := (x.hedge m F).grove
  stamp := x.scenery.stamp m F

abbrev scene (F : Face) (m : S.Records) :=
  (x.bill F m).scene F.cone

abbrev venue (c : Seal.Mode) (F : Face) (m : S.Records) :=
  (x.scene F m).sec c

abbrev Includes (F : Face) (m : S.Records) (G : Face) (n : S.Records) :=
  (x.hedge m F).Includes (M := x.machine m) (R := (x.machine n).R) (x.hedge n G)

open scoped ZeroObject in
/-- Assignment to literal included seeds, with zero fallback. -/
def cast (c : Seal.Mode) (F : Face) (m : S.Records) (G : Face) (n : S.Records) :
    (x.scene F m).seed.Rep (x.venue c G n).C.Obj :=
  if h : x.Includes F m G n then
    ((x.scene G n).gen c).pre (h.seeds F.plainHead.eff)
  else ⟨fun _ => 0, fun _ => 0⟩

theorem cast_eq (c : Seal.Mode) {F m G n} (h : x.Includes F m G n) :
    x.cast c F m G n = ((x.scene G n).gen c).pre (h.seeds F.plainHead.eff) :=
  dite_eq_left h

def «next» (c : Seal.Mode) (F : Face) (m : S.Records) (G : Face) (n : S.Records) :=
  (x.scene F m).enter c (x.venue c G n) (F.route G) (x.cast c F m G n)

abbrev tram (c : Seal.Mode) : Tram S.Records DGCat.{0} where
  obj F m := (x.venue c F m).C
  incl F m n := x.next c F m F n
  enter F G m := x.next c F m G m

end Theme.Show

end OAI.NumberTheory.Langlands.LatticeModifications
