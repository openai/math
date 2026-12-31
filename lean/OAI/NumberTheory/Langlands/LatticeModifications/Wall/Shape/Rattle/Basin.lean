module

public import OAI.NumberTheory.Langlands.Canal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena

/-!
## Incidence over raw and arena

Record just the exchanged middle chains, holding everything
else fixed. This is before the final embedding of this
in-context incidence into the full common-endpoint incidence
(as in whiskering, `gear`).
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space

variable {R : Roster} {S : Shape R} (r : S.Rattle)

abbrev rivers := pi (fun z : r.Hot => z.river)
abbrev piers := pi (fun z : r.Hot => z.pier)
abbrev flow : r.piers ⟶ r.rivers := pi.map Hot.inlet

abbrev token
    [BM (Space R.k)] [Biv (Space R.k)] [Crossing R.p R.k R.n R.E] :
    Op r.flow := Op.family (fun _ => Corr.bare ..)

namespace Hot

variable {r} (z : r.Hot)

def midAs {w : List (Step R.n R.E)}
    (hw : w = z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) :
    chain R.p R.k w ⟶ z.river := hw.symm ▸ chain.mid ..

def well : S.arenaSlot z.i ⟶ z.river :=
  pb.fst .. ≫ z.midAs ((r.tip z.i).src z.h)

end Hot

def footWells : S.uArena ⟶ r.rivers :=
  prod.fst ≫ pi.lift (fun z => pi.π S.arenaSlot z.i ≫ z.well)

def wells : S.arena ⟶ r.rivers :=
  pb.fst .. ≫ r.footWells

variable {l m : ℕ∞}

def streams (k : S.Fits m l) : S.atlas l ⟶ r.rivers :=
  S.bridge k ≫ S.leave m ≫ r.wells

private lemma midway (k : S.Fits m l) (i : R.I) (z : r.Hot)
    {w : List (Step R.n R.E)} (hw : (S.profile i).word = w)
    (hp : w = z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) :
    S.run k ≫ S.slot m i ≫ returnLeg.path .. ≫ z.midAs (hw.trans hp)
      = S.voyage k i hw ≫ returnLeg.path .. ≫ z.midAs hp := by
  subst w; rfl

lemma streams_slot (k : S.Fits m l) (z : r.Hot) :
    r.streams k ≫ pi.π _ z = z.old k ≫ returnLeg.path .. ≫ chain.mid _ _ _ [z.a.x,z.a.y] z.a.post :=
  midway r k z.i z ((r.tip z.i).src z.h) rfl

/-- The incidence stage. -/
abbrev lake {X : Space R.k} (b : X ⟶ r.rivers) := pb r.flow b

abbrev pool := r.lake r.wells
abbrev basin (k : S.Fits m l) := r.lake (r.streams k)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
