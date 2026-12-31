module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Rod

/-!
# Second flag on basin
-/

@[expose] public section
noncomputable section
open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} (r : S.Rattle)
    {w : List (Step R.n R.E)} {s : ℕ∞ → ℕ∞}

namespace Hot
variable {r} (z : r.Hot)

lemma start : (S.profile z.i).word = z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post) :=
  (r.tip z.i).src z.h
lemma finish : (r.dst.profile z.i).word = z.a.pre ++ ([z.a.y,z.a.x] ++ z.a.post) :=
  (r.tip z.i).tgt z.h

private lemma castWell (hw : (S.profile z.i).word = w)
    (h : w = z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) :
    r.wells ≫ pi.π _ z = S.stand z.i hw ≫ pb.fst .. ≫ z.midAs h := by
  subst w
  rfl

lemma upper : r.wells ≫ pi.π _ z = S.stand z.i z.start ≫ pb.fst .. ≫ chain.mid .. :=
  z.castWell z.start rfl

def key : r.pool ⟶ gear R.p R.k z.a.pre [z.a.x,z.a.y] [z.a.y,z.a.x] z.a.post :=
  pb.lift (pb.fst .. ≫ pi.π _ z) (pb.snd .. ≫ S.stand z.i z.start ≫ pb.fst ..)
    (by rw [Category.assoc (pb.snd ..),Category.assoc (S.stand ..), ← upper]
        exact pb.condition .. =≫ pi.π _ z)

end Hot

abbrev pipes (m : ℕ∞) := S.leave m ≫ r.wells
abbrev cistern (m : ℕ∞) := r.lake (r.pipes m)

def reed (m : ℕ∞) : r.Rod (S.street m) (r.pipes m) m where
  g := pi.lift (fun z => S.chutePort m z.i z.start)
  board := tupleLift (fun z => S.chutePipe m z.i z.start rfl)
  face := pi.hom_ext fun z => by
    rw [pipes,Category.assoc,z.upper,← Category.assoc, leave_stand]
    rfl

def drain (m : ℕ∞) : r.cistern m ⟶ r.pool :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ S.leave m) (pb.condition ..)

lemma drain_sq (m : ℕ∞) :
    IsPullback (pb.snd ..) (r.drain m) (S.leave m) (pb.snd ..) :=
  .of_bot (pb.isPullback _ (r.pipes m)).flip rfl (pb.isPullback ..).flip

abbrev spring : Fountain R :=
  ⟨r.pool,r.cistern,fun m => (r.reed m).gd,r.drain⟩

def standSpout (i : R.I) (hw : (S.profile i).word = w) :
    Spout r.spring (fun _ => S.voyageRoom i hw rfl) where
  a := pb.snd .. ≫ S.stand i hw
  based := pb.snd .. ≫= stand_base ..
  t m := pb.snd .. ≫ S.chutePort m i hw
  stream m := (r.reed m).dryMap.trans (S.chutePipe m i hw rfl)
  leaves _ := pb.snd .. ≫= (leave_stand ..).symm

namespace Hot
variable {r} (z : r.Hot) (m : ℕ∞)


abbrev sight : r.cistern m ⟶ z.canal m :=
  (r.reed m).eye ≫ pi.π _ z

abbrev sightMap :=
  (r.reed m).eyeMap.trans (tupleProj _ z)

abbrev oldSpout := r.standSpout z.i z.start

lemma sight_first : z.sight m ≫ uGear.fst .. = z.oldSpout.t m :=
  (r.reed m).eye_side =≫ pi.π _ z

lemma sight_arr : (z.sightMap m).arr ≫ (z.oar m).arr = (z.oldSpout.stream m).arr :=
  (r.reed m).eye_arr =≫ pi.π _ z

lemma document : z.sight m ≫ uGear.body .. = r.drain m ≫ z.key :=
  (gear.isPullback ..).hom_ext ((r.reed m).eye_top =≫ pi.π _ z) (by
    rw [Category.assoc,← uGear.fst_path,← Category.assoc, sight_first]
    exact z.oldSpout.leaves m =≫ pb.fst ..)

def newSpout : Spout r.spring (fun m => z.roomNew m) where
  a := pb.lift (z.key ≫ gear.snd ..) (z.oldSpout.a ≫ pb.snd ..)
    (((z.key ≫ gear.full ..) ≫= pair.condition_src.symm).trans
      (z.oldSpout.a ≫= pb.condition ..))
  based := z.oldSpout.based
  t m := z.sight m ≫ uGear.snd ..
  stream m := (z.sightMap m).trans (z.rudder m)
  leaves m := pb.hom_ext (z.document m =≫ gear.snd ..)
    ((z.sight_first m =≫ returnLeg.base ..).trans
      (z.oldSpout.leaves m =≫ pb.snd ..))

end Hot

lemma levels : r.dst.throttle = S.throttle := funext r.throttle

lemma iced (i : R.I) (h : (r.tip i).info = none) :
    (r.dst.profile i).word = (S.profile i).word :=
  (r.tip i).plain h

abbrev breakHot (z : r.Hot) : Mam r.spring r.dst z.i :=
  (peer z.i z.finish r.levels).symm z.newSpout

def breakLane (i : R.I) : Mam r.spring r.dst i :=
  match h : (r.tip i).info with
  | none => (peer i (r.iced i h) r.levels).symm (r.standSpout i rfl)
  | some _ => r.breakHot ⟨i,_,h⟩

def pours : Shelf r.spring r.dst where
  lane := r.breakLane
  aux := pb.snd .. ≫ pb.fst .. ≫ prod.snd
  inv m := by
    let D := (r.reed m).dryMap.trans (S.seatMap m)
    exact Space.hom_ext fun _ x => congrArg Prod.snd (D.src x).symm |>.trans
      (by have h := congrArg Prod.snd (D.tgt x); exact h)

lemma pours_hot (z : r.Hot) :
    r.pours.view z.i z.finish r.levels = z.newSpout := by
  unfold Shelf.view pours
  dsimp only
  unfold breakLane
  split
  · rename_i h; rw [z.h] at h; contradiction
  · rename_i a h
    obtain rfl := Option.some.inj (z.h.symm.trans h)
    exact (peer ..).apply_symm_apply _

lemma pours_cold (i : R.I) (h : (r.tip i).info = none) :
    r.pours.view i (r.iced i h) r.levels = r.standSpout i rfl := by
  unfold Shelf.view pours
  dsimp only
  unfold breakLane
  split
  · exact (peer ..).apply_symm_apply _
  · rename_i hw; rw [h] at hw; contradiction

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
