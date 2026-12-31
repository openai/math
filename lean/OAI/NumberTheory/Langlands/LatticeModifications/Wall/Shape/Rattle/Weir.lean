module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Ration

/-!
# Bridge of basins
-/

@[expose] public section
noncomputable section
open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} (r : S.Rattle)
section
variable {l m : ℕ∞} (k : S.Fits m l)

def aqueduct : r.basin k ⟶ r.cistern m :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ S.bridge k) (pb.condition ..)

lemma aqueduct_sq :
    IsPullback (pb.snd ..) (r.aqueduct k) (S.bridge k) (pb.snd ..) :=
  .of_bot (pb.isPullback _ (r.streams k)).flip rfl (pb.isPullback ..).flip

lemma bridgeSlot (i : R.I) {w} {s : ℕ∞ → ℕ∞}
    (hw : (S.profile i).word = w) (hs : S.throttle = s) :
    (S.bridgeMap k).arr ≫ (S.chutePipe m i hw hs).arr =
      (S.voyageMap k i hw (congrFun hs m)).arr := by
  subst w s; rfl

lemma sound :
    (S.bridgeMap k).arr ≫ (r.reed m).board.arr = (r.rod k).board.arr :=
  pi.hom_ext fun z => bridgeSlot k z.i z.start rfl


lemma sound_obj : S.bridge k ≫ (r.reed m).g = (r.rod k).g :=
  GD.sameObj (F := (S.bridgeMap k).trans (r.reed m).board) (r.sound k)

def jug : (r.rod k).gd.Map (r.reed m).gd (r.aqueduct k) :=
  (r.reed m).tab _ (r.rod k).eyeMap ((r.rod k).dryMap.trans (S.bridgeMap k))
    (r.rod k).eye_top.symm rfl
    ((r.rod k).eye_side.trans (pb.snd .. ≫= (r.sound_obj k).symm))
    ((r.rod k).eye_arr.trans ((r.rod k).dryMap.arr ≫= (r.sound k).symm))

lemma jug_arr :
    (r.rod k).dryMap.arr ≫ (S.bridgeMap k).arr = (r.jug k).arr ≫ (r.reed m).dryMap.arr :=
  rfl

end

namespace Roll

variable {r} {l l' m : ℕ} {k : S.Fits m l}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}
  (w : p.Wake e k k')

namespace Wake

def soak := w.tab.trans (r.jug k)

lemma soak_dry :
    w.soak.arr ≫ (r.reed m).dryMap.arr = p.spool.special.baseMap.arr ≫ (S.bridgeMap k).arr :=
  rfl

def rinse := p.berth.trans w.soak

def exit := w.rinse.trans (r.pours.pipe m)


lemma boil (z : r.Hot) :
    w.exit.arr ≫ (r.dst.chutePipe m z.i z.finish r.levels).arr =
      p.right.arr ≫ (z.newMap k').arr := by
  change (w.rinse.arr ≫ (r.pours.pipe m).arr) ≫ _ = _
  rw [Category.assoc]
  rw [Shelf.port_arr, pours_hot]
  exact (w.play z).snd_arr

lemma chill (i : R.I) (h : (r.tip i).info = none) :
    w.exit.arr ≫ (r.dst.chutePipe m i (r.iced i h) r.levels).arr =
      p.left.arr ≫ (S.voyageMap k i rfl rfl).arr := by
  change (w.rinse.arr ≫ (r.pours.pipe m).arr) ≫ _ = _
  rw [Category.assoc]
  rw [Shelf.port_arr, pours_cold r i h]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
