module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Chute
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-!
# Maps to arena & trim, slotwise assembly
-/

@[expose] public section
noncomputable section
open CategoryTheory hiding pi prod
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space GD

variable {R : Roster} {S : Shape R} {w : List (Step R.n R.E)} {s : ℕ∞ → ℕ∞}

structure Fountain (R : Roster) where
  z : Space R.k
  x : ℕ∞ → Space R.k
  g (m) : GD (x m)
  out (m) : x m ⟶ z

structure Spout (F : Fountain R) (h : ∀ m, uAtlas.Room w m (s m)) where
  a : F.z ⟶ pb (chain.src R.p R.k w) (latSpace.F R.p R.k R.n 1 R.σ)
  based : a ≫ pb.snd .. = toPt _ ≫ latSpace.stdHom ..
  t (m) : F.x m ⟶ uAtlas R.p R.k R.σ w m
  stream (m) : (F.g m).Map (uAtlas.action R.p R.k R.σ (h m)).gd (t m)
  leaves (m) : t m ≫ returnLeg.drop .. = F.out m ≫ a

abbrev Mam (F : Fountain R) (S : Shape R) (i : R.I) :=
  Spout F (fun m => S.room m i)

structure Shelf (F : Fountain R) (S : Shape R) where
  lane (i : R.I) : Mam F S i
  aux : F.z ⟶ S.auxiliary
  inv (m) : (F.g m).src ≫ F.out m ≫ aux = (F.g m).tgt ≫ F.out m ≫ aux

variable {F : Fountain R} (m : ℕ∞)

namespace Shelf
variable (D : Shelf F S)

def arena : F.z ⟶ S.arena :=
  pb.lift (prod.lift (pi.lift fun i => (D.lane i).a) D.aux) (toPt _)
    (pi.hom_ext fun i => (D.lane i).based)

def tray (D : Shelf F S) (m) : F.x m ⟶ S.uTrim m :=
  prod.lift (pi.lift fun i => (D.lane i).t m) (F.out m ≫ D.aux)

lemma tray_out : D.tray m ≫ S.retreat m = F.out m ≫ D.arena ≫ pb.fst .. :=
  S.hall_ext (fun i => (D.lane i).leaves _) rfl

def trim (D : Shelf F S) (m) : F.x m ⟶ S.trim m :=
  pb.lift (D.tray m) (toPt _) (by
    rw [← S.retreat_footing, ← Category.assoc, tray_out, Category.assoc,
      Category.assoc,pb.condition]
    rfl)

lemma leave : D.trim m ≫ S.leave m = F.out m ≫ D.arena :=
  pb.hom_ext (D.tray_out _) rfl

def taxi (D : Shelf F S) (m) : (F.g m).Map (R.taxi (S.throttle m))
    (D.tray m ≫ S.foot m) :=
  tupleLift (fun i => ((D.lane i).stream m).trans (S.turnAct m i).map)

def arr (D : Shelf F S) (m) : (F.g m).arr ⟶ (S.traffic m).arr :=
  pb.lift (D.taxi m).arr ((F.g m).src ≫ D.tray m) (D.taxi m).square_src

lemma arr_slot (i : R.I) :
    D.arr m ≫ (S.slotMap m i).arr = ((D.lane i).stream m).arr :=
  pb.hom_ext rfl ((D.lane i).stream m).square_src.symm

lemma arr_tgt : D.arr m ≫ (S.traffic m).tgt = (F.g m).tgt ≫ D.tray m := by
  refine S.hall_ext (fun i => ?_) (D.inv m)
  change (D.arr m ≫ (S.slotMap m i).arr) ≫ (S.turnAct m i).gd.tgt = _
  rw [arr_slot]
  exact Space.hom_ext fun _ a => ((D.lane i).stream m).tgt _

def trayMap (D : Shelf F S) (m) : (F.g m).Map (S.traffic m) (D.tray m) where
  arr := D.arr m
  src _ := rfl
  tgt a := congrArg (·.app a) (D.arr_tgt _)
  comp a b h := Subtype.ext (Prod.ext ((D.taxi m).comp a b h)
    (congrArg (D.tray m).app ((F.g m).src_comp ..)))

def pipe (D : Shelf F S) (m) : (F.g m).Map (S.street m) (D.trim m) :=
  (D.trayMap m).lift _ rfl

end Shelf

def peer (i : R.I) (hw : (S.profile i).word = w) (hs : S.throttle = s) :
    Mam F S i ≃ Spout F (fun m => S.voyageRoom i hw (congrFun hs m)) := by
  subst w s
  exact .refl _

def stand (S : Shape R) (i : R.I) (hw : (S.profile i).word = w) :
    S.arena ⟶ pb (chain.src R.p R.k w) (latSpace.F R.p R.k R.n 1 R.σ) :=
  hw ▸ (pb.fst .. ≫ S.hallSlot _ i)

abbrev chutePort (S : Shape R) (m : ℕ∞) (i : R.I) (hw : (S.profile i).word = w) :=
  S.seat m ≫ S.slotAs m i hw

abbrev chutePipe (S : Shape R) (m : ℕ∞) (i : R.I) (hw : (S.profile i).word = w)
    (hs : S.throttle = s) :=
  (S.seatMap m).trans (S.slotMapAs i hw (congrFun hs m))

namespace Shelf
variable (D : Shelf F S)

abbrev view (i : R.I) (hw : (S.profile i).word = w) (hs : S.throttle = s) :=
  peer i hw hs (D.lane i)

lemma stand (i : R.I) (hw : (S.profile i).word = w) (hs : S.throttle = s) :
    D.arena ≫ S.stand i hw = (D.view i hw hs).a := by
  subst w s
  rfl

lemma port (i : R.I) (hw : (S.profile i).word = w) (hs : S.throttle = s) :
    D.trim m ≫ S.chutePort m i hw = (D.view i hw hs).t m := by
  subst w s
  rfl

lemma port_arr (i : R.I) (hw : (S.profile i).word = w) (hs : S.throttle = s) :
    (D.pipe m).arr ≫ (S.chutePipe m i hw hs).arr = ((D.view i hw hs).stream m).arr := by
  subst w s
  exact D.arr_slot ..

end Shelf

lemma leave_stand (i : R.I) (hw : (S.profile i).word = w) :
    S.leave m ≫ S.stand i hw = S.chutePort m i hw ≫ returnLeg.drop .. := by
  subst w; rfl

lemma stand_base (i : R.I) (hw : (S.profile i).word = w) :
    S.stand i hw ≫ pb.snd .. = toPt _ ≫ latSpace.stdHom .. := by
  subst w
  exact pb.condition S.footing R.standard =≫ pi.π _ i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
