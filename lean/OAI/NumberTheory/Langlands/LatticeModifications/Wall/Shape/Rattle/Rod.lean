module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Chute
public import OAI.NumberTheory.Langlands.AG.Cup.Joint
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.Product
public import OAI.NumberTheory.Langlands.AG.Space.External

/-!
# Basin arrows and slots
-/

@[expose] public section
noncomputable section
open CategoryTheory hiding pi
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle} (z : r.Hot) {l m : ℕ∞}

namespace Hot

abbrev combiner (m : ℕ∞) : z.canal m ⟶ z.pier := uGear.core ..
abbrev face (m : ℕ∞) : z.window m ⟶ z.river := returnLeg.path .. ≫ chain.mid ..
abbrev edge (m : ℕ∞) : IsPullback (z.combiner m) (z.pane m) z.inlet (z.face m) :=
  uGear.core_isPullback ..

lemma cart_oar : Cup.Cart (z.oar m) := by
  let s := uAtlas.action R.p R.k R.σ (z.roomOld m)
  let t := uGear.action R.p R.k R.σ (z.roomOld m) (z.roomNew m)
  exact GD.Map.Cart.of_trans (F := z.oar m) (D := s.map) t.cart s.cart


end Hot

variable (r)

abbrev tracks (m : ℕ∞) := pi (fun z : r.Hot => z.window m)
abbrev halls (m : ℕ∞) := pi (fun z : r.Hot => z.canal m)
abbrev pane (m : ℕ∞) : r.halls m ⟶ r.tracks m :=
  pi.map (fun z => z.pane m)
abbrev windowGD (m : ℕ∞) := GD.tuple (fun z : r.Hot => z.windowGD m)
abbrev canalGD (m : ℕ∞) := GD.tuple (fun z : r.Hot => z.canalGD m)
abbrev oar (m : ℕ∞) := GD.tupleMap (fun z : r.Hot => z.oar m)

lemma cart_oar : Cup.Cart (r.oar m) :=
  pi.map_pb (fun z : r.Hot => (show IsPullback (z.oar m).arr _ _ _ from z.cart_oar))

abbrev combiner (m : ℕ∞) : r.halls m ⟶ r.piers :=
  pi.map (fun z => z.combiner m)
abbrev face (m : ℕ∞) : r.tracks m ⟶ r.rivers :=
  pi.map (fun z => z.face m)
abbrev edge (m : ℕ∞) : IsPullback (r.combiner m) (r.pane m) r.flow (r.face m) :=
  pi.map_pb (fun z => z.edge m)


variable {X : Space R.k}

structure Rod (G : GD X) (b : X ⟶ r.rivers) (m : ℕ∞) where
  g : X ⟶ r.tracks m
  board : G.Map (r.windowGD m) g
  face : b = g ≫ r.face m

def rod (k : S.Fits m l) : r.Rod (S.gd l) (r.streams k) m :=
  ⟨pi.lift (fun z => z.old k),GD.tupleLift (fun z => z.oldMap k),
   pi.hom_ext fun _ => streams_slot ..⟩

namespace Rod

variable {r} {b : X ⟶ r.rivers} {G : GD X} (d : r.Rod G b m)

def eye : r.lake b ⟶ r.halls m :=
  (r.edge m).lift (pb.fst ..) (pb.snd .. ≫ d.g)
    (by rw [Category.assoc (pb.snd ..), ← d.face];
        exact pb.condition ..)

lemma eye_top : d.eye ≫ r.combiner m = pb.fst .. :=
  (r.edge m).lift_fst ..

lemma eye_side : d.eye ≫ r.pane m = pb.snd .. ≫ d.g :=
  (r.edge m).lift_snd ..

def project : r.lake b ⟶ pb d.g (r.pane m) :=
  pb.lift _ _ d.eye_side.symm

def gd : GD (r.lake b) :=
  (Cup.joint d.board (r.oar m)).restrict d.project

def projectMap : d.gd.Map (Cup.joint d.board (r.oar m)) d.project :=
  (Cup.joint d.board (r.oar m)).restrictMap _

def eyeMap : d.gd.Map (r.canalGD m) d.eye :=
  d.projectMap.trans (Cup.joint_snd ..)

def dryMap : d.gd.Map G (pb.snd ..) :=
  d.projectMap.trans (Cup.joint_fst ..)

lemma eye_arr :
    d.eyeMap.arr ≫ (r.oar m).arr = d.dryMap.arr ≫ d.board.arr :=
  d.projectMap.arr ≫= (pb.condition ..).symm


def tab {Y : Space R.k} {H : GD Y} (u : Y ⟶ r.lake b)
    {p : Y ⟶ r.halls m} {q : Y ⟶ X}
    (P : H.Map (r.canalGD m) p) (Q : H.Map G q)
    (l : u ≫ pb.fst .. = p ≫ r.combiner m)
    (hr : u ≫ pb.snd .. = q)
    (e : p ≫ r.pane m = q ≫ d.g)
    (e' : P.arr ≫ (r.oar m).arr = Q.arr ≫ d.board.arr) : H.Map d.gd u :=
  (Cup.joint_lift _ _ Q P e.symm e'.symm).lift u <| pb.hom_ext hr (show u ≫ d.eye = p from
    (r.edge m).hom_ext (by rw [Category.assoc, eye_top, l])
      (by rw [Category.assoc, eye_side, ← Category.assoc, hr, e]))

lemma sq : IsPullback d.eye (pb.snd ..) (r.pane m) d.g := by
  refine .of_right ?_ d.eye_side (r.edge m)
  rw [eye_top, ← d.face]
  exact pb.isPullback ..

instance : IsIso d.project := by
  let e := IsPullback.isoIsPullback _ _ d.sq.flip (pb.isPullback ..)
  have : d.project = e.hom := pb.hom_ext
    (d.sq.flip.isoIsPullback_hom_fst _ _ (pb.isPullback ..)).symm
    (d.sq.flip.isoIsPullback_hom_snd _ _ (pb.isPullback ..)).symm
  rw [this]
  infer_instance

lemma cart : Cup.Cart d.dryMap := by
  have c : d.projectMap.Cart := GD.restrict_cart_of_point fun a _ _ =>
    ⟨(inv d.project).app _, by rw [← Space.comp_app,IsIso.inv_hom_id]; rfl⟩
  exact c.trans (Cup.joint_cart _ _ r.cart_oar)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Rod
