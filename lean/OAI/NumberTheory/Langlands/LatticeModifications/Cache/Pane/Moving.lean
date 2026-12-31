module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pose.Expose

/-! Naturality of album receipts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}
    {D : Gleaner x U m}
    {a b : Gilt t} {q : Tint t}

private lemma both_eq {s z : h.X.Obj} (u : s ⟶ z) {p p' : h.tX.Packet} (f : p ⟶ p') :
    both D u f = (seeX h D p).map u ≫ bend (x := h.ex) D z f := rfl

attribute [local irreducible] DMap.h Mint.up DGCat.instCategoryObj snap Album.left Album.right

namespace Album
variable (A : Album t D)

lemma slide_left {v w r s} {i : LX q v r} {j : LX q w s}
    {e : h.Edge v w} {u} (mve : MovedX i j e u)
    {p} (hp : t.HotX v p) (kp : t.HotX w p) :
    (seeX h D p).map u ≫ (A.left j kp).hom.src =
      (A.left i hp).hom.src ≫ snap U (x.lamp m) D (slide t e p q.val) := by
  obtain ⟨k,hk,eq⟩ := mve
  let z : h.billX.seeds.edge (t.inX v q.val i.here) (t.inX w q.val j.here) := .horizontal k _
  refine (A.left_pose i hp).edge (A.left_pose j kp)
      (e := z) (u := u) (g := slide t e p q.val) eq ?_
  change _ = ((k.shoot.tape.wl h.billX.stamp.batch).wr p.val.box).seq _
  rw [hk]
  exact Freight.cube_v true e.shoot (t.wy q.val) h.billX.stamp.batch p.val.box

lemma move_right {r s} {i : LY a r} {j : LY b s}
    {g : Shift a b} {u} (mve : MovedY i j g u) (q : Tint t) :
    (seeY h D q.val).map u ≫ (A.right j q).hom.src =
      (A.right i q).hom.src ≫ snap U (x.lamp m) D (reel g q.val) := by
  obtain ⟨k,hk,eq⟩ := mve
  let z : h.billY.seeds.edge (t.inY a.s a.x i.here) (t.inY b.s b.x j.here) := .horizontal k _
  refine (A.right_pose i q).edge (A.right_pose j q)
      (e := z) (u := u) (g := reel g q.val) eq ?_
  change _ = ((k.shoot.tape.wl h.billY.stamp.batch).wr q.val.val.box).seq _
  rw [hk]
  exact Freight.cube_p false (h.drive g.e a.x b.x g.f) h.billY.stamp.batch t.sat q.val.val.box

lemma pan_left (c : h.billX.Cast)
    {v r} (i : LX q v r) {p p'} (hp : t.HotX v p) (kp : t.HotX v p')
    {f} (go : h.program.Go false p.val p'.val f) :
    bend (x := h.ex) D r.src (h.program.arrow p p' f) ≫ (A.left i kp).hom.src =
      (A.left i hp).hom.src ≫ snap U (x.lamp m) D (pan t v p p' f q.val) :=
  (A.left_pose i hp).packet c (A.left_pose i kp) go (g := pan t v p p' f q.val)
    (Freight.cube_x true (f.tape (x.viewer m).mask) (t.wy q.val) h.billX.stamp.batch v.grain)

lemma move_left (c : h.billX.Cast) {r s}
    {i : LX q a.s r} {j : LX q b.s s}
    (g : Shift a b) {u} (mve : MovedX i j g.e u)
    (mid : t.HotX b.s a.x) (fin : Funded U (x.lamp m) (t.joint b.s a.x q.val)) :
    both D u g.arrow ≫ (A.left j b.ok).hom.src =
      (A.left i a.ok).hom.src ≫ snap U (x.lamp m) D (reel g q.val) := by
  rw [reel_split, snap_seq fin, both_eq, Category.assoc]
  rw [A.pan_left c j mid b.ok g.go, ← Category.assoc, A.slide_left mve a.ok mid,
    Category.assoc]

end Album

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
