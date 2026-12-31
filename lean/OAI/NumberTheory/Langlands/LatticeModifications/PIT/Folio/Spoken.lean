module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Mute
public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Descend
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Voice in a muted program

As in `Liner/Tracks/Spoke` for a liner. Here we have square tracking
rather than an inclusion. Use uniqueness on subquotients in air.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

open Ocarina DG Filter
open scoped Ac

variable [Serre.Available.{0}] {I D ι : Type} [AddCommGroup D] {M : Machine I}
  (F : Folio M D ι)
  (z : ∀ i, M.Mask i)
  (P : ∀ i, Lamp (M.bench i))

local notation "S" => Orchestra.stage (F.music z) F.U P
local notation "fog" => haze F.U (fun i => Lamp.film (P i))

private def tail {x y : F.seeds.Obj} (p : F.Token) (a : Shoot M x.1.val y.1.val) :
    Mor ((S).obj x p) ((S).obj y p) :=
  (fog).fuse.map fun i => (P i).eye.view.map
    (Rollout.edge M i (F.stamp.batch i) (a.val i) (p.val.box i))

variable [Rollout.Tools] {F z P}

private lemma tail_id (x : F.seeds.Obj) (p : F.Token) :
    tail F z P (x := x) (y := x) p (.id _ _) = aid _ := by
  apply Eq.trans _ ((fog).fuse.map_aid _)
  unfold tail
  apply congrArg
  funext i
  exact (congrArg (P i).eye.view.map ((Rollout.Tools.facts ..).id _ _)).trans
    ((P i).eye.view.map_aid _)

private lemma tail_seq {x y w : F.seeds.Obj} (p : F.Token)
    (a : Shoot M x.1.val y.1.val) (b : Shoot M y.1.val w.1.val) :
    tail F z P (x := x) (y := w) p (a.seq b) =
      tail F z P (x := x) (y := y) p a ≫ₐ tail F z P (x := y) (y := w) p b := by
  unfold tail
  erw [← Fuse.map_seq]
  apply congrArg
  funext i
  exact (congrArg (P i).eye.view.map ((Rollout.Tools.facts ..).seq _ _ _)).trans
    ((P i).eye.view.map_seq _ _)

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {j : AF F.reader.heart.C (haze F.U (fun i => (P i).film)).world}
  (m : Mute ((F.music z).stage F.U P) (hear F.roll j) F.roll.live)
  {C : DGCat.{0}} [Stable C] {G : F.seeds.Rep C.Obj} {sc : Scan G F.roll}
  (d : sc.Detects F.bill.test.high)

include d in
private lemma spoken {x y f a} (w : F.hedge.Spoke G.trace (x := x) (y := y) f a) :
    ∀ᶠ p in F.bill.test.high, ∃ hx hy g, sc.sees (i := x) (j := y) p f g ∧
      (m.q x p hx).Square (m.q y p hy) (tail F z P p a) (j.map g) := by
  induction w with
  | @edge x y e =>
    filter_upwards [d.live x,d.live y] with p hx hy
    exact ⟨hx,hy,_,d.stroke e hx hy,m.edge e p hx hy⟩

  | id x =>
    filter_upwards [d.live x] with p hx
    refine ⟨hx,hx,_,d.refl hx,?_⟩
    erw [tail_id, AF.map_aid]
    exact Sq.square_aid _
  | @seq x y w f g a b _ _ k l =>
    filter_upwards [k,l] with p ⟨hx,hy,_,e,h⟩ ⟨_,hw,_,q,r⟩
    refine ⟨hx,hw,_,d.seq e q,?_⟩
    erw [tail_seq (y := y), AF.map_seq]
    exact h.seq r

include m d
public lemma muted_voice (hj : j.Faithful) : F.hedge.Voice G.trace := by
  intro x y f g a b w u e
  refine d.eq ?_
  filter_upwards [spoken m d w,spoken m d u]
    with p ⟨hx,hy,t,i,q⟩ ⟨_,_,k,h,r⟩
  have l : tail F z P (x := x) (y := y) p a = tail F z P (x := x) (y := y) p b := by
    refine (fog).map_congr (e.mono fun _ h => ?_)
    rw [h]
  have : t = k := hj (q.unique (l.symm ▸ r))
  subst k
  exact ⟨t,i,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio
