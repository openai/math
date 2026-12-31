module

public import OAI.NumberTheory.Langlands.LatticeModifications.Winch.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.CarryCart

/-! # Taking the ride along an inclusion -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Winch.Kit
open DG Supply PIT Nacelle Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {S : Theme I} {U : UFrame I} {s : S.Show U}
    {F G : Face} {m n : S.Records}
    {x y z : (s.hedge m F).grove.V}
    (u : s.Includes F m G n)
    (a : (s.hedge m F).Open) (b : (s.hedge n G).Open)

private def pair (f : (s.hedge m F).grove.edge x y)
    (g : (s.hedge n G).grove.edge (u.graph.obj x) (u.graph.obj y)) :=
  ∀ᶠ i in U.f, (f.shoot.val i).Twin (g.shoot.val i)

private lemma join {f : (s.hedge m F).grove.edge x y}
    {f' : (s.hedge m F).grove.edge y z}
    {g g'} (h : pair u f g) (j : pair u f' g') :
    pair u (thenDo a f f') (thenDo b g g') := by
  unfold pair at *
  filter_upwards [h,j,u.covers,x.property.usage.valid,y.property.usage.valid,z.property.usage.valid]
    with i v w r X Y Z
  exact v.seq w r (.deg X) (.deg Y) (.deg Z)

variable [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {p : Setting U (B s)} {c : p.Tinsel A} (k : Kit s c)

private lemma insert (x) {d e : Winch.Thread s}
    {f g : Mor (c.F (c.via d)) (c.F (c.via e))}
    {v w} (h : f = g) :
    pair u ((k.mast a).insert x f v) ((k.mast b).insert (u.graph.obj x) g w) := by
  subst g
  exact u.covers.mono fun _ r => (Car.Twin.pure _ r _).regrade _

private lemma push (x) {d e} (f : Mor d e) :
    pair u ((k.mast a).push x f) ((k.mast b).push (u.graph.obj x) f) := by
  unfold Mast.push
  apply insert
  rfl

private lemma pull (f : (s.hedge m F).grove.edge x y) (d) :
    pair u ((k.mast a).pull f d) ((k.mast b).pull (u.graph.map f) d) := by
  have h : (k.mast a).fresh f d = (k.mast b).fresh (u.graph.map f) d :=
    congrArg (fun t => k.fresh t d) (tintBox_map s u f).symm
  unfold Mast.pull
  refine join u a b (insert u a b k x ?_) (join u a b ?_ (insert u a b k y ?_))
  · rw [h]; rfl
  · exact (u.twin x.2 y.2 f.shoot).mono fun _ t => t.whiskR _
  · rw [h]; rfl

theorem haul {D : Type} [AddCommGroup D] (yaw : D → Prop)
    {C : DGCat.{0}} [Stable C] {g : ActionA C.triCat.ac A}
    {v : ((s.hedge n G).grove.seeds yaw).Rep C.Obj}
    (ae : (s.hedge n G).AE v)
    (h : ((k.mast b).car.deck _).Rides v.trace g) :
    ((k.mast a).car.deck _).Rides (v.pre (u.seeds yaw)).trace g := by
  let j := u.seeds yaw
  obtain ⟨i,h,r⟩ := h
  refine ⟨fun x d => i (j.obj x) d, ?_, ?_⟩
  · intro x y f d
    refine (h (j.map f) d).trans (congrArg (fun t => (i (j.obj x) d).hom ≫ₐ t) ?_)
    cases f with
    | vertical => rfl
    | horizontal e _ =>
      exact ae _ _ _ _ _ ((pull u a b k e d).mono fun _ t => t.clone_eq.symm)
  · intro x d e f
    refine (r (j.obj x) f).trans (congrArg (fun t => (i (j.obj x) d).hom ≫ₐ t) ?_)
    exact ae _ _ _ _ _ ((push u a b k x.1 f).mono fun _ t => t.clone_eq.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Winch.Kit
