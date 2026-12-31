module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Streak
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-! # Seed score of a yaw shift -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open _root_.CategoryTheory DG PIT

variable {D : Type} [AddCommGroup D]

/-- A yaw shift profile along the unit interval.
Yaws add, so relief *subtracting* a fee has offset the negative of that fee.
-/
structure Tilt (eff : D → Prop) where
  off : I → D
  zero : off 0 = 0
  goes (s : Seg) : eff (off s.l - off s.r)

namespace Tilt

variable {eff : D → Prop} (u : Tilt eff) (Q : Graph)

/-- Shift of seed vertices. -/
@[instance_reducible] def turn (t : I) :
    (Q.box (relief eff)).Map (Q.box (relief eff)) :=
  (Graph.Map.id _).box (relief.add eff (u.off t))

/-- Vertical arrow across a segment. -/
def edge (s : Seg) (v) :
    (Q.box (relief eff)).edge ((u.turn Q s.l).obj v) ((u.turn Q s.r).obj v) :=
  .vertical _ (show PLift _ from ⟨show eff ((v.2 + u.off s.l) - (v.2 + u.off s.r))
    from by rw [add_sub_add_left_eq_sub]; exact u.goes s⟩)

variable {Q} {A B : Type*} [Category* A] [Category* B]

/-- A ray into a representation category is, up to isomorphism,
the ray of vertical arrows in x. -/
structure Coaching (x : (Q.box (relief eff)).Rep A)
    (y : Ray ((Q.box (relief eff)).Rep A)) where
  app (t) : y.obj t ≅ x.pre (u.turn Q t)
  nat (s : Seg) (v) :
    (y.seg s).app v ≫ (app s.r).hom.app v =
      (app s.l).hom.app v ≫ x.map (u.edge Q s v)

def Coaches (x : (Q.box (relief eff)).Rep A)
    (y : Ray ((Q.box (relief eff)).Rep A)) : Prop :=
  Nonempty (u.Coaching x y)

abbrev Guides {C : DGCat.{0}} (S : Streak C) (x : (Q.box (relief eff)).Rep C.Obj) :=
  u.Coaches x (S.on x)

variable {u}
    {x z : (Q.box (relief eff)).Rep A}
    {y y' : Ray ((Q.box (relief eff)).Rep A)}

theorem Coaches.iso (b : u.Coaches x y) (i : x ≅ z) : u.Coaches z y := by
  obtain ⟨c⟩ := b
  refine ⟨⟨fun t => c.app t ≪≫ Graph.Rep.isoPre i _, fun s v => ?_⟩⟩
  change _ ≫ (c.app _).hom.app v ≫ i.hom.app _ = ((c.app _).hom.app _ ≫ i.hom.app _) ≫ _
  rw [← Category.assoc, c.nat, Category.assoc, i.hom.naturality, Category.assoc]

theorem Coaches.of_tracks (b : u.Coaches x y') (a : y.Tracks y') : u.Coaches x y := by
  obtain ⟨c⟩ := b
  obtain ⟨a⟩ := a
  refine ⟨⟨fun t => a.app t ≪≫ c.app t, fun s v => ?_⟩⟩
  have n : (y.seg s).app v ≫ (a.app s.r).hom.app v =
      (a.app s.l).hom.app v ≫ (y'.seg s).app v :=
    congrArg (fun f => f.app v) (a.nat s)
  change _ ≫ (a.app _).hom.app v ≫ (c.app _).hom.app v =
    ((a.app _).hom.app v ≫ (c.app _).hom.app v) ≫ _
  rw [← Category.assoc, n, Category.assoc, c.nat, Category.assoc]

theorem Coaches.tracks (b : u.Coaches x y) (b' : u.Coaches x y') : y.Tracks y' := by
  obtain ⟨a⟩ := b
  obtain ⟨c⟩ := b'
  refine ⟨⟨fun t => a.app t ≪≫ (c.app t).symm, fun s => ?_⟩⟩
  apply (cancel_mono (c.app s.r).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  ext v
  change _ ≫ (a.app _).hom.app v =
    (a.app _).hom.app v ≫ (c.app _).inv.app v ≫ (y'.seg s).app v ≫ (c.app _).hom.app v
  rw [a.nat, c.nat]
  congr 1
  exact (Iso.inv_hom_id_assoc (Graph.Rep.isoAt (c.app _) v) _).symm

theorem Coaches.post (b : u.Coaches x y) (F : A ⥤ B) : u.Coaches (x.post F) (y.post F) := by
  obtain ⟨a⟩ := b
  refine ⟨⟨fun t => Graph.Rep.isoPost (a.app t) F, fun s v => ?_⟩⟩
  have h := congrArg F.map (a.nat s v)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

variable (u) in
structure Steady (x : (Q.box (relief eff)).Rep A) : Prop where
  nat (s : Seg) {v w} (e : (Q.box (relief eff)).edge v w) :
    x.map ((u.turn Q s.l).map e) ≫ x.map (u.edge Q s w) =
      x.map (u.edge Q s v) ≫ x.map ((u.turn Q s.r).map e)
  half (s : Seg) (v) : x.map (u.edge Q s.L v) ≫ x.map (u.edge Q s.R v) =
    x.map (u.edge Q s v)


def Steady.ray (a : u.Steady x) : Ray ((Q.box (relief eff)).Rep A) where
  obj t := x.pre (u.turn Q t)
  seg s :=
    { app := fun _ => x.map (u.edge Q s _)
      naturality := a.nat s }
  half s := by ext v; exact a.half s v

theorem Steady.coaches (a : u.Steady x) : u.Coaches x a.ray :=
  ⟨⟨fun _ => .refl _, fun s v =>
    (Category.comp_id (x.map (u.edge Q s v))).trans (Category.id_comp _).symm⟩⟩

section Base

variable (u)

/-- At time zero, the turn is identity. -/
private theorem turn_zero_vert :
    relief.add eff (u.off 0) = Graph.Map.id _ := by
  rw [u.zero]
  have uniq (f g : (relief eff).Map (relief eff)) (h : f.obj = g.obj) : f = g := by
    cases f; cases g; cases h
    congr 1
    funext v w e
    exact @Subsingleton.elim (PLift _) _ _ _
  apply uniq
  funext d
  exact add_zero d

theorem base : Nonempty (x.pre (u.turn Q 0) ≅ x) := by
  unfold turn
  rw [turn_zero_vert]
  exact ⟨Graph.Rep.isoMk (fun _ => .refl _) (by
    intro v w e
    cases e <;> exact (Category.comp_id _).trans (Category.id_comp _).symm)⟩

end Base

section Move

/-- change d via equality -/
private def over (x : (Q.box (relief eff)).Rep A) (q : Q.Obj) {d d' : D} (e : d = d') :
    x.obj (q,d) ≅ x.obj (q,d') :=
  eqToIso (by rw [e])

private theorem over_horizontal {q q' : Q.Obj} (g : Q.edge q q') {d d'}
    (e : d = d') :
    x.map (.horizontal g d) ≫ (over x _ e).hom =
      (over x _ e).hom ≫ x.map (.horizontal g d') := by
  cases e
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem over_vertical (q : Q.Obj) {d d' b b'} (e : d = d') (e' : b = b')
    (p : (relief eff).edge d b) (p' : (relief eff).edge d' b') :
    x.map (.vertical q p) ≫ (over x _ e').hom =
      (over x _ e).hom ≫ x.map (.vertical q p') := by
  cases e; cases e'
  have h := @Subsingleton.elim (PLift _) _ p p'
  cases h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {D' : Type} [AddCommGroup D'] {eff' : D' → Prop} {Q' : Graph} {u' : Tilt eff'}
  (f : Q'.Map Q) (g : (relief eff').Map (relief eff))
  (e : ∀ d t, g.obj d + u.off t = g.obj (d + u'.off t))

include e

private def turnIso (x : (Q.box (relief eff)).Rep A) (t) :
    (x.pre (u.turn Q t)).pre (f.box g) ≅ (x.pre (f.box g)).pre (u'.turn Q' t) :=
  Graph.Rep.isoMk (fun v => over x _ (e v.2 t)) (by
    rintro _ _ (a | a)
    · exact over_horizontal (x := x) (f.map a) (e _ t)
    · exact over_vertical (x := x) (f.obj a) (e _ t) (e _ t) _ _)


theorem Coaches.reindex (b : u.Coaches x y) :
    u'.Coaches (x.pre (f.box g)) (y.map (Graph.Rep.preF (f.box g))) := by
  obtain ⟨a⟩ := b
  refine ⟨⟨fun t => Graph.Rep.isoPre (a.app _) _ ≪≫ turnIso f g e x t,
    fun s v => ?_⟩⟩
  change (y.seg s).app ((f.box g).obj v) ≫
        (a.app _).hom.app ((f.box g).obj v) ≫ (turnIso f g e x s.r).hom.app v =
      ((a.app _).hom.app ((f.box g).obj v) ≫ (turnIso f g e x s.l).hom.app v) ≫ _
  rw [← Category.assoc, a.nat, Category.assoc, Category.assoc]
  congr 1
  exact over_vertical (x := x) (f.obj v.1) (e v.2 s.l) (e v.2 s.r) _ _

theorem Guides.reindex {C : DGCat.{0}} {S : Streak C}
    {x : (Q.box (relief eff)).Rep C.Obj} (b : u.Guides S x) :
    u'.Guides S (x.pre (f.box g)) :=
  Coaches.reindex f g e b

end Move

theorem Guides.of_iso {C : DGCat.{0}} {S : Streak C}
    {x y : (Q.box (relief eff)).Rep C.Obj} (i : x ≅ y) (b : u.Guides S y) :
    u.Guides S x := by
  apply Coaches.of_tracks (Coaches.iso b i.symm)
  refine ⟨⟨fun t => Graph.Rep.isoPost i (S.obj t).h, fun s => ?_⟩⟩
  ext v
  exact (atV_nat (S.seg s) (i.hom.app v)).symm

end Tilt
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
