module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Dress
public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Act
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Revue
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Static reading and proxy slots -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma facing {E : Ac.{0}} {u v x y : E}
    (i : IsoA x u) (j : IsoA y v) (f : Mor u v) (g : Mor x y)
    (h : f ≫ₐ j.inv = i.inv ≫ₐ g) : i.hom ≫ₐ f = g ≫ₐ j.hom := by
  apply j.inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,j.hom_inv,h,raₐ% IsoA.hom_inv,Mor.seq_aid]

open Orch in
private lemma watch
    {A C E : Ac.{0}} [Tensor A] {S : Orch C A} {R : Orch E A}
    {M : Type} {c : Camera S R M} (k : c.Clear)
    {m n} (t : c.test m n) (a) (x) {y} (i : Mor y (S.obj a x))
    {z w}
    (p : z = (c.obs m).map i ≫ₐ ((c.bridge m).go a _).hom)
    (q : w = (c.obs n).map i ≫ₐ ((c.bridge n).go a _).hom) :
    (c.ray t).app y ≫ₐ w = z ≫ₐ (R.obj a).map ((c.ray t).app x) := by
  rw [p,q, ← raₐ% (c.ray t).natural i, k.ray_act, Mor.seq_assoc]

private lemma sitting {C E : Ac.{0}} (o : AF C E)
    {x y X : C} {u v : E}
    {g : Mor X y} {a : IsoA X x} {h : Mor x y}
    {i : Mor (o X) u} {j : Mor (o y) v} {m : Mor u v} {r : Mor (o x) u}
    (q : a.hom ≫ₐ h = g) (e : o.map g ≫ₐ j = i ≫ₐ m)
    (er : r = o.map a.inv ≫ₐ i) : o.map h ≫ₐ j = r ≫ₐ m := by
  rw [er,Mor.seq_assoc, ← e, ← raₐ% AF.map_seq, ← q,raₐ% IsoA.inv_hom]

private lemma transfer {C E : Ac.{0}} (o : AF C E)
    {x y X Y : C} {u v : E}
    {g : Mor X Y} {a : IsoA X x} {b : IsoA Y y} {h : Mor x y}
    {i : Mor (o X) u} {j : Mor (o Y) v} {m : Mor u v}
    {r : Mor (o x) u} {s : Mor (o y) v}
    (q : g ≫ₐ b.hom = a.hom ≫ₐ h)
    (e : o.map g ≫ₐ j = i ≫ₐ m)
    (er : r = o.map a.inv ≫ₐ i) (es : s = o.map b.inv ≫ₐ j) :
    o.map h ≫ₐ s = r ≫ₐ m := by
  have z : h ≫ₐ b.inv = a.inv ≫ₐ g := by
    apply a.hom_isIso.cancel_left.mp
    rw [← raₐ% q, IsoA.hom_inv, Mor.seq_aid, raₐ% IsoA.hom_inv]
  rw [er,es, ← raₐ% AF.map_seq,z, AF.map_seq,Mor.seq_assoc,e,Mor.seq_assoc]

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}

variable {f : Floor W} {c : Load W j} (s : c.rig.Start L m) (k : Key f.zoom)

local notation "G" => Rig.gauge c.rig L m
local notation "Y" => Scene.gen (U.stage L) m
local notation "X" => Graph.Rep.pre Y j

local notation "Cam" => k.cam U.test

namespace Player
open Orch
variable {s k} (P : Player s k)

private lemma lens (p y a) :
    ((P.mod p).move y a).inv =
      ((Cam).obs p).map (P.compare.move y a).inv ≫ₐ (((Cam).bridge p).go a _).hom := rfl

private lemma screen (x p h a) :
    (P.grow x p h a).hom =
      ((Cam).obs p).map (P.compare.move _ a).inv ≫ₐ
        ((Cam).bridge p).grow f.zip (s.frame x p h).hom a := by
  change ((P.mod p).move _ a).inv ≫ₐ _ = _
  erw [lens, Mor.seq_assoc]
  rfl

namespace Built
variable [CanvasLaw] {P} (b : P.Built)
include b

attribute [local irreducible] Play.post DMap.rep

lemma static (x) {a u} (m : W.arr a u) (h : W.stored.Supports c.bank m) : ∃ v, P.Sees x m v := by
  obtain ⟨w,r,n⟩ := b.halo
  obtain ⟨g,d,j⟩ := (b.enough.troupe s k).ready.shift r m h x
  obtain ⟨v,q⟩ := j.near (n x a) (n x u)
  refine ⟨v,fun p l => ?_⟩
  have a := d p l
  dsimp only [dress] at a
  erw [yes l, show f.zip.active = W.A from f.zoom.as_active] at a
  exact transfer ((Cam).obs p) q a (P.screen x p l _) (P.screen x p l _)

lemma seat {x a y} (u : c.rig.Mark x a y) :
    ∃ i : IsoA (P.act ((X).seat x) a) ((X).seat y), ∀ p h l,
      ((G).Γ p).map i.hom ≫ₐ (s.frame y p l).hom =
        (P.grow x p h a).hom ≫ₐ W.F.map (u.step p h l).hom := by
  obtain ⟨w,r,n⟩ := b.halo
  have e := (b.enough.troupe s k).ready
  have t := b.enough.acoustic.booth (b.enough.bills_clear s) (b.enough.runs s)
  obtain ⟨g,z⟩ := e.toWell.realize (badge s k u)
  obtain ⟨i,d⟩ := (n x a).trans (e.near r t.iso z)
  refine ⟨i,fun p h l => ?_⟩
  have v := z p h
  dsimp only [badge,dress] at v
  erw [yes l,yes h,yes h] at v
  exact sitting ((Cam).obs p) d v (P.screen x p h _)

lemma through {p q} (v : p ⟶ q) (o a) :
    ((P.mod p).move o a).hom ≫ₐ ((G).beam v).app _ =
      f.zoom.act.map (((G).beam v).app o) (aid a) ≫ₐ ((P.mod q).move o a).hom := by
  apply facing
  change _ = _ ≫ₐ (f.host.action f.sound).map _ _
  rw [action_aid]
  exact watch (b.enough.clear k s) v a _ (P.compare.move o a).inv
    (P.lens p o a) (P.lens q o a)

omit [CanvasLaw] in
lemma proxy (x a) :
    ∃ y, Nonempty (IsoA (P.act ((Y).seat x) a) ((X).seat y)) := by
  obtain ⟨w,r,n⟩ := b.halo
  obtain ⟨u,v,_⟩ := b.enough.rs.cover x
  obtain ⟨p,_⟩ := n u a
  exact ⟨_,⟨((P.act.right a).iso (acIso v).symm).trans p⟩⟩

theorem anchors : P.Anchors where
  static := b.static
  seat u := b.seat u
  through v := b.through v
  detect {x y a d} u v h := by
    obtain ⟨x,⟨i⟩⟩ := b.proxy x a
    obtain ⟨y,⟨j⟩⟩ := b.proxy y d
    have t := (b.enough.troupe s k).toWell
    apply i.inv_isIso.cancel_left.mp
    apply j.hom_isIso.cancel_right.mp
    apply b.enough.acoustic.inj_seed (b.enough.runs s)
    apply t.clear.sharp _ _ (t.lit x) (t.lit y)
    refine h.mono fun p l => ?_
    change ((G).Γ p).map _ = ((G).Γ p).map _
    erw [AF.map_seq,AF.map_seq,l, ← AF.map_seq, ← AF.map_seq]
    rfl

end Built
end Player
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
