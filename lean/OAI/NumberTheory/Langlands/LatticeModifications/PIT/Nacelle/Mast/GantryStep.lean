module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.GantryMast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Lines
import OAI.NumberTheory.Langlands.AcReassociation

/-! # The mechanics during a live pair -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast
open DG Bench Thread Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {n : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {q : F.Prompt L n A} (m : Mast F.hedge q.c)

local notation "φ" => q.c.F
local notation "d" => q.c.active

abbrev strap (x a p h) :=
  (d).wl (q.wire x p h) (m.iso a).hom ≫ₐ (φ).map (q.step x (m.proxy a) p h).hom

abbrev say (q : F.Prompt L n A) {x y} (e : F.hedge.grove.edge x y) (k p hx hy) :=
  q.say (.horizontal e k) p hx hy

abbrev plus (x : F.seeds.Obj) (a) := F.plus x (m.proxy a)

lemma alive (a) (x p) (h : F.roll.live x p) : F.roll.live (m.plus x a) p :=
  (F.live x _ p).mpr h

variable [Rollout.Tools] (v : q.Valid)
include v

lemma insert_sq (x : F.seeds.Obj) {a b} (f : Mor (φ (q.c.via a)) (φ (q.c.via b)))
    (h) (p hx) :
    (d).wl (q.wire x p hx) f ≫ₐ (φ).map (q.step x b p hx).hom =
      (φ).map (q.step x a p hx).hom ≫ₐ say q (m.insert x.1 f h) x.2 p hx hx := by
  conv_lhs => rw [← (m.lift f h).property.2]
  apply v.good.clear.toGenuine.cross
  exact .of_forall fun i =>
    Rollout.step_add M i (F.stamp.batch i) (x.1.1.atom i) (p.val.box i) ((m.lift f h).val i)

lemma push_sq (x : F.seeds.Obj) {a b} (f : Mor a b) (p hx) :
    (d).wl (q.wire x p hx) ((φ).map f) ≫ₐ m.strap x b p hx =
      m.strap x a p hx ≫ₐ q.say ((m.car.deck _).push x f) p hx hx := by
  change _ = _ ≫ₐ say q (m.push x.1 f) x.2 p hx hx
  unfold push strap
  rw [Mor.seq_assoc, ← m.insert_sq v x, ← raₐ% Active.wl_seq, ← raₐ% Active.wl_seq,
    raₐ% IsoA.hom_inv]

variable {x y z : F.hedge.grove.V}

lemma seq (o : F.hedge.Open) (e : F.hedge.grove.edge x y) (f : F.hedge.grove.edge y z)
    (k p hx hy hz) :
    say q (Nacelle.thenDo o e f) k p hx hz = say q e k p hx hy ≫ₐ say q f k p hy hz := by
  unfold say Folio.Prompt.say Bench.Setting.Tinsel.renderArr
  rw [← v.good.clear.seq]
  apply v.good.clear.same
  exact .of_forall fun i => (Rollout.Tools.facts M i (F.stamp.batch i)).seq
    (e.shoot.val i) (f.shoot.val i) (p.val.box i)

attribute [local irreducible] Playbill.roll

set_option backward.isDefEq.respectTransparency.types false in
lemma pull_sq (e : F.hedge.grove.edge x y) (k a p hx hy) :
    (d).wr (say q e k p hx hy) a ≫ₐ m.strap (y,k) a p hy =
      m.strap (x,k) a p hx ≫ₐ
        say q (m.pull e a) k p (m.alive a (x,k) p hx) (m.alive a (y,k) p hy) := by
  have ux := m.alive a (x,k) p hx
  have uy := m.alive a (y,k) p hy
  obtain ⟨t,w,h,-⟩ := m.clean e a
  have hs : q.c.vault.holds (F.U.cls t) (say q e k p hx hy) :=
    v.good.clear.holds (.of_forall fun i =>
      (Rollout.Tools.facts M i (F.stamp.batch i)).support _ (p.val.box i) (w i))
  have c := q.c.vault.commute hs h disjoint_sdiff_self_right
  unfold Active.Commute at c
  let f : F.hedge.grove.edge
      (F.hedge.attach x (m.proxy a)) (F.hedge.attach y (m.proxy a)) := m.o.spectate e _
  have g := v.say_edge (x:=(x,k)) (y:=(y,k)) (.horizontal e k) (m.proxy a) p hx hy
  change (d).wr (say q e k p hx hy) (q.c.via (m.proxy a)) ≫ₐ
          (φ).map (q.step (y,k) (m.proxy a) p hy).hom =
        (φ).map (q.step (x,k) (m.proxy a) p hx).hom ≫ₐ say q f k p ux uy at g
  dsimp only [strap,pull]
  rw [seq v (y:=F.hedge.attach x (m.proxy a)) (k:=k) (p:=p) (hy:=ux),
      seq v (y:=F.hedge.attach y (m.proxy a)) (k:=k) (p:=p) (hy:=uy)]
  rw [Mor.seq_assoc, ← raₐ% m.insert_sq v (x,k), ← raₐ% Active.wl_seq,
      raₐ% IsoA.hom_inv]
  rw [← raₐ% g, ← raₐ% c, ← m.insert_sq v (y,k), ← raₐ% Active.wl_seq, raₐ% IsoA.hom_inv]

lemma vertical {a b} (e : (relief F.eff).edge a b) (p ha hb) :
    q.say (.vertical x e) p ha hb = aid _ := by
  have h := v.good.clear.passive (aid (q.l.wire (x,a) p ha))
  rw [AF.map_aid, AF.map_aid] at h
  refine Eq.trans ?_ h
  exact v.good.clear.same (.of_forall fun i =>
    ((Rollout.Tools.facts M i (F.stamp.batch i)).id (x.1.atom i) (p.val.box i)).trans
      (AF.map_aid _ _).symm)

lemma edge_sq {x y} (e : F.seeds.edge x y) (a p hx hy) :
    (d).wr (q.say e p hx hy) a ≫ₐ m.strap y a p hy =
      m.strap x a p hx ≫ₐ q.say ((m.car.deck _).edge e a) p (m.alive a x p hx) (m.alive a y p hy) := by
  cases e with
  | horizontal e k => exact m.pull_sq v ..
  | @vertical x b c e =>
    change _ = _ ≫ₐ q.say (.vertical (F.hedge.attach x (m.proxy a)) e) p
      (m.alive a (x,b) p hx) (m.alive a (x,c) p hy)
    rw [vertical v,vertical v]
    erw [Active.wr_aid,Mor.aid_seq,Mor.seq_aid]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Nacelle.Mast
