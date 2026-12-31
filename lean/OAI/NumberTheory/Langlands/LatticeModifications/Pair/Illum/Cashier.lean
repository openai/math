module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Relit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure

/-!
# Camera casting into a Payee
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Salaire

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I} {F : Face}
variable {O : Objective (f.years I) U F m} {g : Focus O}

structure Cashier (g : Focus O) where
  berth (x : Sheet (f.press m).N O.D) :
    Mor (g.l.view (O.reader.obj x)) (meal U (f.lamp m) x.box)
  via (a : O.Seed) (q : O.Token) (h : O.fol.roll.live a q) :
    berth (O.fol.bill.plate a q.val) = g.l.row a q h ≫ₐ (g.slate a q h).solo.hom

namespace Cashier
variable (x : Cashier g)

/-- Use viewer to relight the year, as an illusory Payee. -/
@[instance_reducible]
def actor : Payee (f.years I) U m F where
  D := O.D
  ι := O.ι
  head := O.head
  orders := O.orders
  obj p := g.l.view (O.reader.obj p)
  map _ _ f := g.l.view.map (O.reader.map _ _ f)
  berth := x.berth
  mode := O.c

lemma relight : x.actor.studio = O.fol.studio.relight (H := bowl U (f.lamp m)) g.l.view := rfl

lemma seat (a q) (h : x.actor.live a q) :
    x.actor.seat a q = g.l.row a q h ≫ₐ (g.slate a q h).solo.hom :=
  x.via a q h

lemma frame (a q) (h : x.actor.live a q) :
    (g.ready.snap a q h).hom ≫ₐ x.actor.seat a q =
      g.frame a q h ≫ₐ (g.slate a q h).solo.hom := by
  rw [x.seat a q h]
  exact (Mor.seq_assoc (g.ready.snap a q h).hom (g.l.row a q h) (g.slate a q h).solo.hom).symm

lemma once (l : Lens g) (q) (h : x.actor.live O.root q) :
    (l.cells q h).read.hom ≫ₐ (g.ready.snap _ q h).hom ≫ₐ x.actor.seat _ q =
      (l.photo q h).once := by
  erw [x.frame _ _ h, ← Mor.seq_assoc, (l.cells _ _).via]
  rfl

lemma valid (sharp : g.Sharp) {k} (h : O.fol.studio.Valid O.L k) :
    x.actor.studio.Valid x.actor.head.cone k :=
  h.relit (H := bowl U (f.lamp m)) sharp.scale.exact

lemma monic (sharp : g.Sharp) {a q} (h : x.actor.live a q) :
    (x.actor.seat a q).Monic := by
  rw [x.seat _ _ h]
  obtain ⟨r,e⟩ := sharp.split _ _ h
  refine Mor.Monic.seq (Mor.Monic.of_seq (g := r) ?_) (IsoA.hom_monic _)
  erw [e]
  exact (IsoA.refl _).hom_monic

open _root_.CategoryTheory

lemma test (sharp : g.Sharp) {a q r} (hq : x.actor.live a q) (hr : x.actor.live a r)
    (d : q ⟶ r) :
    x.actor.roll.map a d ≫ₐ x.actor.seat a r =
      x.actor.seat a q ≫ₐ mealMap U (f.lamp m) (x.actor.testTape a d) := by
  erw [x.seat _ _ hr, x.seat _ _ hq,
    ← Mor.seq_assoc, sharp.ray a d hq hr, Mor.seq_assoc, Mor.seq_assoc,
    Slate.solo_meal (g.slate _ _ hq) (g.slate _ _ hr)]
  rfl

lemma seed (sharp : g.Sharp) {a b q} (ha : x.actor.live a q) (hb : x.actor.live b q)
    (d : x.actor.B.seeds.edge a b) :
    x.actor.roll.stroke d q ≫ₐ x.actor.seat b q =
      x.actor.seat a q ≫ₐ mealMap U (f.lamp m) (x.actor.seedTape d q) := by
  erw [x.seat _ _ hb, x.seat _ _ ha,
    ← Mor.seq_assoc, sharp.stroke d q ha hb, Mor.seq_assoc, Mor.seq_assoc,
    Slate.solo_meal (g.slate _ _ ha) (g.slate _ _ hb)]
  rfl

end Cashier

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
