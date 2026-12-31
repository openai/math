module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Rod
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Display ray actions -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open _root_.CategoryTheory DG Supply PIT Emission
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

namespace Focus
variable {x y : O.Seed}
variable {g : Focus O} {t : g.Window}

-- Stamp arrows act through the Look frame in each live packet.
private theorem performs
    (P : O.fol.bill.Laser g.gauge.ink (g.printOn t))
    {A : O.fol.bill.Multiplier x y}
    (h : O.fol.bill.Ray A) (p : O.Token) (hx hy) :
    ((O.fol.studio.test.observe _).map (g.onLook t A)).app p ≫ (g.ready.step y p hy).hom =
      (g.ready.step x p hx).hom ≫ g.gauge.ink.up.map (O.fol.bill.pays A p) := by
  have e := P.performs h p hx hy
  let F := (O.fol.studio.test.observe g.gauge.ink.metal.C)
  change ((F.map (O.fol.bill.act g.gauge.ink (g.printOn t) A)).app p ≫
      (F.map (t.inv.app y)).app p ≫ _) =
    ((F.map (t.inv.app x)).app p ≫ _) ≫ _ at e
  let i := (Graph.Rep.isoAt t x)
  have eq : (F.map (t.hom.app x)).app p ≫ (F.map (t.inv.app x)).app p = 𝟙 _ :=
    ((F.mapIso i).app p).hom_inv_id
  rw [onLook]
  change (F.map _).app p ≫ _ = _
  erw [F.map_comp,F.map_comp,NatTrans.comp_app,NatTrans.comp_app,
    Category.assoc,Category.assoc,e,Category.assoc,
    ← Category.assoc,eq,Category.id_comp]
  rfl

lemma hit
    (P : O.fol.bill.Laser g.gauge.ink (g.printOn t))
    {A : O.fol.bill.Multiplier x y}
    (h : O.fol.bill.Ray A) (p : O.Token) (hx hy)
    (row : g.gauge.view.map (O.fol.bill.pays A p) ≫ₐ g.l.row y p hy =
      g.l.row x p hx ≫ₐ g.l.read hx hy (O.fol.bill.stampMX A p.val)) :
    g.onWire t A p ≫ₐ g.frame y p hy =
      g.frame x p hx ≫ₐ g.l.read hx hy (O.fol.bill.stampMX A p.val) := by
  suffices g.onWire t A p ≫ₐ (g.ready.snap y p hy).hom =
      (g.ready.snap x p hx).hom ≫ₐ g.gauge.view.map (O.fol.bill.pays A p) by
    unfold frame
    erw [← Mor.seq_assoc, this, Mor.seq_assoc, row, ← Mor.seq_assoc]
    rfl
  let a := ((O.fol.studio.test.observe _).map (g.onLook t A)).app p
  let b := g.gauge.view.map (O.fol.bill.pays A p)
  let Y := g.gauge.Y
  have e : a ≫ₐ (g.ready.step y p hy).hom =
      (g.ready.step x p hx).hom ≫ₐ Y.rise.map b := performs P h p hx hy
  -- As in Ready.move
  change Y.H0.map a ≫ₐ Y.H0.map _ ≫ₐ _ = (_ ≫ₐ _) ≫ₐ _
  erw [← raₐ% AF.map_seq,e,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc]
  exact congrArg (Y.H0.map (g.ready.step x p hx).hom ≫ₐ ·) (g.ready.tails.settle.natural b)

end Focus
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
