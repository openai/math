module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valued.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Laser
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus

/-!
# Reading expanded edges

`Gauge` readings already come with live isos ("chart") on generators.
View also the extra `Ray` arrows from Bright in this very frame.
We use an iso `t` onto shadow:
`LookFrame`, the one in Bright for reading through an expansion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open _root_.CategoryTheory DG Supply Emission PIT Studio
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

namespace Focus

variable (g : Focus O)

abbrev Window :=
  Expanse.LookFrame O.fol.studio g.gauge.ink O.L O.c

variable (t : g.Window)

/-- Chart brought to the vertices in the shadow. -/
def printOn : O.fol.bill.PrintFrame g.gauge.ink :=
  g.ready.chart.ofIso (Graph.Rep.isoPost t.symm _)

/-- Just add all rays to the native seed edges. -/
def withRays
    (h : O.fol.studio.test.Feasible g.gauge.ink.metal.C) :
    O.fol.studio.Expanse g.gauge.ink where
  feasible := h
  edge x y := O.fol.seeds.edge x y ⊕ {a : O.fol.bill.Multiplier x y // O.fol.bill.Ray a}
  showEdge := Sum.elim (O.fol.studio.shadow g.gauge.ink).map
    (fun a => O.fol.bill.act g.gauge.ink (g.printOn t) a.1)
  includeEdge := Sum.inl
  show_include _ := rfl

variable {x y : O.Seed}

abbrev onLook (A : O.fol.bill.Multiplier x y) :
    g.gauge.look.obj (O.gen.obj x) ⟶ g.gauge.look.obj (O.gen.obj y) :=
  t.hom.app x ≫
  O.fol.bill.act g.gauge.ink (g.printOn t) A ≫
  t.inv.app y

abbrev onWire (A : O.fol.bill.Multiplier x y) (p : O.Token) :
    Mor (g.Γ p (O.gen.obj x)) (g.Γ p (O.gen.obj y)) :=
  g.gauge.Y.H0.map
    (((O.fol.studio.test.observe _).map (g.onLook t A)).app p)

/-- Literal restriction property in this frame, on horizontal
multipliers even if not edges of the generator quiver. -/
def Hits : Prop :=
  ∀ {x y : O.Seed} (A : O.fol.bill.Multiplier x y), O.fol.bill.Ray A →
    ∀ (p : O.Token) (hx : O.fol.roll.live x p) (hy : O.fol.roll.live y p),
      g.onWire t A p ≫ₐ g.frame y p hy =
        g.frame x p hx ≫ₐ g.l.read hx hy (O.fol.bill.stampMX A p.val)

end Focus

namespace Objective

variable (O)

abbrev bands : Graph := O.fol.hedge.grove.graph

abbrev across (p : O.D) {x y} (w : O.bands.edge x y) :
    O.fol.seeds.edge (x,p) (y,p) :=
  @Graph.BoxEdge.horizontal O.bands (relief O.head.eff) x y w p

/-- Any Ray becomes native at the price of a horizontal denominator. -/
def Change : Prop :=
  ∀ (p : O.D) {x y : O.bands.Obj} {a : O.fol.bill.Multiplier (x,p) (y,p)},
    O.fol.bill.Ray a →
    ∃ (z : O.bands.Obj) (w : O.bands.edge y z) (m : O.bands.edge x z),
      IsIso (O.gen.map (O.across p w)) ∧
      O.fol.bill.Ray (O.fol.bill.grove.mx _ (O.across p w)) ∧
      O.fol.bill.grove.mx _ (O.across p m) =
        a.seq (O.fol.bill.grove.mx _ (O.across p w))

end Objective
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
