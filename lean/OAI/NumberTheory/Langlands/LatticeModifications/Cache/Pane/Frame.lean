module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-! Positive readings and movements used in constructing vouchers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}
    (t : Trolley h M)

abbrev Gilt := Pad t.HotX
abbrev Tint := {q // t.HotY q}
@[instance_reducible]
def sill := window h.tX.gen t.HotX

variable {t}

/-- Elementary step in the positive Pad. -/
structure Shift (a b : Gilt t) where
  e : h.Edge a.s b.s
  f : MX (x.machine m) a.x.val.box b.x.val.box
  go : h.program.Go false a.x.val b.x.val f

namespace Shift
variable {a b : Gilt t} (g : Shift a b)

abbrev arrow := h.program.arrow a.x b.x g.f

abbrev hom : a ⟶ b := ⟨Shuttle.catchEdge _ _ g.e, g.arrow⟩

abbrev shot := Freight.toll (h.drive g.e a.x b.x g.f) t.sat

end Shift

variable (h) (D : Stand.Gleaner x U m)

abbrev lookX := (h.glanceX D).rep
@[instance_reducible]
def seeX := see h.ex U F m D
@[instance_reducible]
def seeY := see h.ey U G m D

variable {h}

/-- The map obtained in X receipts: read a source movement, then
allow a packet movement. -/
@[instance_reducible]
def both {s z : h.X.Obj} (u : s ⟶ z) {p p' : h.tX.Packet} (f : p ⟶ p') :
    (seeX h D p).obj s ⟶ (seeX h D p').obj z :=
  (seeX h D p).map u ≫ ((lookX h D).ob z).h.map (h.tX.gen.map f)

variable [GeneralizedBooleanAlgebra M]

abbrev LX (q : Tint t) (v : h.seed) := t.LeaseX v q.val
abbrev LY (a : Gilt t) := t.LeaseY a.s a.x

def MovedX {q : Tint t} {v w : h.seed} {r s} (i : LX q v r) (j : LX q w s)
    (e : h.Edge v w) (u : r.src ⟶ s.src) : Prop :=
  ∃ k, k.shoot = Freight.haul (t.wy q.val) e.shoot ∧
    u ≫ j.iso.hom = i.iso.hom ≫ mapGrain h.ex U F m i.here j.here k

def MovedY {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) (g : Shift a b)
    (u : r.src ⟶ s.src) : Prop :=
  ∃ k, k.shoot = g.shot ∧
    u ≫ j.iso.hom = i.iso.hom ≫ mapGrain h.ey U G m i.here j.here k

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
