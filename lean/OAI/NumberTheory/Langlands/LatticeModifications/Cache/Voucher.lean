module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Lease

/-! # Positive voucher

Static compatibility with the raw tolls, including through *any*
Go realization of a horizontal packet arrow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open _root_.CategoryTheory Supply PIT Emission Cuisine DG

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable [Serre.Available.{0}]

namespace Stand

variable (x U F m)

abbrev posGen : (x.garden U F m).grove.graph.Rep (venue x U F m).C.Obj :=
  Graph.Rep.row (gen x U F m) (0 : Idle)

abbrev mapGrain {a b} (ha : (x.garden U F m).Grown a) (hb : (x.garden U F m).Grown b)
    (r : (x.garden U F m).Arrow a b) :=
  @(posGen x U F m).map ⟨a, ha⟩ ⟨b, hb⟩ r

end Stand

namespace Perch

variable (h : Perch x U F G m)

abbrev run := cpx.ι h.seed

abbrev Edge (v w : h.seed) := h.hedgeX.Arrow v.grain w.grain

def runEdge {v w : h.seed} (e : h.Edge v w) : h.run.obj v ⟶ h.run.obj w :=
  h.run.map (Shuttle.catchEdge v w e)

abbrev program := h.billX.edict.program

open Trolley

def drive {v w : h.seed} (e : h.Edge v w) (p p' : h.tX.Packet)
    (f : MX (x.machine m) p.val.box p'.val.box) :
    Tape (x.machine m) (wx h v p) (wx h w p') :=
  let s := h.billX.stamp.batch
  (((e.shoot.mx.wl s).wr p.val.box).seq (f.wl (s.mul w.grain.box))).tape (x.viewer m).mask

variable {h} {M : Type} (a : h.Hull M)

/-- Arrow of the source under slot variation. -/
def Hull.cross {v w : h.seed} (e : h.Edge v w) {p p' : h.tX.Packet} (f : p ⟶ p') :=
  (a.SAt p).src.h.map (h.runEdge e) ≫
    (a.S.src.ob (h.run.obj w)).h.map (h.tX.gen.map f)

end Perch


namespace Trolley

variable {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
variable (t : Trolley h M)

open Stand


structure Voucher (a : h.Hull M) where
  Y (v p) : t.HotX v p → t.LeaseY v p ((a.SAt p).eval (h.run.obj v))
  X (v q) : t.HotY q → t.LeaseX v q ((a.T q).eval (h.run.obj v))
  moveY {v w p p'} (hv : t.HotX v p) (hw : t.HotX w p')
      (e : h.Edge v w) {f} (g : h.program.Go false p.val p'.val f) :
    ∃ r : h.hedgeY.Arrow (t.landY v p) (t.landY w p'),
      r.shoot = Freight.toll (h.drive e p p' f) t.sat ∧
      a.cross e (h.program.arrow p p' f) ≫ (Y w p' hw).iso.hom =
        (Y v p hv).iso.hom ≫
          mapGrain h.ey U G m (Y v p hv).here (Y w p' hw).here r
  moveX {v w q} (hq : t.HotY q) (e : h.Edge v w) :
    ∃ r : h.hedgeX.Arrow (t.landX v q) (t.landX w q),
      r.shoot = Freight.haul (t.wy q) e.shoot ∧
      (a.T q).src.h.map (h.runEdge e) ≫ (X w q hq).iso.hom =
        (X v q hq).iso.hom ≫
          mapGrain h.ex U F m (X v q hq).here (X w q hq).here r

end Trolley

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
