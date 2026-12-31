module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing.WingSignal
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Tolls
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection

/-! # The wing of a projector -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Emission.Projector

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {P : Projector x y b}

namespace Blade

variable (a : P.Admits)

def sale {c d : x.core.V} (e : x.core.edge c d) : P.Sale (c := c.val) (d := d.val) e :=
  (a.sale c d e).some

abbrev wing : Wing x.grove.graph y.grove.graph where
  core := x.core.graph
  left := x.includeGraph
  right c := y.includeGraph.obj (a.image c)
  peg e := (sale a e).den
  tip e := (sale a e).num

theorem sold {c d : x.core.V} (e : x.core.edge c d) :
    Sold P c.val d.val e.shoot ((wing a).peg e).shoot ((wing a).tip e).shoot :=
  sold_sale (sale a e)

variable {C D : Type} [SmallCategory C] [AddCommGroup D] {eff : D → Prop}
variable {X : (x.seeds eff).Rep C} {Y : (y.seeds eff).Rep C}

/-- Use a signal carry on core seeds at fixed yaw. -/
def carried (c : (a.signal eff).Carry (X.pre (x.take eff)) (Y.pre (y.take eff)))
    (i : D) :
    (wing a).Carries (X.row i) (Y.row i) where
  iso v := c.iso (v,i)
  isIso e := c.isIso (.horizontal (G := x.core.graph) (H := relief eff) e i) (sale a e)
  commute e := c.commute (.horizontal (G := x.core.graph) (H := relief eff) e i) (sale a e)

variable {T : Type} [SmallCategory T]
variable {R : Roll (x.seeds eff) T C} {S : Roll (y.seeds eff) T C}

/-- Use a signal yoke on core seeds at fixed yaw. -/
def yoke (z : (a.signal eff).Yoke (R.pre (x.take eff)) (S.pre (y.take eff)))
    (i : D) :
    (wing a).signal.Yoke
      ((R.pre (Graph.row _ (relief eff) i)).pre (wing a).left)
      (S.pre (Graph.row _ (relief eff) i)) where
  iso v := z.iso (v,i)
  natural v _ _ := z.natural (v,i)
  isIso e _ := z.isIso (.horizontal (G := x.core.graph) (H := relief eff) e i) (sale a e)
  commute e _ := z.commute (.horizontal (G := x.core.graph) (H := relief eff) e i) (sale a e)

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
