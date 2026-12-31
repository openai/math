module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fixture
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw

/-! # A fractionally carried sparse core across a movement

Only the static core vertices appear; dynamic seeding is separate.
 -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Supply Cache

/-- A core with an old endpoint (left) and a roof-valued new
endpoint. Pegs intended to be invertible after evaluation.
No extra choices (e.g. of denominators) on edges. -/
structure Wing (G H : Graph) where
  core : Graph
  left : core.Map G
  right : core.Obj → H.Obj
  peg {x y} : core.edge x y → H.edge (right x) (right x)
  tip {x y} : core.edge x y → H.edge (right x) (right y)

namespace Wing

variable {G H : Graph} (W : Wing G H) {C : Type} [SmallCategory C]

structure Carries (X : G.Rep C) (Y : H.Rep C) where
  iso x : X.obj (W.left.obj x) ≅ Y.obj (W.right x)
  isIso {x y} (e : W.core.edge x y) : IsIso (Y.map (W.peg e))
  commute {x y} (e : W.core.edge x y) :
    Y.map (W.peg e) ≫ (iso x).inv ≫ X.map (W.left.map e) ≫ (iso y).hom = Y.map (W.tip e)

end Wing

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}

section
variable (x U F m)

abbrev house := (x.venue U .direct F m).C
abbrev net := (x.garden U F m).grove.graph
abbrev pos : (net x U F m).Rep (house x U F m).Obj :=
  Graph.Rep.row ((x.scene U F m).gen .direct) (0 : Idle)

end

/-- Static sparse criterion. Widths match across the wing. -/
structure Crosses (α : house x U F m ⟶ house y V F n)
    (W : Wing (net x U F m) (net y V F n)) : Prop where
  fixture : Fixture _ (pos x U F m) W.left
  carries : Nonempty (W.Carries ((pos x U F m).post α.h) (pos y V F n))
  width (v) : (W.left.obj v).val.width = (W.right v).val.width

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
