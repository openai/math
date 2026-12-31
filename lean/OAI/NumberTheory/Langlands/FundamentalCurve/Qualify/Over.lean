module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn

/-!
# Compatibility with a quotient cover
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {E : B.R.wires.SubRightAct (TimeGroup H)} {q : G →ₜ* H}

structure Over (B : Base) [B.R.NeutralTensor]
    (D : B.R.wires.SubRightAct (TimeGroup G)) (E : B.R.wires.SubRightAct (TimeGroup H))
    (q : G →ₜ* H) : Prop where
  cover : IsCover B E
  onto : Function.Surjective q
  le : E.comp (TimeGroup.map q).toMonoidHom ≤ D

variable {A : B.R.N} {Y} (o : Over B D E q)
include o

theorem Over.mem (h : Member E A Y) : Member D A Y := o.le.1 (X := A) h

theorem Over.act (h : Member E A Y) (z) :
    turn D A z Y = turn E A (TimeGroup.map q z) Y :=
  (SubRightAct.eval_eq_of_le (X := A) o.le z h).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
