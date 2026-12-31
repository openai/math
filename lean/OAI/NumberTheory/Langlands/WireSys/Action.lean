module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import Mathlib.Data.EReal.Operations

/-!
# Properties of horizontal systems

Some basic predicates also used in the definition of a horizontal cover.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open ArithmeticIntersections

variable {R : Arith} [R.NeutralTensor]
variable {G : Type*} [Group G]

/-- Rational cuts (codes) are dense. -/
def Sub.CodesDense (U : R.wires.Sub) : Prop :=
  ∀ X : R.N, Dense { p : U.sys.pred X | R.wireDeg (U.incl p) ≠ ⊥ }

/-- The action scales degree. -/
def SubRightAct.ScalesDegree (a : R.wires.SubRightAct (TimeGroup G)) : Prop :=
  ∀ z ⦃X : R.N⦄ ⦃p : R.wires.pred X⦄, a.sub.mem p →
    R.wireDeg (a.eval z p) = TimeGroup.scale z * R.wireDeg p

variable {C : Ac} [Tensor C] {S : WireSys C}

/-- Action by the fiber group. -/
abbrev SubRightAct.fiber (a : S.SubRightAct (TimeGroup G)) : S.SubRightAct G :=
  a.comp (MonoidHom.inr ..)

end OAI.NumberTheory.Langlands.WireSys
