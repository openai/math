module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.WireSys.Act

/-! Tangent stabilizer of a horizontal wire system. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open ArithmeticIntersections

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Monoid G]

/-- The element stabilizes every cut at the tangent. -/
def TanStab (D : R.wires.SubRightAct G) {v : R.Place} (s : Arith.Specialization v)
    (e : v.Eval) (z : G) : Prop :=
  ∀ (X : R.N) (p : R.wires.pred X), D.sub.mem p →
    e.tanDist s (R.ofN X) p (D.eval z p) = 0

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
