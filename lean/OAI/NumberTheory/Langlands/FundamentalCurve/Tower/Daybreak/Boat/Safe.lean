module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
public import OAI.NumberTheory.Langlands.FundamentalCurve.MillAPI

/-!
Mixed bounds target and generic denominator deficiency target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

open Berth

variable (b : Boat T)
variable {X Y : B.R.NG}

abbrev leg (moving : Bool) (f : Mor X Y) :=
  cond moving (b.go f) (b.stay f)

/-- Orientation true: moving leg is the second factor p. -/
structure Turn (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (X Y : B.R.NG) where
  q : LieQuotient T.K
  m : Mill q
  A : Profile q.G
  C : Profile q.G
  i : Mor X m.wire
  p : Mor m.wire Y
  aim : Bool
  prov : m.Provides (roof T) A C i p
  cost : m.w = A.mass + C.mass

namespace Turn
variable (t : Turn T X Y)

abbrev main := cond t.aim t.A t.C
abbrev back := cond t.aim t.C t.A

abbrev compare (x y : (roof T).Z) :=
  (roof T).compareOp t.i t.p (cond t.aim x y) (cond t.aim y x)

abbrev quote := t.m.mult * (t.main.crossing t.back).mass

end Turn

abbrev roll (t : Turn T X Y) :=
  b.box.seq (b.leg (!t.aim) t.i) (b.leg t.aim t.p)

def Quoted : Prop :=
  ∀ {X Y} (t : Turn T X Y) {F}, (roof T).denoms.Has F t.compare → F ≤ b.P →
    gap ⊤ (b.box.ran (b.roll t)) = t.quote

variable [RankQuotients.{0}] [(roof T).CompactLaws] [(roof T).CompactReadLaws]

structure Safe : Prop where
  goes {X Y : B.R.NG} {f : Mor X Y} (hf : (roof T).wires.Strict f) :
    b.box.IsFn (b.hint.sp (b.go f))
  bound {X Y : B.R.NG} (t : Turn T X Y) :
    gap ⊤ (b.box.ran (b.box.seq (b.hint.sp (b.leg (!t.aim) t.i))
      (b.hint.sp (b.leg t.aim t.p)))) ≤ t.quote

def Shelters : Prop :=
  ∀ {H U K}, H ≤ b.P → K ≤ b.P → H.Guard U K →
    ENNReal.ofReal b.v ≤ (roof T).ground.duration U b.χ →
      (b.χ.glass b.v).sp (b.bar K) ≤ (b.χ.glass b.v).sp (b.bar H)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
