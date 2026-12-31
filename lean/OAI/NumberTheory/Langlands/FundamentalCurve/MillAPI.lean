module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Crossing

/-!
# Outcomes of the comparison construction on two profiles

See `fc:gates:lower`, `fc:gates:upper`. For any mill with
identifications to wires as in our definition. Extended form useful
also at intermediate widths. We state the full compact-place cost.
Used also in Paper 3.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Level Contact
open scoped Ac ENNReal

variable {B : Base} {T : Tower B} [B.R.NeutralTensor] [SecondCountableTopology T.K]

namespace Mill.Provides

variable {L : T.Level} {q : LieQuotient T.K} {m : Mill q}
    {A C : Profile q.G} {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y}
    (h : m.Provides L A C i p)

abbrev π : L.K →ₜ* q.G := projOfLE h.below

def bill (x y : L.Z) (χ : L.ground.Pt) : ℝ≥0∞ :=
  ENNReal.ofReal m.mult * L.ground.D ((Pattern.crossing A C).pull h.π) x y χ

structure Outcome : Prop where
  source : L.wires.size X = m.mult * (m.w - C.mass)
  target : L.wires.size Y = m.mult * A.mass
  shift (x y) :
    m.Provides L (A.right (TimeGroup.map h.π x)) (C.right (TimeGroup.map h.π y))
      (L.wires.score.tr y i) (L.wires.score.tr x p)
  lower {F : Pattern (TimeGroup q.G)} :
    Erodes A F.toProfile C →
    L.ground.Tests L.wires.score.nu (F.pull h.π) (L.compareOp i p)
  /-- Sum fits, positive supports separate: full cost supremum,
    generic and wandering epic. -/
  separate (hw : A.mass + C.mass ≤ m.w) (x y : L.Z) :
    Disjoint (Function.support (A.right (TimeGroup.map h.π x)))
      (Function.support (C.right (TimeGroup.map h.π y))) →
    L.wires.Capped (fun _ => ∞) (h.bill x y) (L.compareOp i p x y)
  /-- With a cap we also have the cost on all windows from D on. -/
  upper (hw : A.mass + C.mass ≤ m.w) {U : Pattern (TimeGroup q.G)}
      (hc : Caps A C U.toProfile) (x y : L.Z) :
    (U.pull h.π) (x / y) = 0 →
    L.wires.Capped (L.ground.D (U.pull h.π) x y) (h.bill x y) (L.compareOp i p x y)
  shield (hw : m.w = A.mass + C.mass) {U : Pattern (TimeGroup q.G)} :
    Caps A C U.toProfile →
    L.wires.Shield (U.pull h.π) (L.compareOp i p)
  denom (hw : m.w = A.mass + C.mass) {U : Pattern (TimeGroup q.G)} :
    Caps A C U.toProfile → U.IsProfile →
    L.denoms.Has (U.pull h.π) (L.compareOp i p)

end Mill.Provides

class Level.MillLaws (L : T.Level) : Prop where
  outcome {q : LieQuotient T.K} {m : Mill q}
    {A C : Profile q.G} {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y}
    (h : m.Provides L A C i p) : h.Outcome

theorem Mill.Provides.outcome {L : T.Level} [L.MillLaws] {q : LieQuotient T.K}
    {m : Mill q} {A C : Profile q.G} {X Y : B.R.NG} {i : Mor X m.wire} {p : Mor m.wire Y}
    (h : m.Provides L A C i p) : h.Outcome :=
  Level.MillLaws.outcome h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveMill : Prop where
  works {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.MillLaws

attribute [instance] HaveMill.works

end OAI.NumberTheory.Langlands.FundamentalCurve
