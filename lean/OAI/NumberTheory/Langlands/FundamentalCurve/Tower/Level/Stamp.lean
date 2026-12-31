module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill
public import OAI.NumberTheory.Langlands.ToProfile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Workshop

/-!
# Target statements: graph gates

`fc:gates:construction`, `fc:gates:splitting`.
In addition to the workshop properties, make explicit the shape of
the gate produced — including split identifications with wires.
A mill with `m.w = ...` and both profiles of positive mass gives the
paper's construction by a composition of unaries: the `m.Provides`
data as in `OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Mill`. The extra retraction and
section give the
splittings.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level)

def Stamp {X : B.R.NG} (d : L.Z → L.Z → Mor X X) : Prop :=
  ∃ q : LieQuotient T.K, ∃ (m : Mill q) (A C : Pattern (TimeGroup q.G)),
    m.r = 1/50 ∧ m.l.Phase (T.motion q) ∧
    A.IsProfile ∧ C.IsProfile ∧
    0 < A.toProfile.mass ∧ 0 < C.toProfile.mass ∧
    m.w = A.toProfile.mass + C.toProfile.mass ∧
    ∃ (i : Mor X m.wire) (p : Mor m.wire X),
      m.Provides L A.toProfile C.toProfile i p ∧ d = L.compareOp i p ∧
      (∃ r, L.wires.score.Strict r ∧ i ≫ₐ r = aid _) ∧
      (∃ s, L.wires.score.Strict s ∧ s ≫ₐ p = aid _)

structure GateResults : Prop where
  gate {F U : Pattern L.Z} :
    F.IsProfile → F.Margin U → U.IsProfile → U ≠ 0 →
      ∃ g : L.denoms.Gate F U, L.Stamp g.op
  split {F U a b c : Pattern L.Z} :
    a.Triangle b c → a ≠ 0 → b ≠ 0 → c.Margin F →
    F.IsProfile → F.Margin U → U.IsProfile →
      ∃ g : L.denoms.Split F U a b, L.Stamp g.toGate.op

theorem workshop_of_gates (h : L.GateResults) : L.denoms.Workshop where
  gate f m u n :=
    let ⟨g, _⟩ := h.gate f m u n; ⟨g⟩
  split t a b c f m u :=
    let ⟨g, _⟩ := h.split t a b c f m u; ⟨g⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
