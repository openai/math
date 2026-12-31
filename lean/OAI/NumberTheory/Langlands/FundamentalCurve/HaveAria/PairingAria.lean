module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Note
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pennant.PennantStage
public import OAI.NumberTheory.Langlands.RenewalNarrow
public import OAI.NumberTheory.Langlands.LevelStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LWire

/-! # Critical+ranged slot move

Cf. P3 att:radix. On a pennant in a phase of multiplier one, at a
profile of a narrow low-cost tip, the slot at paid width is aligned
to a wire with the payment as target depth at the prime. Uniform in
pennant and bounded payment amount.

See also `ArithmeticIntersections.Tape.Label.Phase.CriticalPhase` for the evaluation in critical
width.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Tower Level Filter

class HaveAria : Prop where
  radix {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
      (h : l.RunSetup (T.motion q)) {g} (tip : l.Tip g 1)
      {p} (hp : p ∈ t.uses) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ⦃X : Pennant B.P r q.G⦄, X.Valid l (T.motion q) →
      ∀ ⦃m w : ℝ⦄, 0 ≤ m → m ≤ b → w + X.shift = (g n).mass + m →
        ∃ W : B.R.NG, (lie q).Move ((lie q).wire W)
          (X.slotH ((lie q).stage false) w (g n))
          ((lie q).note p m) ((lie q).note p ε) ε
