module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt
public import OAI.NumberTheory.Langlands.TimeGroup.Measure

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EvalOverlap
import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Contact measure
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open _root_.MeasureTheory

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Contact measure of a compact-place point. -/
def contact (L : T.Level) : L.CompactPt → Measure L.Z := fun x =>
  Classical.epsilon fun μ => FiniteOffOne μ ∧
    ∀ [SecondCountableTopology L.K] {r} {t : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape B.P r} {l : t.Label L.K},
      L.IsTape l → Contact.OverlapLaw μ t.mult
        (x.eval.tapeOverlap (B.compact x.label).canSpec l)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
