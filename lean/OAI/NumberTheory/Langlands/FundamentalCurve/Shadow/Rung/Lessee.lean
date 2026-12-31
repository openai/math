module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.LesseeTail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.LesseePair
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.LesseeMean
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.LesseeDebit
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.LesseeFrame

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}

theorem extra [L.CoreScores] [Stations L] [Spot B.R] [L.CompactLaws]
    [TraceKit B.R] [CompactSpace (Point L.H)] [L.LongWindow]
    (w : ∀ v, (B.compact v).weight = 1) (d : B.R.DescendsCuts) :
    L.ExtraScores where
  reg := regular L
  tail := tail L
  syl := sylvester L
  long := long L
  mean := mean L w
  purePair := pure_pair L d
  wireDebit := debit L
  hasDebit := L.frame_good.hasDebit (debit L)

