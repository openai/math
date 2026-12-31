module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.SubStage
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.LevelScalar
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Calibration

/-! Exact calibrators in restricted horizontal systems. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor]

/-- Restricted wires contain tape widths; cut system includes scalar horizontals. -/
structure Paid (W : WireClass B.R) (U : B.R.wires.Sub) : Prop where
  sub : B.D.sub ≤ U
  tape : ∃ t : Tape B.P (1/50), t.Valid ∧ t.Full ∧ W.HasTape t

class HavePaid : Prop where
  tight {B : Base} [B.Valid] [B.R.NeutralTensor] {W : WireClass B.R} {U : B.R.wires.Sub}
    (h : Paid W U) (v) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ g : Gauge (W.horiz U false).R, g.Tight (W.horiz U false).realize.toTMap (B.compact v) s t

end OAI.NumberTheory.Langlands.FundamentalCurve
