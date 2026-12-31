module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Distance

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


/-- Also recording cheap gauges, useful for intrinsic length. -/
structure Funded (D : Venue L) : Prop where
  budget {V} (h : Cell V) {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    ∃ f : Gauge L.H, f.mass ≤ (s+ε) * (eta L).real V ∧
      ∀ x ∈ closure V, f.B.rank * s ≤ D.trace x f.U.quot s


def thread (D : Venue L) (f : Gauge L.H) (x : L.Pt) (t : ℝ) :=
  D.trace x f.U.quot t / f.B.rank

def Pins (D : Venue L) : Prop :=
  ∀ x {a d ε}, 0 < a → a ≤ d → 0 < ε → ∃ g, D.thread g x a = a ∧ D.thread g x d ≤ a + ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
