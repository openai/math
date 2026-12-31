module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactArc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit

/-!
# The compact pin crossing rule

A compact pin (one rational place) is an arc kernel, on the tape wire.
We use the same cut in ambient wires; see `pin`.
Under a pressure condition relative to an active slot,
the pin is forced into the slot kernel on evaluation.
This yields a sector version in terms of shifts of forms.

The pressure hypothesis can be tested on the support of the slot profile.
Using spanning bands of many periods with efficiency tending to one,
it holds eventually for thin slot tests and a pin on a clopen
sector, through any slightly shorter duration.
For a prime, one can also use full efficiency with span below one period.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter _root_.MeasureTheory

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

/-- Pressure condition at one compact point.
Through nonnegative duration `s`.
Use `Contact.exists_spanSafe`, `Contact.spanSafe_discrete`.
-/
def Pressure [L.CompactLaws] (x : L.CompactPt) (d : L.CompactPt → ℝ) (f : Profile L.K) (s : ℝ) : Prop :=
  ∃ U E, Contact.Erodes f U E ∧ s ≤ U.fiber x x ∧
    E.fiber x ≤ᵐ[L.compactLaw x.label] d

namespace IsTape

variable {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)

/-- Arc kernel in ambient cuts; use for end dates fitting the width. -/
abbrev pin (v : Option Nat.Primes) (w : NNReal) (d : L.CompactPt → ℝ) : (t.T w).Cut :=
  L.D.sub.incl ((hl.arc v).kernel w d)

/-- Laws at bounded dates. -/
structure PinLaws [L.CompactLaws] [RankQuotients.{0}] (v : Option Nat.Primes) (w : NNReal)
    (d : L.CompactPt → ℝ) : Prop where
  clear : (t.T w).Clear (hl.pin v w d)
  eval (e : (B.compact v).Eval) {f : Profile L.K} (hf : f.mass ≤ w)
      {s} (hs : 0 ≤ s) (h : Pressure (L.compactPt v e) d f s) :
    (L.evalRead v e s).sp ((hl.arc v).kernel w d) ≤
      (L.evalRead v e s).sp (hl.kernel w f)
  sector {p : B.R.Place} (hp : p.SectorOf (B.compact v))
      {f : Profile L.K} (hf : f.mass ≤ w) (hr : (t.T w).Rational (l.kernel w f))
      {s} (hs : 0 ≤ s) (h : ∀ e : p.Eval, Pressure (L.compactPt v (e.expand _)) d f s) :
    (t.T w).sat (hl.pin v w d) ≤
      (t.T w).sat (l.kernel w f) ⊔
        (t.T w).shadow (p.path (-s) +ᵥ (t.T w).form)

end IsTape
end Tower.Level

class HavePin : Prop extends HaveCompactArc where
  pinLaws {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {v w d} (hd : Arc.EndDate (L.compactLaw v) w d) {b} (hb : ∀ x, d x ≤ b) :
    hl.PinLaws v w d

namespace Tower.Level.IsTape
export HavePin (pinLaws)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
