module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pin

/-!
# Reverse compact pin crossing

Complement to `Pin`: a reverse erosion condition which gives
the opposite containment, slot kernel forced into the pin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Filter _root_.MeasureTheory

namespace Contact

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]

def ErodesBack (E U f : Profile G) : Prop :=
  ∀ a z, 0 < E a → 0 < U z → E a + U z / scale (a * z⁻¹) ≤ f (a * z⁻¹)

end Contact

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

def Reverse [L.CompactLaws] (x : L.CompactPt) (d : L.CompactPt → ℝ) (f : Profile L.K)
    (s w : ℝ) : Prop :=
  ∃ U E, Contact.ErodesBack E U f ∧ E.mass ≤ w ∧ s ≤ U.fiber x x ∧
    d ≤ᵐ[L.compactLaw x.label] E.fiber x

namespace IsTape

variable {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)

/-- Laws at bounded dates. -/
structure PinReverseLaws [L.CompactLaws] [RankQuotients.{0}] (v : Option Nat.Primes) (w : NNReal)
    (d : L.CompactPt → ℝ) : Prop where
  eval (e : (B.compact v).Eval) {f : Profile L.K} (hf : f.mass ≤ w)
      {s} (hs : 0 ≤ s) (h : Reverse (L.compactPt v e) d f s w) :
    (L.evalRead v e s).sp (hl.kernel w f) ≤
      (L.evalRead v e s).sp ((hl.arc v).kernel w d)
  sector {p : B.R.Place} (hp : p.SectorOf (B.compact v))
      {f : Profile L.K} (hf : f.mass ≤ w) (hr : (t.T w).Rational (l.kernel w f))
      {s} (hs : 0 ≤ s) (h : ∀ e : p.Eval, Reverse (L.compactPt v (e.expand _)) d f s w) :
    (t.T w).sat (l.kernel w f) ≤
      (t.T w).sat (hl.pin v w d) ⊔
        (t.T w).shadow (p.path (-s) +ᵥ (t.T w).form)

end IsTape
end Tower.Level

class HavePinReverse : Prop extends HavePin where
  pinReverse {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {L : T.Level} {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {v w d} (hd : Arc.EndDate (L.compactLaw v) w d) {b} (hb : ∀ x, d x ≤ b) :
    hl.PinReverseLaws v w d

namespace Tower.Level.IsTape
export HavePinReverse (pinReverse)
end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
