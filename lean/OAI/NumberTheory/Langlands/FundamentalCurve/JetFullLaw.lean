module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law

/-!
# Jet law at arbitrary levels

Interface, including the full level: generic codimension is
integrated local colength times the multiplier. The `JetLevelAPI`
also gives setup, e.g., for generic jet properties.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Jet

class JetLevelLawAPI : Prop extends JetLevelAPI where
  jetLaw {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {r : ℝ} {t : Tape B.P r} {L : T.Level} {l : t.Label L.K}
    (hl : L.IsTape l) (γ : ReturnGerm B.P)
    {port : Port r} {w : ℝ} {f : Profile L.K} (fit : port.Fits w f)
    {A : B.R.Bundle} (hA : A.Neutral) :
    JetLaw.Law L.sample γ t.mult (port.F l w) f (jet l L.sample port w f A)

namespace Tower.Level.IsTape

export JetLevelLawAPI (jetLaw)

end Tower.Level.IsTape

end OAI.NumberTheory.Langlands.FundamentalCurve
