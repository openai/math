module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AtLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.WireSys.Attained

/-! Section-packet generation. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Tower

class SectionGeneration : Prop where
  generate {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] [A.Unit]
    (U : T.D.sub.sys.Sub) (closed : U.AttainClosed)
    (const : (Level.full (T := T)).constants ≤ U)
    (H : Subgroup T.K) [H.Normal] (hh : IsClosed (H : Set T.K))
    (kernels : ∀ (s : Set T.K) (ms : MeasurableSet s),
      (∀ g ∈ H, ∀ x, x*g ∈ s ↔ x ∈ s) →
      ∀ (i : Box (1/50)) (u : NNReal), i.mass < u →
      U.mem (A.isTape.kernel u (i.bar ms))) :
    T.atLevel H ≤ U

end OAI.NumberTheory.Langlands.FundamentalCurve
