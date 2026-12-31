module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet

/-!
# From unary tape cuts to a vertical axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Atlas

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {J : Type} [Finite J] (A : T.Atlas) [A.Valid]

structure AxisUnary (y : J) : Prop where
  kernel (w : NNReal) (f : Profile T.K) :
    T.axis y (A.isTape.kernel w f) = A.kernel y w.property f
  sections (w : NNReal) {X} (x : T.unary.pred X) :
    T.axis y (A.isTape.sections w x) = A.sections y w.property (T.axis y x)
  jet {w : NNReal} {f : Profile T.K} (hf : f.mass ≤ w) {X} (x : T.unary.pred X) :
    T.axis y (A.isTape.jet w f x) = A.jet y w f (T.axis y x)

end Tower.Atlas

class HaveAxisUnary : Prop extends HaveVertical, HaveUnaryTape where
  axisUnary {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J]
    (A : T.Atlas) [A.Valid] (y : J) :
    A.AxisUnary y

namespace Tower.Atlas
export HaveAxisUnary (axisUnary)
end Tower.Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve
