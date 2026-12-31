module

public import OAI.NumberTheory.Langlands.Profile.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet

/-! Plate realization on a sector of the tape. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal



namespace Atlas

/-- A cell on the plate. Denominator omitted in the row entry:
we only use this at exact width (zero denominator). -/
def plate (A : T.Atlas) [A.Valid] (i : J)
    (V : Profile.Cell T.K) (s : ℝ) (w : NNReal)
    {α β : Type} (h : α → (T.prod J).pred X) (v : β → T.unary.pred X) :
    Grid α β → (T.prod J).pred (X ⊗ₒ A.tapeWire w)
  | .row a => (T.prod J).ten.cyl _ (h a)
  | .col b => A.jet i w (V.layer s) (T.axis i (v b))
  | .mark u => (T.prod J).ten.lcyl X (A.kernel i w.property (V.layer s ⊓ V.layer u))

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
