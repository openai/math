module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Exhibition

/-! Diorama-to-exhibition convention. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Mirror Var

def Diorama.show
    {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Tensor C]
    {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] [Tensor D]
    {I : Type} {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] {x : I → C} {Z : D}
    (d : Diorama M Λ x Z) (τ : BaseToll Λ) : Exhibition Λ x Z where
  cell := d.l.cell
  land := d.land
  free := d.Free
  bid := d.s.Bid
  toll := wordToll τ

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
