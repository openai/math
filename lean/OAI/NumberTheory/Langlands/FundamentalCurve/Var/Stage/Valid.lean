module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Stability
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.VarReal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.VarPinned
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle

/-!
# Validity of a stage with horizons

Packaging the outputs that don't mention the arithmetic or seats.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel N] [Measured N]
variable [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]

structure Stage.Valid (S : Stage M N C) (H : S.Horizons) : Prop where
  laws : S.Laws
  pinned : H.Pinned laws
  ax : S.RealAX laws
  stable : S.Stable
  oracle : ∃ O : AlignCal.Oracle S, O.Valid

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

