module

public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.WireSys.Pull

/-! Viewing subobjects on wires embedded via a tensor functor. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

/-- The system with predicates all subobjects at images of wires.
See also `F.pp` and `F.rankPP` for additive functors. -/
abbrev wireSys (F : TFun C D) : WireSys C :=
  (WireSys.ofCategory D).pull F

end OAI.NumberTheory.Langlands.TFun
