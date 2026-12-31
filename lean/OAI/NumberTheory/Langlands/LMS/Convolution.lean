module

public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Convolution property

See Paper 1 realization and Paper 7 wave-gaussian G7.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

universe u

/-- Displacement laws tensorize by convolution. -/
def Convolution {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) : Prop :=
  ∀ {A B} (x x' : S A) (y y' : S B),
    displacement (S.mul x y) (S.mul x' y') =
      (displacement x x').conv (displacement y y')

/-- Target statement: convolution is equivalent to centering of all mean-zero points. -/
def ConvolutionAPI : Prop :=
  ∀ {C : Ac.{u}} [Tensor C] [Rows C] (S : LMS C), S.Convolution ↔ S.Pure

end OAI.NumberTheory.Langlands.LMS
