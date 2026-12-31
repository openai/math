module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mul
public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.DegreeTensorDefs

/-! Product interface. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Mosaic

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable {L : Type} [AddCommGroup L]
variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] [Tensor C] {X Y : C}

variable (a : Mosaic L X) (b : Mosaic L Y) (c : Mosaic L (X ⊗ₒ Y))

structure Mixes : Prop where
  mul (x d u e v) : (a.curve x d u).multiplies (b.curve x e v) (c.curve x (d+e) (u+v))
  total (x) : c.total x = len C Y * a.total x + len C X * b.total x

end Mosaic

/-- The tensor law for B. -/
class MixtureLaw [Phases] [Division] [TorsionData] [UnaryLaws] : Prop where
  reverse {L : Type} [AddCommGroup L]
    {C : Ac.{0}} [Space C] [Abel C] [Measured C] [Tensor C] [TensorMeasured C] [LengthComplete C]
    {X Y : C} {a : Mosaic L X} {b : Mosaic L Y} {c : Mosaic L (X ⊗ₒ Y)}
    (h : a.Mixes b c) (x : L) :
    (Sb.pair X Y).Reverse (a.degree x) (b.degree x) (c.degree x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
