module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness

/-!
# A tuple of loss profiles, their diagonal line and mask
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

abbrev Side (y : J) := {i // i ≠ y}
@[instance_reducible] def sideFin (y : J) : Fintype (Side y) := Fintype.ofFinite _
attribute [local instance] sideFin

abbrev Paint (T : Tower B) (y : J) := Side y → Profile T.K

def cost (f : Paint T y) : ℝ := ∑ i, (f i).mass

variable {e : T.Active y} (d : e.Diagonal) (A : T.Atlas) [A.Valid]

def pigment (f : Paint T y) : e.R.UnitForm := ∑ i, d.negative i.1 i.2 (f i)

def mask {w} (hw : 0 ≤ w) (f : Paint T y) :
    (T.prod J).pred (A.wire hw) :=
  Finset.univ.inf (fun i => A.kernel i.1 hw (f i))

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
