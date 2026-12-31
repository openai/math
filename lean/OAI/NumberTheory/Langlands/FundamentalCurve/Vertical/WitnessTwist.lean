module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WitnessAdd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Diagonal path twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

variable {e : T.Active y} (d : e.Diagonal)

theorem d_witness {X : e.R.G} (p : Pattern T y) (M : Form X) (u) :
    (witnessLine d p +ᵥ M).d u = M.d u + ↑(p.weight * rk u) := by
  let D : e.R.Twist := ⟨witnessLine d p, witnessLine d (-p),
    by rw [← witnessLine_add,add_neg_cancel,witnessLine_zero]⟩
  have h : D.deg = p.weight := deg_witnessLine d p
  change (D.form +ᵥ M).d u = _
  conv_lhs => rw [← M.form_rep, ← Bundle.form_twist, Bundle.d_form, Bundle.d_twist, h]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
