module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidTotal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeLength

/-!
# The transverse length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


open Classical in
/-- Transverse torsion degree (fallback 0 if invalid). This includes the
wandering contribution, not just the purely residual contribution after
all the orbits. -/
def transverse : L.H.TorsionLength :=
  if h : IsTorsionSize (fun X => L.H.deg X -
      ∑' v, (B.compact v).total ((L.horiz false).realize.c X))
  then h.length
  else {
    toFun := fun _ => 0
    nonneg := by intros; exact le_rfl
    add := by intros; rw [add_zero]
    tensor := by intros; rw [mul_zero]
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
