module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Look
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Perfect wire observations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    (A : T.Atlas) [A.Valid] (e : T.Active y)

variable (v : T.Z) {w : ℝ} (hw : 0 < w)

/-- A perfect sample, paying the full Euler value. -/
structure Perfect {X} (U : Sb (e.F.bundle X).obj)
    (p : (T.prod J).pred (A.wire hw.le ⊗ₒ X)) : Prop where
  look : Look A e v hw U p
  pays : e.R.chi (w * scale v) U.obj ≤ scale v * rk p


end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
