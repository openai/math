module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth.BoothSource
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Watches.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity

/-!
# Perfect product samples
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open Cohom

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {y : J} {U : T.Screen y} {s : Seat U.F}
    (b : U.Booth s)
    (A : T.Atlas) [A.Valid]

/-- A candidate sample stamped at full capacity by observation in the active ambient. -/
structure Stamp {w} (hw : 0 < w) {X} (S : Sb (U.bundle X).obj)
    (p : (T.prod J).pred (A.wire hw.le ⊗ₒ X)) : Prop where
  stage : (T.stages (fun _ => b.L)).mem p
  watches : b.e.Watches A (b.focus A) hw.le (b.r.sub S) p
  size : U.R.capacity w S.obj ≤ rk p

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.Booth
