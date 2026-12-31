module

public import OAI.NumberTheory.Langlands.SlotsStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal

/-! # Stages at levels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.PrimeMotion

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] (m : PrimeMotion P G)

/-- Horizontal as a stage. -/
abbrev stage (close : Bool) := m.D.sub.stage close

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- Horizontal as a stage. -/
abbrev stage (close : Bool) := L.D.sub.stage close

end FundamentalCurve.Tower.Level

end OAI.NumberTheory.Langlands
