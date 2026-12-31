module

public import OAI.NumberTheory.Langlands.Pt
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal

/-!
# Points at levels

Abbreviations at arbitrary prime motion or level. Action on all points
via `D.actPoint`, on `Pt` via scalar action. See file Pt.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.PrimeMotion

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G] (m : PrimeMotion P G)

/-- All points. -/
abbrev Spec := m.D.Spec

/-- Nongeneric points. -/
abbrev Pt := m.D.Pt

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve.Tower.Level

open ArithmeticIntersections

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)

/-- All points. -/
abbrev Spec := L.D.Spec

/-- Nongeneric points. -/
abbrev Pt := L.D.Pt

end FundamentalCurve.Tower.Level

end OAI.NumberTheory.Langlands
