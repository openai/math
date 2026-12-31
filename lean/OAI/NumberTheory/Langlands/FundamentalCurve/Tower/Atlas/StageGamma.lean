module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead

/-!
# Γ stays in stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
    {J : Type} [Finite J] {X : B.R.N}

theorem Atlas.stages_Γ (A : T.Atlas) [A.Valid] (y : J) {w} (hw : 0 ≤ w)
    {L : J → T.Level} {p : (T.prod J).pred X} (hp : (T.stages L).mem p) :
    (T.stages L).mem (A.Γ y hw p) := by
  rw [mem_stages] at hp ⊢
  intro i
  by_cases h : i = y
  · subst i
    exact T.const_le_stage y (L y) (A.Γ_const y hw p)
  specialize hp i
  rw [mem_stage] at hp ⊢
  intro k hk
  rw [← A.Γ_actAt h, hp k hk]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
