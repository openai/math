module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure

/-! Existence shorthand for specialization. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure

open FundamentalCurve

theorem existsTower : ∃ (B : Base) (_ : B.Valid) (T : Tower B), T.Valid := by
  obtain ⟨B, hB⟩ := HaveBase.valid
  have := HaveTower.proved
  obtain ⟨T, hT⟩ := HaveTower.valid B
  exact ⟨B, hB, T, hT⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Closure
