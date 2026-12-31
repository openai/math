module

public import OAI.NumberTheory.Langlands.AcBasic

/-! # Condition of being ℚ-linear -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- An additive category with uniquely divisible Hom groups. -/
class QLinear (C : Ac) : Prop where
  isIso_nsmul_aid : ∀ (X : C) (n : ℕ), 0 < n → (n • aid X).IsIso

end OAI.NumberTheory.Langlands
