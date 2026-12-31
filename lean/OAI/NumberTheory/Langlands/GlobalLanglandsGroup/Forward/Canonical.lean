module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.URep.Class.Invariants

import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs

/-! Total choice of coefficient assignment for the closure. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Forward

open _root_.Filter

variable [Stabilizers K]

def Matches {n : ℕ} (π : UCusp F n) (x : URep.Class (ZF K ι)) : Prop :=
  ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, x.roots f⁻¹ = π.satake v

/-- Total choice, canonical on positive ranks once existence and uniqueness are proved. -/
@[instance_reducible, no_expose] def canonical : HasCoeff K where
  coeff {_} _ _ ι {_} π := Classical.epsilon (Matches K ι π)

theorem matches_canonical {n : ℕ} (π : UCusp F n) (h : ∃ x, Matches K ι π x) :
    Matches K ι π ((canonical K).coeff ι π) :=
  Classical.epsilon_spec h

end Forward
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
