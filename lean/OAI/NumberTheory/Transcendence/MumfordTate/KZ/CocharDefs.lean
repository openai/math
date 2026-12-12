module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Uniqueness of the Hodge cocharacter up to conjugacy.

We use even the definition by action on the associated graded (rather
than requiring specifying a splitting separately).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Filter Topology


open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

/-- A cocharacter acting with exponent i on grⁱ. -/
structure GrSplitting (F : ℤ → Submodule ℂ (n → ℂ)) (μ : ℂˣ →* GL n ℂ) : Prop where
  regular : Regular μ
  act (i : ℤ) (v : n → ℂ) : v ∈ F i →
    ∀ t, (μ t).val *ᵥ v - (t:ℂ)^i • v ∈ F (i+1)

def CocharacterClass : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ} {I : Type}
    (X : RSys K I n) (h : HT → I), X.IsMHS h →
    ∃ μ : ℂˣ →* GL n ℂ, (∀ t, X.T (h (t, 1)) = μ t) ∧
      GrSplitting (X.F h) μ ∧
      ∀ ν : ℂˣ →* GL n ℂ, (∀ t, ν t ∈ X.mt h) → GrSplitting (X.F h) ν →
        ∃ g ∈ X.mt h, ∀ t, ν t = g * μ t * g⁻¹

end OAI.NumberTheory.Transcendence.Groups
