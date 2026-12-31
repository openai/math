module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Comparing uniform finite channels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

variable {A D B : Type*}

/-- Holds with probability at least 1−ε (finite uniform counting). -/
def Usual (ε : ℝ) (p : A → Prop) : Prop :=
  ({a | ¬ p a}.ncard : ℝ) ≤ ε * Nat.card A

/-- The channels approximately agree, up to permuting the output.
This bounds total variation when the noise-to-output maps are injective. -/
def Close (ε : ℝ) (f g : A → D → B) : Prop :=
  ∃ e : Equiv.Perm B, Usual ε (fun a : A × D => ∃ d, e (f a.1 a.2) = g a.1 d)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
