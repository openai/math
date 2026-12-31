module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs

/-!
# Pole bound interface for § pu:strict (finite places)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open _root_.NumberField

/-- A local consequence of comparing the global self-pair L-function to
the geometric one: no local pole at a real point ≥ 1. -/
def StrictInput (F : Type) [Field F] [NumberField F] (N : ℕ∞) : Prop :=
  ∀ (v : FinPlace F) {n : ℕ} [NeZero n], n ≤ N → ∀ (π : UCusp F n),
    let x := (π.loc (.finite v)).toIrr
    ∀ t : ℝ, 1 ≤ t → 0 ≤ (FiniteRS.pairL x x.dual).ord t

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
