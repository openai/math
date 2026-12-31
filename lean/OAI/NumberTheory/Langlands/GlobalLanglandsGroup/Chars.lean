module

public import OAI.NumberTheory.Langlands.GlobalDefs
public import OAI.NumberTheory.Langlands.LocalChar.Unramified

/-!
# Character globalization and approximation (Paper 6)

Statement for the Hecke-character input to pu:globalization and divisor separation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

/-- Globalize a unitary character at one finite place, unramified at all other finite places.
Also approximate finitely many arbitrary unitary characters, exactly matching any one.
Here approximation means a norm twist of arbitrarily small frequency. -/
structure CharacterExtension (F : Type) [Field F] [NumberField F] : Prop where
  single (v : FinPlace F) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) :
    ∃ ψ : HeckeChar F, ψ.IsUnitary ∧ ψ.localComponent v.toPlace = χ ∧
      ∀ w : FinPlace F, w ≠ v → (ψ.localComponent w.toPlace).Unramified
  approx (S : Finset (Place F)) (χ : ∀ v : Place F, LocalChar v.Comp)
      (hχ : ∀ v, (χ v).IsUnitary) (u : Place F) (hu : u ∈ S) (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : HeckeChar F, ψ.IsUnitary ∧ ψ.localComponent u = χ u ∧
      ∀ v ∈ S, ∃ t : ℝ, |t| < ε ∧
        ψ.localComponent v = χ v * LocalChar.normPow v.Comp (t * Complex.I)

/-- Over ℚ, extend a finite-order unitary character at any single finite place while
keeping all archimedean components trivial (ramification elsewhere allowed). -/
def RatCharacterExtension : Prop :=
  ∀ (v : FinPlace ℚ) (χ : LocalChar v.Comp), χ.IsUnitary →
    (∃ m : ℕ, 0 < m ∧ χ ^ m = 1) →
    ∃ ψ : HeckeChar ℚ, ψ.IsUnitary ∧ ψ.localComponent v.toPlace = χ ∧
      ∀ w : NumberField.InfinitePlace ℚ, ψ.localComponent w.toPlace = 1

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
