module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI

/-!
# Root comparison interface for § pu:reflect (finite places)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (N : ℕ∞)

/-- Comparison of local factors when the second input is tempered
at this place. -/
def Reflect : Prop :=
  ∀ {n m : ℕ} [NeZero n] [NeZero m], n ≤ N → m ≤ N →
    ∀ (π : UCusp F n) (τ : UCusp F m) (v : FinPlace F),
      (τ.loc (.finite v)).toIrr.Tempered →
      (coeff K ι π * coeff K ι τ).euler.roots v =
        FiniteRS.pairRoots (π.loc (.finite v)).toIrr (τ.loc (.finite v)).toIrr

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
