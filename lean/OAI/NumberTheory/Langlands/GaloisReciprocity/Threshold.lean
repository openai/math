module

public import OAI.NumberTheory.Langlands.CoreArch
public import OAI.NumberTheory.Langlands.Param.ParamGood
public import OAI.NumberTheory.Langlands.WeilHeight
public import OAI.NumberTheory.Langlands.UnitaryCore

/-!
# Height sharpening as a consequence

For a parameter on the arithmetic fundamental curve at unitary
normalization. No regularity, self-duality or padding required.
All good places.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [HasLoc K]

def Threshold : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (e : ClosureHom ℚ F)
    (P : Param (ZF K e)) (d : ℕ),
    P.Unitary →
    (∀ σ, ∀ a ∈ P.archWeights σ, ∃ m : ℤ, |m| ≤ d ∧ a = (2*m, 0)) →
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
      ∀ v, P.GoodAt v → ∀ z ∈ frobs K e v,
        (∀ j : ℤ, P.char (z ^ j) ∈ E) ∧
        ∀ x ∈ P.roots z, IsIntegral ℤ ((v.q : ℂ)^d * x) ∧
          weilHeight x ≤ 2*d*Real.log v.q

end OAI.NumberTheory.Langlands.GaloisReciprocity
