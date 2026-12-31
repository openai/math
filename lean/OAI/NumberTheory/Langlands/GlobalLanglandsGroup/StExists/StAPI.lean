module

public import OAI.NumberTheory.Langlands.BZ.Steinberg
public import OAI.NumberTheory.Langlands.ArchGLDefs
public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr

/-!
# Globalization at a Steinberg place (over ℚ)

Input to `loc:steinberg` in Paper 6 and `lem:steinberg` in Paper 8.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands

open _root_.NumberField

structure StExists : Prop where
  untwisted (v : FinPlace ℚ) :
    ∃ π : UCusp ℚ 2, π.Centered ∧
    (π.loc v).toIrr = BZ.st₂ v.Comp ∧
    ∀ w : InfinitePlace ℚ, (π.loc w).WeightThree
  twisted (v : FinPlace ℚ) (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) :
    ∃ π : UCusp ℚ 2, (π.loc v).toIrr = (BZ.st₂ v.Comp).twist χ

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
