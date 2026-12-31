module

public import OAI.NumberTheory.Langlands.HeckeChar.HeckeLine
public import OAI.NumberTheory.Langlands.LocalEuler
public import OAI.NumberTheory.Langlands.HeckeChar.Euler

/-!
# P3 Hecke comparison law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    [Stabilizers K] [FullLocal K]
    {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F) (χ : HeckeChar F) (hχ : χ.IsUnitary)

/-- P3: Xη is `picX`; its dual (the L-function coefficient) is this. -/
abbrev picE := (χ.picX K ι hχ).val.dual

/-- Proposition hecke:comparison (at any chosen lifts) + equality of Euler data. -/
structure Comparison : Prop where
  roots {v : FinPlace F} (P : Prolong K ι v) :
    ((χ.picE K ι hχ).toParam.comp P.locFin).eulerRoots = (χ.localComponent v).roots
  conductor {v : FinPlace F} (P : Prolong K ι v) :
    ((χ.picE K ι hχ).toParam.comp P.locFin).artin = (χ.localComponent v).conductor
  arch {v : InfinitePlace F} (P : Prolong K ι v) :
    ((χ.picE K ι hχ).toParam.comp P.locInf).shifts = (χ.localComponent v.toPlace).shifts
  euler : (χ.picE K ι hχ).euler = χ.euler

class Comparisons : Prop where
  comparison {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      (χ : HeckeChar F) (hχ : χ.IsUnitary) : Comparison K ι χ hχ

end OAI.NumberTheory.Langlands.HeckeChar
