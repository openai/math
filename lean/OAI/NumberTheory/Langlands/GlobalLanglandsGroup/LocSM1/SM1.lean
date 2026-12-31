module

public import OAI.NumberTheory.Langlands.Frob
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
public import OAI.NumberTheory.Langlands.DegreeOne

/-! Frobenius strong multiplicity one, via windows (class). See also `SM1Ext`. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open _root_.Filter

variable [HasLoc K]

class LocSM1 : Prop where
  unram {F : Type} [Field F] [NumberField F]
    {ι : ClosureHom ℚ F} (P : Param (ZF K ι)) :
      ∀ᶠ v in cofinite, (P.locFin v).Unramified
  hits {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F)
    {S : Set (FinPlace F)} (hS : S ∈ degreeOne F)
    {U : Set (ZF K ι)} (ho : IsOpen U) (hne : U.Nonempty) :
      ∀ᶠ t : ℝ in atTop, ∃ v ∈ S, ∃ g,
        (Multiplicative.ofAdd (-t), 1) * (g * aFrob K ι v * g⁻¹) ∈ U

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
