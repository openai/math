module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffDefs
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import OAI.NumberTheory.Langlands.Param

/-!
# Compatibility with global correspondence, per marked place

Input to epsilon and uniqueness arguments, from the per-place construction
(P6 occurrence).
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [HasCoeff K]

class WeakRec : Prop where
  finite {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : FinPlace F) :
    ∃ r : ScRec v.Comp,
      (∀ {n : ℕ} [NeZero n] (π : UCusp F n),
        (coeff K ι π).toParam.locFin v = r.extend (π.loc v).toIrr) ∧
      (∀ σ, ((r.equiv σ).toParam.sp 0).artin =
        (FiniteRS.pairConductor σ.toIrr (.ofChar 1) : ℝ))
  arch {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
    {n : ℕ} [NeZero n] (π : UCusp F n) (v : InfinitePlace F) :
    (coeff K ι π).toParam.locInf v = (π.loc v).archParam

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
