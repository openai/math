module

public import OAI.NumberTheory.Langlands.FRep.Data
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Satake
public import OAI.NumberTheory.Langlands.Param.Family
public import OAI.NumberTheory.Langlands.ParamFamily.Euler

/-!
# Pure Euler data bridge
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

/-- Literal equality between geometric and Langlands-parameter data,
in the raw normalization (the parameter is unitary after twist by w/2). -/
class PureBridge [PeriodRings] [LocalWDData]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] : Prop where
  aut_eq : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {w : ℤ},
    X.Geometric → X.HasWeight ι w → X.pureData ι w = (aut K e ι X).locFamily.euler

end OAI.NumberTheory.Langlands.GaloisReciprocity
