module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Weak
public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.Map

/-!
# Finite place comparison

Actual WD comparison for semisimple geometric representations.
Also includes the variant for a possibly nonsemisimple geometric
representation of a single weight: there we only assert the
equality of associated parameters (Frobenius-semisimplified level).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup

variable [PeriodRings] [LocalWDData]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

variable (K)

class FinMatch : Prop where
  actual : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal F)},
    X.Geometric → X.Semisimple → ∀ v : FinPlace F,
    ((X.wd v).map ι.toRingHom).cl = ((aut K e ι X).locFin v).wd
  toParam : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
    {X : FRep (QpBar p) (AbsGal F)} {w : ℤ},
    X.Geometric → X.HasWeight ι w → ∀ v : FinPlace F,
    ((X.wd v).map ι.toRingHom).toParam = (aut K e ι X).locFin v

end OAI.NumberTheory.Langlands.GaloisReciprocity
