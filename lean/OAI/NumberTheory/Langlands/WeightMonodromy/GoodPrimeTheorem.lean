module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.WDSize

/-!
# Eventual good-place purity and integrality — interface

Intermediate toward Z:main, after identification of the center (Z:det).
Unlike the full away result, this input does not need Jordan bounds at
ramified places.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Filter

/-- Good-place statements, allowing finitely many exceptions. -/
structure GoodPrimeProperties [PeriodRings] {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F)) : Prop where
  weight_int : ∃ w : ℤ, X.arithWeight = w
  weight_nat (he : X.Effective) : ∃ w : ℕ, X.arithWeight = w
  field (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ᶠ v in cofinite, RootsOver ι E (X.aFrobRoots v)
  weight : ∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v,
    HasAllNorm x ((v.q : ℝ) ^ ((X.arithWeight : ℝ) / 2))
  integral (he : X.Effective) : ∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x

class GoodPrimeTheorem [PeriodRings] : Prop where
  simple {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Simple → GoodPrimeProperties X

end OAI.NumberTheory.Langlands.WeightMonodromy
