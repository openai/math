module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.FRep.TraceDefs

/-!
# Interface: non-simple good-prime consequences
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.Filter

/-- Consequences of `GoodPrimeTheorem`. -/
class GoodPrimeConsequences [PeriodRings] : Prop where
  field {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric)
      (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ᶠ v in cofinite, RootsOver ι E (X.aFrobRoots v)
  weights {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) :
    ∃ s : Finset ℤ, ∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v, ∃ w ∈ s,
      HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))
  integral {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) (he : X.Effective) :
    ∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x
  goodWeight_iff {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) {w : ℤ} :
    X.GoodWeight w ↔
      ∀ Y : FRep _ _, Y.Simple → Y.IsSubquotient X → Y.arithWeight = w
  traceField {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric)
      (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ X.TraceField ι E
  integralBound {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric)
      (he : X.Effective) (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E, ∃ α : ℕ, X.IntegralBound ι E α

/-- Supplement using `AwayTheorem`: assertions at every good finite place. -/
class AwayConsequences [PeriodRings] : Prop where
  field {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric)
      (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ v, X.Good v → RootsOver ι E (X.aFrobRoots v)
  weights {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) :
    ∃ s : Finset ℤ, ∀ v, X.Good v → ∀ x ∈ X.aFrobRoots v, ∃ w ∈ s,
      HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))
  integral {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) (he : X.Effective) :
    ∀ v, X.Good v → ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x
  weight {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric)
      {w : ℤ} (hw : X.GoodWeight w) :
    ∀ v, X.Good v → ∀ x ∈ X.aFrobRoots v,
      HasAllNorm x ((v.q : ℝ) ^ ((w : ℝ) / 2))

end OAI.NumberTheory.Langlands.WeightMonodromy
