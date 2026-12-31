module

public import OAI.NumberTheory.Langlands.MaximalCM
public import OAI.NumberTheory.Langlands.Slope
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.DegreeOne
public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.SplitGenericPlaces

/-!
# The labelled recovery theorem for geometric representations: statement
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter

section
variable {F : Type} [Field F] [NumberField F]
  [PeriodRings] {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F))

/-- Labels can be read for every valuation and embedding inducing `v`. -/
structure FRep.LabelledAt (v : FinPlace F) : Prop where
  good : X.Good v
  alg : ∀ x ∈ X.aFrobRoots v, IsAlgebraic ℚ x
  roots {ℓ : ℕ} [Fact ℓ.Prime] (hv : v.p.val = ℓ) (P : QpBar p →+* QpBar ℓ)
    {τ} (hτ : τ ∈ v.labelFiber P) :
      (X.aFrobRoots v).map (padSlope v.q P) = (X.ht τ).map Int.cast

end
namespace WeightMonodromy

/-- The labelled recovery theorem (`thm:labelled` in Paper 7), effectivity criterion,
descent, conjugation, and comparison across representations. Arithmetic Frobenius
and weight throughout; cyclotomic label +1. -/
class LabelledAPI [PeriodRings] : Prop where
  recover {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) :
      ∀ᶠ v in splitGenericPlaces F, X.LabelledAt v
  /-- Test for effectivity. The split-prime, power-saving condition suffices; the forward
  direction is even true cofinitely on all places (and without a multiplier). -/
  effective_iff {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    (l : Filter (FinPlace F)) (lower : splitGenericPlaces F ≤ l) (upper : l ≤ cofinite) :
      X.Effective ↔ ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in l, IsIntegral ℤ (m * X.aFrobTrace v)
  descent {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    {τ τ' : F →+* QpBar p} (h : ∀ x ∈ maximalCM F, τ x = τ' x) :
      X.ht τ = X.ht τ'
  conjugate {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (hs : X.Simple)
    {w : ℤ} (hw : X.arithWeight = w) (i : QpBar p →+* ℂ)
    {τ τ' : F →+* QpBar p} (h : ∀ x, i (τ' x) = star (i (τ x))) :
      X.ht τ' = (X.ht τ).map (w - ·)
  compare {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    {p' : ℕ} [Fact p'.Prime] {Y : FRep (QpBar p') (AbsGal F)} (hY : Y.Geometric)
    {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar p'}
    (h : ∀ᶠ v in degreeOne F, SameRoots ι ι' (X.aFrobRoots v) (Y.aFrobRoots v))
    (τ : F →+* AlgClosure ℚ) :
      X.ht (ι.comp τ) = Y.ht (ι'.comp τ)

end WeightMonodromy
end OAI.NumberTheory.Langlands
