module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.Weights

/-!
# Weights of geometric representations via purity

These interfaces are for Papers 8,9. `GeoWeightPurity` handles
almost-all Frobenius radii, independent of coefficient comparison.
`WeightConjugation` also uses labelled recovery.
-/

public section

namespace OAI.NumberTheory.Langlands

class GeoWeightPurity [PeriodRings] : Prop where
  simple_weight
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    (hX : X.Geometric) (hs : X.Simple) (ι : QpBar p ≃+* ℂ) :
    ∃ j : ℤ, X.HasWeight ι j
  weightsIn_iff
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) (s : Set ℤ) :
    X.WeightsIn ι s ↔
      ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X →
        ∃ j ∈ s, Y.arithWeight = -(j : ℚ)
  arithWeight_eq
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {j : ℤ}
    (hX : X.Geometric) (hw : X.HasWeight ι j) (hpos : 0 < X.dim) :
    X.arithWeight = -(j : ℚ)
  finite_weights
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) :
    ∃ s, s.Finite ∧ X.WeightsIn ι s

class WeightConjugation [PeriodRings] : Prop where
  weight_conjugate
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hX : X.Geometric)
    {ι : QpBar p ≃+* ℂ} {j : ℤ} (hw : X.HasWeight ι j)
    (i : QpBar p →+* ℂ) {τ τ' : F →+* QpBar p}
    (h : ∀ x, i (τ' x) = star (i (τ x))) :
    X.ht τ' = (X.ht τ).map (-j - ·)

namespace FRep.Geometric

export GeoWeightPurity (simple_weight weightsIn_iff arithWeight_eq finite_weights)
export WeightConjugation (weight_conjugate)

theorem hasWeight_iff [PeriodRings] [GeoWeightPurity]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    (hX : X.Geometric) (ι : QpBar p ≃+* ℂ) (j : ℤ) :
    X.HasWeight ι j ↔
      ∀ Y : FRep (QpBar p) (AbsGal F), Y.Simple → Y.IsSubquotient X →
        Y.arithWeight = -(j : ℚ) := by
  rw [← weightsIn_singleton, hX.weightsIn_iff]
  simp

end FRep.Geometric
end OAI.NumberTheory.Langlands
