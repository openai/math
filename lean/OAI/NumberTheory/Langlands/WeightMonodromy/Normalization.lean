module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.CommonDefs

/-!
# Reduction to effective constituents
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

section
variable [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
variable (a : TraceMember F) (E : IntermediateField ℚ (AlgClosure ℚ))

/-- Conclusions on weight components under an arithmetic bound. -/
structure EffectiveDecomposition (α : ℝ) : Prop where
  geometric : a.X.Geometric
  decomposition : a.X.Weighted a.ι E α
  good (v : FinPlace F) (hv : a.X.Good v) (w : ℕ) : (a.X.weightBlock w).Good v
  weight (w : ℕ) (v : FinPlace F) (hv : (a.X.weightBlock w).Good v) :
    (a.X.weightBlock w).WeightAt v w
  coeff (w : ℕ) (v : FinPlace F) (hv : (a.X.weightBlock w).Good v) (i : ℕ) :
    ∃ x ∈ E, IsIntegral ℤ x ∧ ((a.X.weightBlock w).charpoly v.aFrob).coeff i = a.ι x
  coeff_member (v : FinPlace F) (hv : a.X.Good v) (i : ℕ) :
    ∃ x ∈ E, IsIntegral ℤ x ∧ (a.X.charpoly v.aFrob).coeff i = a.ι x
  ht (w : ℕ) : (a.X.weightBlock w).Geometric ∧ (a.X.weightBlock w).HTRange 0 w

/-- Data on tensor classes, over any finite extension. Includes uniform models of
all WD pairs, over a field also serving as trace field. -/
structure CompatibleWithTraces : Prop extends Compatible a E where
  at_label {b : TraceMember F} : a.Agrees b →
    ∀ {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) {V}, b.Label f V →
      (∀ v, (b.X.galRes f).Good v → V.Good v) ∧
      (∀ v, V.Good v → ∃ x ∈ E, V.aFrobTrace v = b.ι x) ∧
      (V.Simple → ∃ w : ℤ, V.arithWeight = w ∧ ∀ v, V.Good v → V.WeightAt v w)
end

/-- prop:trace, and fields of rationality and definition as in cor:uniform-pairs. -/
structure ReductionToEffective [PeriodRings] [LocalWDData] : Prop where
  normalization {F : Type} [Field F] [NumberField F] (a : TraceMember F) :
    a.X.Geometric →
    a.Agrees a ∧ ∃ (d : ℤ) (E : IntermediateField ℚ (AlgClosure ℚ)) (α : ℝ),
      ∀ b, a.Agrees b → (b.X.tate d).IntegralBound b.ι E α
  effective {F : Type} [Field F] [NumberField F] (a : TraceMember F)
      (E : IntermediateField ℚ (AlgClosure ℚ)) (α : ℝ) :
    a.X.ArithmeticBound a.ι E α →
    a.Agrees a ∧ ∀ b, a.Agrees b → EffectiveDecomposition b E α
  uniform {F : Type} [Field F] [NumberField F] (a : TraceMember F) (ha : a.X.Geometric)
      (E : IntermediateField ℚ (AlgClosure ℚ)) (hE : FiniteDimensional ℚ E) :
    ∃ D : IntermediateField ℚ (AlgClosure ℚ),
      E ≤ D ∧ FiniteDimensional ℚ D ∧ CompatibleWithTraces a D
  rational {F : Type} [Field F] [NumberField F] (a : TraceMember F) (ha : a.X.Geometric)
      (E : IntermediateField ℚ (AlgClosure ℚ)) (hE : a.X.TraceField a.ι E) :
    ∀ v, RationalWD a.ι E (a.X.wd v)

end OAI.NumberTheory.Langlands.WeightMonodromy
