module

public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import Mathlib.NumberTheory.NumberField.CMField

/-!
# P7 away statements: purity, integrality and semisimplicity

For a geometric irreducible, arithmetic Frobenius at every place away
from the coefficient prime; also semisimplicity with trace hypotheses
instead of geometricity. Statements of Z:main and FS:thm:A.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.NumberField WeilDegree

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F))

open LocalWeil

/-- Actual Galois action of elements of nonzero degree. -/
def ActualFss : Prop :=
  ∀ (v : FinPlace F), v.p.val ≠ p → ∀ g : LocalWeil v.Comp, deg g ≠ 0 →
    Module.End.IsSemisimple ((X.loc v).ρ (toGalois _ g))

/-- FS:thm:A. -/
def FrobeniusSemisimplicity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (_ : X.TraceOK)
    (t : ℤ) (ι : AlgClosure ℚ →+* QpBar p)
    (E : IntermediateField ℚ (AlgClosure ℚ)) (C : ℝ),
    (X.tate t).ArithmeticBound ι E C → ActualFss X

variable [PeriodRings] [LocalWDData]

/-- Z:main conclusion. The integrality bounds are stated with any extrema
bounds, so in particular can take the min and max. -/
structure AwayMainProperties : Prop where
  weight_int : ∃ w : ℤ, X.arithWeight = w
  cm (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ),
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧ IsCMField E ∧
      ∀ (v : FinPlace F), v.p.val ≠ p → ∀ (g : LocalWeil v.Comp), deg g = 1 →
      ∀ n, ∃ a ∈ E, ((X.loc v).charpoly (toGalois _ g)).coeff n = ι a
  integral (a b : ℤ) (hr : X.HTRange a b)
      (v : FinPlace F) (hv : v.p.val ≠ p) (g : LocalWeil v.Comp) (hg : deg g = 1) :
    ∀ x ∈ (X.loc v).roots (toGalois _ g),
      IsIntegral ℤ ((v.q : QpBar p) ^ (-a) * x) ∧ IsIntegral ℤ ((v.q : QpBar p) ^ b / x)
  pure (v : FinPlace F) (hv : v.p.val ≠ p)
      (g : LocalWeil v.Comp) (hg : deg g = 1) :
    ∀ j, ∀ x ∈ ((X.wd v).gr j).roots g,
      HasAllNorm x ((v.q : ℝ) ^ (((X.arithWeight : ℝ) - j) / 2))
  good (v : FinPlace F) (hv : X.Good v) (g : LocalWeil v.Comp) (hg : deg g = 1) :
    ∀ x ∈ (X.loc v).roots (toGalois _ g),
      HasAllNorm x ((v.q : ℝ) ^ ((X.arithWeight : ℝ) / 2))
  semisimple : ActualFss X

/-- Z:main. -/
def AwayMain : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)),
    X.Geometric → X.Simple → AwayMainProperties X

end OAI.NumberTheory.Langlands.WeightMonodromy
