module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single

/-!
# AW(i) — statement
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep WeilDegree

variable [LocalWDData] {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F))

/-- Away purity for a weight summand. -/
structure AwayBlock (w : ℕ) : Prop where
  single (v : FinPlace F) (hv : v.p.val ≠ p) : SingleAwayProperties X v w
  good (v : FinPlace F) (hv : X.Good v) : X.WeightAt v w
  grade (v : FinPlace F) (hv : v.p.val ≠ p)
      (g : LocalWeil v.Comp) (hg : deg g = 1) (j : ℤ) :
    ∀ x ∈ ((X.wd v).gr j).roots g,
      0 ≤ (w:ℤ) - j ∧ (w:ℤ) - j ≤ 2*w ∧ IsIntegral ℤ x ∧
      HasAllNorm x ((v.q : ℝ) ^ (((w:ℝ)-j)/2))

/-- AW(i), including the decomposition and at-good-places assertion. -/
def AwayBlockTheorem : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {C : ℝ},
    X.TraceOK → X.ArithmeticBound ι E C →
    X.Weighted ι E C ∧ ∀ w, AwayBlock (X.weightBlock w) w

end OAI.NumberTheory.Langlands.WeightMonodromy
