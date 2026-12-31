module

public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Interface for P7 away theorem

See also `GoodPrimeTheorem` for a cofinite version at good places, which
is independent of the Jordan argument.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree

structure AwayProperties [PeriodRings] [LocalWDData] {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F)) : Prop where
  field (ι : AlgClosure ℚ →+* QpBar p) :
    ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
      ∀ v, X.Good v → RootsOver ι E (X.aFrobRoots v)
  weight (v) (hv : X.Good v) : ∀ x ∈ X.aFrobRoots v,
    HasAllNorm x ((v.q : ℝ) ^ ((X.arithWeight : ℝ) / 2))
  integral (he : X.Effective) (v) (hv : X.Good v) :
    ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x
  pure (v : FinPlace F) (hv : v.p.val ≠ p) : (X.wd v).Pure X.arithWeight
  fss (v : FinPlace F) (hv : v.p.val ≠ p) : (X.wd v).Fss
  integral_wd (he : X.Effective) (v : FinPlace F) (hv : v.p.val ≠ p)
      (g : LocalWeil v.Comp) (hg : 0 < deg g) :
    ∀ x ∈ (X.wd v).r.roots g, IsIntegral ℤ x

class AwayTheorem [PeriodRings] [LocalWDData] : Prop where
  away {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} :
    X.Geometric → X.Simple → AwayProperties X

end OAI.NumberTheory.Langlands.WeightMonodromy
