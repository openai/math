module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Height
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# First traces and rational effectivity

Height formulation with no embedding choice.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

class EffectivityTheorem [PeriodRings] : Prop where
  geometric {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (ok : X.TraceOK)
      (h : HeightCondition X.aFrobTrace (primeDensityPlaces F)) :
    X.Geometric
  effective {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (ok : X.TraceOK)
      (h : HeightCondition X.aFrobTrace (primeDensityPlaces F))
      (d : BoundedDen X.aFrobTrace (primeDensityPlaces F)) :
    X.Effective

/-- P7 `eff:02:rational` (absorbing the de Rham conclusion).
No stable lattice specified or needed. HT labels for rational coefficients
are read after scalar extension. -/
def RationalEffectivity [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (X : FRep ℚ_[p] (AbsGal ℚ)),
    X.IsContinuous → X.FinitelyRamified → X.Semisimple →
    HeightCondition X.aFrobTrace cofinite →
    (∀ᶠ v in cofinite, IsIntegral ℤ (X.aFrobTrace v)) →
    (X.baseChange (QpBar p)).Geometric ∧ (X.baseChange (QpBar p)).Effective

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
