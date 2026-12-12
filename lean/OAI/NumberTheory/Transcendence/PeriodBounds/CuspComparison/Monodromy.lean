module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Theta
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.HeatFlow

/-! # Using homogeneity on the modular curve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy.Heat
open scoped MatrixGroups UpperHalfPlane

namespace SurfaceMetric.LevelThreeModel
variable (R : LevelThreeModel) (ι : Type)

/-- Monodromy of the homogeneity relation. -/
def mon (γ : deck R.p) : Matrix (ι × Bool) (ι × Bool) ℤ :=
  scene ι (R.gamma.symm γ).val

lemma mon_rep : IsIntegralRep (R.mon ι) where
  map_one := by
    classical
    unfold mon
    rw [map_one, OneMemClass.coe_one, scene_one]
    congr!
  map_mul := by
    classical
    -- derive Fintype ι from product if necessary
    intros _ x y
    have : Finite ι := Finite.of_injective (Prod.mk · false) (fun _ _ h => congrArg Prod.fst h)
    let := Fintype.ofFinite ι
    unfold mon
    rw [map_mul, Subgroup.coe_mul, scene_mul]
    congr!

end SurfaceMetric.LevelThreeModel

namespace StateSpace

variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]

/-- The bridge to energy and heat. -/
structure AdmissibleBalancedField (R : LevelThreeModel) (f : ℍ → ComplexState A t ι) : Prop where
  balanced : Balanced f
  lip : LocallyLipschitz f
  uniform : IsUniform (k := .hyp) f
  house : House R.g (R.mon ι) f
  admissible : Admissible R.g (monodromy A t (R.mon ι)) f
  ready : Ready (k := .hyp) R.g (tariff A t _) (monodromy A t (R.mon ι))

end StateSpace

open StateSpace

class CuspComparison.MonodromyFlowLaws : Prop where
  uniform [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
    {t : Therm} {ι : Type} [Finite ι] {f : ℍ → ComplexState A t ι}
    (h : Balanced f) : IsUniform (k := .hyp) f
  fixed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
    {t : Therm} {ι : Type} [Finite ι] {f g : ℍ → ComplexState A t ι}
    (h : Balanced f) (h' : Balanced g) (z w : ℍ) :
    dist (f z) (g z) = dist (f w) (g w)
  heated [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
    {t : Therm} {ι : Type} [Finite ι] {f : ℍ → ComplexState A t ι}
    (h : Balanced f) (hf : LocallyLipschitz f) (R : LevelThreeModel) :
    AdmissibleBalancedField R f
  simmers [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
    {t : Therm} {ι : Type} [Finite ι] {f : ℍ → ComplexState A t ι}
    {R : LevelThreeModel} (h : AdmissibleBalancedField R f) {s} (hs : 0 ≤ s) : AdmissibleBalancedField R (simmer f s)

namespace StateSpace.Balanced
export CuspComparison.MonodromyFlowLaws (uniform fixed heated)
end StateSpace.Balanced

namespace StateSpace.AdmissibleBalancedField
export CuspComparison.MonodromyFlowLaws (simmers)
end StateSpace.AdmissibleBalancedField

end OAI.NumberTheory.Transcendence.PeriodBounds
