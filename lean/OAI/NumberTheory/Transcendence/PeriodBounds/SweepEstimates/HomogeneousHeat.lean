module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Monodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.DensityPrimitive
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields

/-!
# Heat backing for homogeneous fields in §§F9, G5
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped UpperHalfPlane MatrixGroups

section

variable [Digit] {A : Arena} {t : Therm} {ι : Type}
variable [Fintype ι] [DecidableEq ι]

local notation "X" => ComplexState A t ι

/-- Admissible domain of simmer as J-heat; cost in comparison frame `d`.
Here B can be *any* E.15 price form (DensityPrimitive condition).
The equation at zero is included via the equation for all s ≥ 0. -/
structure Steams (R : LevelThreeModel) (σ : deck R.p →* (X ≃ᵢ X)) (f d : ℍ → X) : Prop where
  ready {B : Form X} (h : ∀ hc : Coast R.g R.p, StateSpace.DensityPrimitive (.shore R.g hc) B) :
    Ready (k := .hyp) R.g B σ
  start : Admissible R.g σ f
  current {s : ℝ} (hs : 0 ≤ s) : Admissible R.g σ (StateSpace.simmer f s)
  price {B : Form X} (h : ∀ hc : Coast R.g R.p, StateSpace.DensityPrimitive (.shore R.g hc) B)
      {s : ℝ} (hs : 0 ≤ s) :
    B.J R.p (StateSpace.simmer f s) = StateSpace.price R.p (StateSpace.simmer d s)

/-- The full heat interpretation including change of frame. -/
structure Cavity (R : LevelThreeModel) : Prop where
  coast : Coast R.g R.p
  [complete : CompleteSpace X]
  [disk : DiskSpace X]
  [pure : PureSpace X]
  canonical : ∀ hc : Coast R.g R.p,
    StateSpace.DensityPrimitive (.shore R.g hc) (StateSpace.tariff A t (ι × Bool))
  atReef :
    ∃ σ : deck R.p →* (X ≃ᵢ X),
      (∀ γ x, σ (R.gamma γ) x = x.act (scene ι (γ.val : SL(2, ℝ)))) ∧
      ∀ f : ℍ → X, StateSpace.Balanced f → LocallyLipschitz f → Steams R σ f f
  frame (M : Matrix (ι × Bool) (ι × Bool) ℝ) (hM : M.det ≠ 0) :
    ∃ σ : deck R.p →* (X ≃ᵢ X),
      (∀ γ x, (σ (R.gamma γ) x).act M = (x.act M).act (scene ι (γ.val : SL(2, ℝ)))) ∧
      ∀ (f d : ℍ → X), (∀ z, (f z).act M = d z) → StateSpace.Balanced d → LocallyLipschitz d →
        Steams R σ f d ∧
        ∀ s : ℝ, 0 ≤ s → ∀ z, (StateSpace.simmer f s z).act M = StateSpace.simmer d s z

end

class Valve : Prop where
  cavity [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {ι : Type}
      [Fintype ι] [DecidableEq ι] (R : LevelThreeModel) : Cavity (A := A) (t := t) (ι := ι) R

open Vec

/-- Direct reading also in the original basis. -/
class PairValve : Prop where
  pair [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} (R : LevelThreeModel) :
    ∃ σ : deck R.p →* (ComplexState A t Bool ≃ᵢ ComplexState A t Bool),
      (∀ γ x, σ (R.gamma γ) x = x.wire (wireRot γ.val)) ∧
      ∀ a b : ComplexState A t Unit, Arc a b → Steams R σ (pairDisk a b) (disk a b)

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
