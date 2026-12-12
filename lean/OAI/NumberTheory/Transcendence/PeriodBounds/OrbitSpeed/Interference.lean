module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.MovingFrames

/-!
# Interference

The cross terms between different entries vanish (provided we don't
use opposite arrows simultaneously). Thus in such cases the cost accounting
is exact.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

open SurfaceEnergy
open scoped Matrix.Norms.Frobenius

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι ℂ

/-- Prices adding without interference. -/
structure NoInterference [Digit] {A : Arena} {t : Therm}
    (P : PairGauge) (f : ι → ComplexState A t Unit) (D : Dial F) : Prop where
  phase (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    let g := Matrix.diagonal u
    (StateSpace.cfamily f).wire g = StateSpace.cfamily f ∧
      ∀ a b a' b' : F, SemiconjBy g a a' → SemiconjBy g b b' →
        D.bill a' b' = D.bill a b
  hermitian (W : F) (h : ∀ i j, W i j ≠ 0 → W j i = 0) :
    D.bill (W + star W) (Complex.I • W + star (Complex.I • W)) =
      ∑ i, ∑ j, ‖W i j‖ ^ 2 * P.H (f i) (f j)
  hol (W K L : F) (h : ∀ i j, W i j ≠ 0 → W j i = 0)
      (hk : ∀ i j, i ≠ j → K i j = 0) (hl : ∀ i j, i ≠ j → L i j = 0) :
    D.bill (K + W) (L + Complex.I • W) =
      D.bill K L + ∑ i, ∑ j, ‖W i j‖ ^ 2 * P.X (f i) (f j)

end

def Flint : Prop :=
  ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
    {ι : Type} [Fintype ι] [DecidableEq ι] {P : PairGauge}, Matches P →
  ∀ f : ι → ComplexState A t Unit,
    (∀ i, (f i).Maxwell) → OrbitLip (StateSpace.cfamily f) →
  ∀ B : Form (ComplexState A t ι), Appraisal B →
  ∀ D, Formula general glCoord (StateSpace.cfamily f) B D →
    NoInterference P f D

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
