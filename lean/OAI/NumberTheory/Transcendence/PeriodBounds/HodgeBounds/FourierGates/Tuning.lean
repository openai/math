module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LocalTests

/-!
# Recovering optical distance on a dense set

End of *Arithmetic estimates* §13.2. Uniform finite criterion.

One board and scale R and job, two pods. R in cell units.
The shifts (negative strikes) queried are from the specified set S,
assumed dense on at least the relevant interval. The criterion
compares those readings to δ * R/P for a fixed δ, and gives not
just test distances but calls uniformly up to requested accuracy.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison

variable [OperatorBounds] {K ι : Type} [Field K] {a : PrescribedBranch K} {w : Board ι} {X : Reg ι} {F F' : Pod ι}

namespace Optic

variable (o : Optic F a w X) (o' : Optic F' a w X)

/-- Volume difference, real by design; exactly the one in `Facts.calls`. -/
def read (v : ℝ) : ℝ := call o.I o.ref (-v) / w.P

/-- Within ε in normalized units (test distance and calls). -/
structure Close (R ε : ℝ) : Prop where
  gauge : |o.gauge - o'.gauge| ≤ ε * R
  calls t : |call o.I o.ref t - call o'.I o'.ref t| ≤ ε * R

end Optic

def Sufficient (M ε : ℝ) (s : Finset ℝ) (δ : ℝ) : Prop :=
  ∀ [OperatorBounds] {K ι : Type} [Field K] {a : PrescribedBranch K} {w : Board ι} {X : Reg ι} {F F' : Pod ι}
    (o : Optic F a w X) (o' : Optic F' a w X) (R : ℝ),
    0 < R → o.L ≤ M * R → o'.L ≤ M * R → o.Facts → o'.Facts →
      (∀ x ∈ s, |o.read (x * R) - o'.read (x * R)| ≤ δ * (R / w.P)) →
        o.Close o' R ε

class Tuning : Prop where
  sufficient (M ε : ℝ) (S : Set ℝ) : 0 ≤ M → 0 < ε →
    Set.Icc (-(2*M)) (2*M) ⊆ closure S →
      ∃ (s : Finset ℝ) (δ : ℝ), (s : Set ℝ) ⊆ S ∧ 0 < δ ∧ Sufficient M ε s δ

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
