module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Template
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Sail

/-!
# Padé movement

The cancellation property lets us realize moving sections on one band.
Interface for a fixed frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC

variable [Theory] {p : ℕ} [Fact p.Prime] {d : Type}

namespace Template

variable (P : Template p d)

/-- q evaluated at X. -/
def value (x : ℚ_[p]) : ℚ_[p] :=
  ∑ k ∈ Finset.range (P.L+1), x^k * P.q k

lemma value_zero : P.value 0 = 1 := by
  simp [value, Finset.sum_range_succ', P.low.1]

lemma continuous_value : Continuous P.value := by
  unfold value
  fun_prop

/-- Scalar target. -/
def y (g : Gp p) : Plus p :=
  P.value (param g) • P.θ

/-- Fixed defect for a column of offset r. -/
def defect (r : ℕ) : Matrix d d (Plus p) :=
  T p ^ r • P.Ω

variable [Fintype d] [DecidableEq d]

/-- Matrix target. -/
def x (ρ : Gp p →* Matrix d d ℚ_[p]) (r n : ℕ) (g : Gp p) : Matrix d d (Plus p) :=
  ((T p ^ r * P.y g) • 1 - param g ^ n • P.defect r) *
    (ρ g).map (algebraMap _ _)

end Template

variable [Fintype d] [DecidableEq d] {b : Band p}

/-- Movement of any cancellable template for F. -/
structure Movement (F : Frame b d) (ρ : Gp p →* Matrix d d ℚ_[p]) : Prop where
  scalar (P : Template p d) (N) (h : P.L ≤ N) :
    Sail b P.w N P.y
  matrix (P : Template p d) (r n N) (h : P.Cancels F r n N) (i j) :
    Sail b (P.w.up r) N (fun g => P.x ρ r n g i j)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
