module

public import OAI.NumberTheory.Langlands.Tensor.BasicAdelic

/-!
# Existence with height
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

open _root_.NumberField

/-- Existence of a homogeneous Euclidean geometric price satisfying the
height condition. -/
def EuclideanHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X],
    ∃ H : Price X K, H.MetricLaw .trivial ∧ H.Homogeneous ∧ H.HeightBound

/-- Euclidean case before field extension. -/
def EuclideanBasic : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X],
    BasicAdelic X .all

end OAI.NumberTheory.Langlands.Tensor
