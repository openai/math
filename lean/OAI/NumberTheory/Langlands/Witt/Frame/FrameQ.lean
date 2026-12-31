module

public import OAI.NumberTheory.Langlands.Witt.Frame

/-!
# Frame is a ℚ-algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.Frame

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

instance : Algebra ℚ (Frame p R) :=
  ((algebraMap ℚ_[p] (Frame p R)).comp (algebraMap _ _)).toAlgebra

end OAI.NumberTheory.Langlands.Witt.Frame
