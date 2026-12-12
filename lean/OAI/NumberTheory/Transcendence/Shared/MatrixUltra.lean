module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Ultrametric matrix rings

Submultiplicativity of the entrywise norm. For instances use
`open scoped Matrix.Norms.Elementwise OAI.NumberTheory.Transcendence.MatrixUltra`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixUltra

open scoped Matrix.Norms.Elementwise

variable {R l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

scoped instance [NormedAddCommGroup R] [IsUltrametricDist R] :
    IsUltrametricDist (Matrix m n R) :=
  inferInstanceAs (IsUltrametricDist (m → n → R))

variable [NormedRing R] [IsUltrametricDist R]

theorem mul_norm (A : Matrix l m R) (B : Matrix m n R) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]

  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun _ _ => ?_)
  exact (norm_mul_le ..).trans (mul_le_mul
    A.norm_entry_le_entrywise_sup_norm B.norm_entry_le_entrywise_sup_norm
    (norm_nonneg _) (norm_nonneg _))

variable [DecidableEq n]

scoped instance : NormedRing (Matrix n n R) :=
  { Matrix.normedAddCommGroup, (inferInstance : Ring (Matrix n n R)) with
    norm_mul_le := mul_norm }

scoped instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (Matrix n n R) where
  toAlgebra := (inferInstance : Algebra K (Matrix n n R))
  norm_smul_le r x := norm_smul_le r x

end OAI.NumberTheory.Transcendence.MatrixUltra
