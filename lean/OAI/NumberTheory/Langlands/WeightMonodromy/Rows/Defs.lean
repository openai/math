module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Matrix.Mul

/-!
# Normalized integral rows

This API packages the "rows and columns" half Lemma J-rows,
for reuse by several trace arguments. The core data are:

* A row vector at each group element. Coordinates chosen so these include the standard basis.
* Actions lifting translation.
* A Gram pairing of rows, factoring the normalized weighted-trace class function.

Row, column are modeled as vectors over the field, not integer subring; integral means
sup-norm ≤ 1 and primitive means sup-norm = 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

/-- Normalized rows and pairing for a class function (`coeff`). -/
structure Rows (G K : Type) [Group G] [TopologicalSpace G] [NormedField K] where
  ι : Type
  [instFintype : Fintype ι]
  row : G → ι → K
  frame : ι → G
  row_frame (i : ι) : row (frame i) = Pi.basisFun K ι i
  continuous_row : Continuous row
  norm_row_le (g : G) : ‖row g‖ ≤ 1
  /-- Left multiplication. -/
  act : G →* Module.End K (ι → K)
  act_row (g h : G) : act g (row h) = row (g * h)
  /-- Right multiplication (no inversion). -/
  right : G → Module.End K (ι → K)
  right_row (g h : G) : right h (row g) = row (g * h)
  gram : (ι → K) ≃ₗ[K] (ι → K)
  coeff : G → K
  dot_gram (g h : G) : row g ⬝ᵥ gram (row h) = coeff (g * h)
  coeff_comm (g h : G) : coeff (g * h) = coeff (h * g)
  norm_coeff_le (g : G) : ‖coeff g‖ ≤ 1
  exists_norm_coeff : ∃ g, ‖coeff g‖ = 1

namespace Rows

attribute [instance] instFintype

variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K] (R : Rows G K)

/-- Column vector. -/
def col (g : G) : R.ι → K := R.gram (R.row g⁻¹)

theorem dot (g h : G) : R.row g ⬝ᵥ R.col h = R.coeff (g * h⁻¹) :=
  R.dot_gram ..

theorem col_apply (g : G) (i : R.ι) : R.col g i = R.coeff (R.frame i * g⁻¹) := by
  classical
  rw [← R.dot, R.row_frame, Pi.basisFun_apply, single_dotProduct, one_mul]

end Rows

end OAI.NumberTheory.Langlands.WeightMonodromy
