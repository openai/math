module

public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PadicInstance
import OAI.Analysis.TensorNorm
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm

/-!
# Local operator norm

Across rational places. At infinity: Euclidean operator.
At finite places: entrywise sup (thus operator for sup norms).
Reusing the API in PeriodRelations and IteratedPeriods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Arith OAI.NumberTheory.Transcendence.Schanuel
attribute [local instance] Arith.primes_fact
open scoped Classical Matrix.Norms.L2Operator Kronecker

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

def opNorm : (v : Option Nat.Primes) → Matrix X Y (completedAt v) → ℝ
  | none, A => ‖(A : Matrix X Y ℂ)‖
  | some p, A => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm (A : Matrix X Y ℂ_[p.val])

theorem opNorm_none [DecidableEq Y] (A : Matrix X Y ℂ) : opNorm none A = ‖A‖ := by rfl

variable (v : Option Nat.Primes) (A A' : Matrix X Y (completedAt v))

theorem opNorm_nonneg : 0 ≤ opNorm v A := by
  cases v
  · exact norm_nonneg (A : Matrix X Y ℂ)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_nonneg A

theorem opNorm_add_le : opNorm v (A + A') ≤ opNorm v A + opNorm v A' := by
  cases v
  · exact norm_add_le (A : Matrix X Y ℂ) A'
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_add_le A A'

theorem entry_le_opNorm (x y) : ‖A x y‖ ≤ opNorm v A := by
  cases v
  · exact Matrix.norm_entry_le_l2_opNorm A x y
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.norm_le_matrixMaxNorm A x y

theorem opNorm_kron (B : Matrix Z W (completedAt v)) :
    opNorm v (A ⊗ₖ B) = opNorm v A * opNorm v B := by
  cases v
  · exact Matrix.l2_opNorm_kronecker A B
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_kronecker A B

theorem opNorm_mul_le (B : Matrix Y Z (completedAt v)) :
    opNorm v (A * B) ≤ opNorm v A * opNorm v B := by
  cases v
  · exact Matrix.l2_opNorm_mul A B
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_mul_le A B

@[simp] theorem opNorm_zero : opNorm (X := X) (Y := Y) v 0 = 0 := by
  cases v
  · exact norm_zero (E := Matrix X Y ℂ)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_zero

@[simp] theorem opNorm_neg : opNorm v (-A) = opNorm v A := by
  cases v
  · exact norm_neg (A : Matrix X Y ℂ)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_neg A

theorem opNorm_one_le [DecidableEq X] : opNorm (X := X) (Y := X) v 1 ≤ 1 := by
  cases v
  · exact Matrix.l2_opNorm_one_le
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_one_le

theorem opNorm_pos {A : Matrix X Y (completedAt v)} (h : A ≠ 0) : 0 < opNorm v A := by
  cases v
  · exact norm_pos_iff (a := (A : Matrix X Y ℂ)) |>.mpr h
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_pos h

theorem opNorm_smul (c : completedAt v) : opNorm v (c • A) = ‖c‖ * opNorm v A := by
  cases v
  · exact norm_smul (c : ℂ) (A : Matrix X Y ℂ)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_smul c A

@[fun_prop] theorem continuous_opNorm : Continuous (opNorm (X := X) (Y := Y) v) := by
  cases v
  · exact continuous_norm (E := Matrix X Y ℂ)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.continuous_matrixMaxNorm

theorem opNorm_submatrix {f : Z → X} {g : W → Y}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    opNorm v (A.submatrix f g) ≤ opNorm v A := by
  cases v
  · exact Matrix.l2_opNorm_submatrix_le hf hg A
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_submatrix_le A _ _

theorem opNorm_reindex (e : X ≃ Z) (f : Y ≃ W) :
    opNorm v (A.reindex e f) = opNorm v A := by
  cases v
  · exact Matrix.l2_opNorm_reindex e f A
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_reindex e f A

theorem ultra_opNorm (h : v ≠ none) :
    IsNonarchimedean (opNorm (X := X) (Y := Y) v) := by
  cases v
  · contradiction
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm_add_le_max

theorem opNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix X Y (completedAt v)) :
    opNorm v (∑ i ∈ s, A i) ≤ ∑ i ∈ s, opNorm v (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (opNorm_add_le ..).trans (add_le_add le_rfl ih)

theorem opNorm_some_le (h : v ≠ none) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ x y, ‖A x y‖ ≤ r) : opNorm v A ≤ r := by
  cases v
  · contradiction
  · exact (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp ⟨hr,he⟩

end OAI.NumberTheory.Transcendence.VolumeComparison
