module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplitting
public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockDiagonal
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeSplittingFrames

/-!
# Block diagonal Hodge splittings

Direct sums of a constant index type preserve split Hodge filtrations
and the weight-adapted property.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix

variable {I D : Type} [DecidableEq I] [Fintype I] [DecidableEq D] [Fintype D]
  {hod : D → HT → GL I ℂ} {wt deg : D → I → ℕ} {f : D → GL I ℂ}

theorem IsHodgeSplitting.directSum (h : ∀ d, IsHodgeSplitting (hod d) (wt d) (deg d) (f d)) :
    IsHodgeSplitting (fun t => glBlockDiagonal (fun d => hod d t))
      (fun i => wt i.2 i.1) (fun i => deg i.2 i.1) (glBlockDiagonal f) := by
  refine iff_action.mpr fun t => ?_
  rw [glBlockDiagonal_val, glBlockDiagonal_val, ← blockDiagonal_mul]
  ext1 ⟨i,d⟩ ⟨j,e⟩
  rw [mul_diagonal, Matrix.blockDiagonal_apply, Matrix.blockDiagonal_apply]
  by_cases eq : d = e
  · subst e
    rw [ite_eq_left rfl, ite_eq_left rfl, (h d).action, mul_diagonal]
    rfl
  · simp [eq]

theorem IsHodgeSplitting.conjMat_blockDiagonal (g : D → GL I ℂ) :
    conjMat (glBlockDiagonal g) = Matrix.blockDiagonal (fun d => conjMat (g d)) := by
  rw [conjMat, glBlockDiagonal_inv_val, glBlockDiagonal_val, blockDiagonal_map _ _ (map_zero _),
    ← blockDiagonal_mul]
  rfl

lemma IsWeightAdapted.directSum (a : ∀ d, IsWeightAdapted (hod d) (wt d)) :
    IsWeightAdapted (fun t => glBlockDiagonal (fun d => hod d t)) (fun i => wt i.2 i.1) := by
  choose deg f hs using fun d => (a d).split
  refine (IsHodgeSplitting.directSum hs).adapted ?_ ?_
  · rintro ⟨i,d⟩ ⟨j,e⟩ h
    rw [glBlockDiagonal_val, Matrix.blockDiagonal_apply]
    dsimp only
    split
    · subst e
      exact (hs d).weight (a d) _ _ h
    · rfl
  · rintro ⟨i,d⟩ ⟨j,e⟩ ne
    rw [IsHodgeSplitting.conjMat_blockDiagonal, Matrix.blockDiagonal_apply] at ne
    dsimp only at ne
    split at ne
    · subst e
      exact (hs d).isConjugateBidegree_of_conj_ne_zero (a d) i j ne
    · contradiction

end OAI.NumberTheory.Transcendence.IteratedPeriods
