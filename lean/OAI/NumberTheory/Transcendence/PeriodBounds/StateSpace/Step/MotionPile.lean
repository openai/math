module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionBase
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.TensorMany
public import OAI.Analysis.MatrixNorm.BlockDiagonal

/-!
# Acting on piles

After OAI.NumberTheory.Transcendence.Schanuel.Pad.Maxwell.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Mirror

variable [GLBase] [TensorFacts]

open OAI.Analysis.MatrixNorm (rowBlockDiagonal rowBlockDiagonal_apply)

lemma act_pile [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι κ : Type}
      [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {g : κ → Matrix ι ι ℝ} (hg : ∀ i, (g i).det ≠ 0) (x : κ → StateSpace A t ι) :
    (pile x).act ((Matrix.blockDiagonal g).submatrix Prod.swap Prod.swap) =
      pile (fun i => (x i).act (g i)) := by
  change act (OAI.Analysis.MatrixNorm.rowBlockDiagonal g) _ = _
  revert κ
  apply @nary_induction
  · intros; exact thin.allEq _ _
  intro κ _ d i ih d' g hg x
  obtain rfl : d = d' := Subsingleton.elim ..
  let r := OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun j : {j // j ≠ i} => g j)
  have hr : r.det ≠ 0 := by
    unfold r; rw [OAI.Analysis.MatrixNorm.rowBlockDiagonal, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hg j
  let s := Matrix.fromBlocks (g i) 0 0 r
  have hs : s.det ≠ 0 := by
    unfold s; rw [Matrix.det_fromBlocks_zero₂₁]; exact mul_ne_zero (hg i) hr
  have e : OAI.Analysis.MatrixNorm.rowBlockDiagonal g = Matrix.reindex (DigitBand.peel ι i) (DigitBand.peel ι i) s := by
    ext j k
    obtain ⟨j,rfl⟩ := (DigitBand.peel ι i).surjective j
    obtain ⟨k,rfl⟩ := (DigitBand.peel ι i).surjective k
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply]
    rcases j with p | ⟨j,p⟩ <;> rcases k with q | ⟨k,q⟩
    · exact ite_eq_left (by rfl)
    · exact ite_eq_right (Ne.symm k.property)
    · exact ite_eq_right j.property
    · dsimp only [s, Matrix.fromBlocks_apply₂₂]
      unfold r; rw [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply]
      change (if (j:κ) = k then _ else _) = (if j = k then _ else _)
      simp only [Subtype.val_inj]; rfl
  rw [Many.pile_peel i x, Many.pile_peel i (fun i => (x i).act (g i)), e,
    GLBase.act_reindex hs, GLBase.act_tensor (hg i) hr, ih (g := fun j => g j) (fun _ => hg _)]

end Mirror

theorem ActBlockLaw.of_prerequisites [GLBase] [TensorFacts] : ActBlockLaw where
  act_reindex := GLBase.act_reindex
  act_tensor := GLBase.act_tensor
  act_pile := Mirror.act_pile

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
